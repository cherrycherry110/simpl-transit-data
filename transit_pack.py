#!/usr/bin/env python3
"""Build the offline timetable packs of SIMPL OS's Transit app (#111).

Reads DELFI's Germany-wide GTFS (the feed Transitous uses, so the stop ids
match), keeps local transport and regional rail, cuts one pack per city region
(tools/transit_regions.json) for the next DAYS days, and writes the packs and
manifest.json. The format is docs/transit-pack.md; the reader on the device is
main/sys/transit_pack.cpp.

Streams every table from the zip (stop_times.txt is 4.5 GB unpacked) and keeps
only compact arrays, so the whole of Germany fits a GitHub runner (7 GB RAM).

Usage:
  python tools/transit_pack.py --out DIR [--gtfs ZIP_OR_URL] [--only berlin,hamburg]
                               [--start YYYY-MM-DD] [--days 28] [--regions FILE]
  python tools/transit_pack.py --tiny-test GTFS_DIR --out FILE.trp --start YYYY-MM-DD
      (a folder of plain .txt files, one pack of everything: the host tests' fixture)

Data: DELFI e.V., CC BY 4.0 (https://www.delfi.de).
"""

from __future__ import annotations

import argparse
import array
import csv
import datetime as dt
import hashlib
import io
import itertools
import json
import math
import shutil
import struct
import sys
import time
import urllib.request
import zipfile
import zlib
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

# DELFI's public sharing link for "Deutschlandweite Sollfahrplandaten (GTFS)":
# redirects to the newest weekly file (about 640 MB).
DELFI_URL = (
    "https://www.opendata-oepnv.de/ht/de/datensaetze/sharing?tx_vrrkit_view%5Bsharing%5D="
    "eyJkYXRhc2V0IjoiZGV1dHNjaGxhbmR3ZWl0ZS1zb2xsZmFocnBsYW5kYXRlbi1ndGZzIn0"
)
USER_AGENT = "SIMPL-OS-transit-pack/1"
REGIONS_FILE = Path(__file__).resolve().parent / "transit_regions.json"

# ---------------------------------------------------------------- the format
MAGIC = b"SIMPLTRP"
VERSION = 1
HEADER_BYTES = 96
SECTION_ENTRY = struct.Struct("<4sIII")  # tag, offset, size, crc32
HEADER = struct.Struct("<8sHHIIHHqIIIIIIHH16sIIII")  # everything before the header's CRC
STOP_RECORD = struct.Struct("<iiIIIHHHH")
NAME_RECORD = struct.Struct("<12sIHH")
ID_RECORD = struct.Struct("<QI")
TRIP_RECORD = struct.Struct("<II")
ROUTE_RECORD = struct.Struct("<IB3x")
BLOCK_RECORD = struct.Struct("<IIIIIII")  # offset, packed, raw, rides, crc32, mask index, flags
BLOCK_POOLED = 1  # the block's rides carry their own mask
FOOT_RECORD = struct.Struct("<IH")
NAME_KEY_BYTES = 12
DEFLATE_LEVEL = 9
RAW_DEFLATE_BITS = -15

# --------------------------------------------------------------- the choices
WINDOW_S = 300  # a block holds rides leaving within five minutes
POOL_MIN_RIDES = 16  # a day mask with fewer rides in a window shares the window's pooled block
MAX_SERVICE_S = 48 * 3600  # later GTFS times are data errors
WALK_RADIUS_M = 400
WALK_SPEED_MPS = 1.0
WALK_EXTRA_S = 60  # finding the stop at the other end
DEFAULT_CHANGE_S = 120  # within one station
MIN_CHANGE_S = 60
MAX_CHANGE_S = 600
MAX_FOOT_S = 900  # a listed transfer longer than this is left out
STAY_SEATED_MAX_S = 1800  # the longest wait between two trips of one vehicle that join
MAX_DAYS = 60
DEFAULT_DAYS = 28
EARTH_M_PER_DEG = 111_195.0
FLAG_NO_PICKUP = 1
FLAG_NO_DROPOFF = 2
GTFS_NO_SERVICE = "1"
SECONDS_PER_DAY = 86400
HOURS_PER_DAY = 24

# Modes on the device (transit_pack.h Mode).
MODE_BUS, MODE_TRAM, MODE_SUBWAY, MODE_SUBURBAN, MODE_REGIONAL, MODE_FERRY, MODE_OTHER = range(7)
LONG_DISTANCE_PREFIXES = ("ICE", "IC", "EC", "ECE", "EN", "NJ", "RJ", "RJX", "TGV", "FLX", "ES", "D")
EXCLUDED_AGENCY_WORDS = ("flixbus", "flixtrain", "blablacar")

# ------------------------------------------------------------ name folding
# Keep in step with fold() in main/sys/transit_pack.cpp: both sides must agree.
FOLD_MAP = {
    "ä": "ae", "ö": "oe", "ü": "ue", "ß": "ss", "ẞ": "ss", "æ": "ae", "œ": "oe", "ø": "o", "å": "a",
    "à": "a", "á": "a", "â": "a", "ã": "a", "ç": "c", "è": "e", "é": "e", "ê": "e", "ë": "e",
    "ì": "i", "í": "i", "î": "i", "ï": "i", "ñ": "n", "ò": "o", "ó": "o", "ô": "o", "õ": "o",
    "ù": "u", "ú": "u", "û": "u", "ý": "y", "ÿ": "y", "ą": "a", "ć": "c", "č": "c", "ď": "d",
    "ę": "e", "ě": "e", "ł": "l", "ń": "n", "ň": "n", "ř": "r", "ś": "s", "š": "s", "ť": "t",
    "ů": "u", "ź": "z", "ż": "z", "ž": "z",
}  # fmt: skip
STRASSE = "strasse"


def fold_char(ch: str) -> str:
    low = ch.lower()
    if len(low) != 1:
        low = ch
    if "a" <= low <= "z" or "0" <= low <= "9":
        return low
    return FOLD_MAP.get(low, " ")


def fold(text: str) -> str:
    """Lower case ASCII words: "München Hbf." -> "muenchen hbf", "Hauptstraße" -> "hauptstr"."""
    words = "".join(fold_char(ch) for ch in text).split()
    return " ".join(w[: -len(STRASSE)] + "str" if w.endswith(STRASSE) else w for w in words)


def station_key(stop_id: str, parent_key: str) -> str:
    """The station a GTFS stop belongs to: a DHID's first three parts ("de:11000:900100003")."""
    parts = stop_id.split(":")
    if len(parts) >= 3 and len(parts[0]) == 2 and parts[0].isalpha():  # noqa: PLR2004 - "de:AGS:number"
        return f"{parts[0]}:{parts[1]}:{parts[2].removesuffix('_G')}"
    return parent_key or stop_id


def fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def varint(value: int, out: bytearray) -> None:
    while value >= 0x80:  # noqa: PLR2004 - seven bits a byte
        out.append((value & 0x7F) | 0x80)
        value >>= 7
    out.append(value)


# -------------------------------------------------------------- local time
def last_sunday(year: int, month: int) -> dt.date:
    day = dt.date(year, month + 1, 1) - dt.timedelta(days=1) if month < 12 else dt.date(year, 12, 31)  # noqa: PLR2004
    return day - dt.timedelta(days=(day.weekday() + 1) % 7)


def berlin_offset_s(utc: dt.datetime) -> int:
    """CET or CEST at a UTC moment (EU rule: last Sunday of March and October, 01:00 UTC)."""
    start = dt.datetime.combine(last_sunday(utc.year, 3), dt.time(1), dt.UTC)
    end = dt.datetime.combine(last_sunday(utc.year, 10), dt.time(1), dt.UTC)
    return 7200 if start <= utc < end else 3600


def service_day_base(day: dt.date) -> int:
    """UTC seconds of a GTFS service day's zero: local noon minus 12 hours."""
    noon = dt.datetime.combine(day, dt.time(12), dt.UTC)
    return int(noon.timestamp()) - berlin_offset_s(noon) - 12 * 3600


def berlin_today() -> dt.date:
    now = dt.datetime.now(dt.UTC)
    return (now + dt.timedelta(seconds=berlin_offset_s(now))).date()


# ------------------------------------------------------------- GTFS reading
class Gtfs:
    """The tables of a GTFS zip, or of a folder of .txt files (the tiny test feed)."""

    def __init__(self, path: Path):
        self.path = path
        self.zip = None if path.is_dir() else zipfile.ZipFile(path)

    def has(self, name: str) -> bool:
        return (self.path / name).exists() if self.zip is None else name in self.zip.namelist()

    def rows(self, name: str):
        """Yields a dict of column -> index first, then each row as a list."""
        raw = open(self.path / name, "rb") if self.zip is None else self.zip.open(name)  # noqa: SIM115
        with raw:
            text = io.TextIOWrapper(raw, encoding="utf-8-sig", errors="replace", newline="")
            reader = csv.reader(text)
            header = next(reader, [])
            yield {name.strip(): i for i, name in enumerate(header)}
            yield from reader


def table(gtfs: Gtfs, name: str):
    rows = gtfs.rows(name)
    return next(rows), rows


def col(row: list[str], cols: dict[str, int], name: str) -> str:
    i = cols.get(name)
    return row[i].strip() if i is not None and i < len(row) else ""


def parse_date(text: str) -> dt.date:
    return dt.date(int(text[:4]), int(text[4:6]), int(text[6:8]))


WEEKDAYS = ("monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday")


def read_services(gtfs: Gtfs, first: dt.date, days: int) -> dict[str, int]:
    """service_id -> bit i set when it runs on day first + i."""
    masks: dict[str, int] = defaultdict(int)
    dates = [first + dt.timedelta(days=i) for i in range(days)]
    if gtfs.has("calendar.txt"):
        cols, rows = table(gtfs, "calendar.txt")
        for row in rows:
            start, end = parse_date(col(row, cols, "start_date")), parse_date(col(row, cols, "end_date"))
            runs = [col(row, cols, name) == "1" for name in WEEKDAYS]
            sid = col(row, cols, "service_id")
            for i, day in enumerate(dates):
                if start <= day <= end and runs[day.weekday()]:
                    masks[sid] |= 1 << i
    if gtfs.has("calendar_dates.txt"):
        index = {day: i for i, day in enumerate(dates)}
        cols, rows = table(gtfs, "calendar_dates.txt")
        for row in rows:
            i = index.get(parse_date(col(row, cols, "date")))
            if i is None:
                continue
            sid = col(row, cols, "service_id")
            if col(row, cols, "exception_type") == "1":
                masks[sid] |= 1 << i
            else:
                masks[sid] &= ~(1 << i)
    return {sid: m for sid, m in masks.items() if m}


def mode_of(route_type: int, line: str) -> int | None:
    """The device's mode of a GTFS route type; None for what the packs leave out."""
    word = line.split(" ", maxsplit=1)[0].upper()
    ranges = (
        ((0, 0), MODE_TRAM), ((5, 5), MODE_TRAM), ((900, 999), MODE_TRAM),
        ((1, 1), MODE_SUBWAY), ((400, 499), MODE_SUBWAY), ((12, 12), MODE_SUBWAY),
        ((3, 3), MODE_BUS), ((11, 11), MODE_BUS), ((700, 799), MODE_BUS), ((800, 899), MODE_BUS),
        ((4, 4), MODE_FERRY), ((1000, 1299), MODE_FERRY),
        ((109, 109), MODE_SUBURBAN),
        ((6, 7), MODE_OTHER), ((1300, 1499), MODE_OTHER),
        ((2, 2), MODE_REGIONAL), ((100, 199), MODE_REGIONAL),
    )  # fmt: skip
    if route_type in (101, 102, 105) or (word in LONG_DISTANCE_PREFIXES and route_type in (2, 100, 103)):
        return None  # long distance: not what the packs are for
    for (low, high), mode in ranges:
        if low <= route_type <= high:
            if mode == MODE_REGIONAL and word.startswith("S") and word[1:].isdigit():
                return MODE_SUBURBAN
            return mode
    return None  # coaches (200s), taxis (1500s) and the rest


@dataclass
class Routes:
    line: list[str] = field(default_factory=list)
    mode: list[int] = field(default_factory=list)
    index: dict[str, int] = field(default_factory=dict)


def read_routes(gtfs: Gtfs) -> Routes:
    excluded = set()
    if gtfs.has("agency.txt"):
        cols, rows = table(gtfs, "agency.txt")
        for row in rows:
            if any(word in col(row, cols, "agency_name").lower() for word in EXCLUDED_AGENCY_WORDS):
                excluded.add(col(row, cols, "agency_id"))
    routes = Routes()
    cols, rows = table(gtfs, "routes.txt")
    for row in rows:
        if col(row, cols, "agency_id") in excluded:
            continue
        line = col(row, cols, "route_short_name") or col(row, cols, "route_long_name")
        try:
            mode = mode_of(int(col(row, cols, "route_type")), line)
        except ValueError:
            continue
        if mode is None:
            continue
        routes.index[col(row, cols, "route_id")] = len(routes.line)
        routes.line.append(line)
        routes.mode.append(mode)
    return routes


@dataclass
class Trips:
    route: array.array = field(default_factory=lambda: array.array("i"))
    mask: list[int] = field(default_factory=list)
    headsign: list[str] = field(default_factory=list)
    block: array.array = field(default_factory=lambda: array.array("q"))  # hash of block_id, 0: none
    index: dict[str, int] = field(default_factory=dict)


def read_trips(gtfs: Gtfs, routes: Routes, services: dict[str, int]) -> Trips:
    trips = Trips()
    cols, rows = table(gtfs, "trips.txt")
    for row in rows:
        route = routes.index.get(col(row, cols, "route_id"))
        mask = services.get(col(row, cols, "service_id"), 0)
        if route is None or not mask:
            continue
        trips.index[col(row, cols, "trip_id")] = len(trips.mask)
        trips.route.append(route)
        trips.mask.append(mask)
        trips.headsign.append(col(row, cols, "trip_headsign"))
        block = col(row, cols, "block_id")
        trips.block.append(hash(block) if block else 0)
    return trips


@dataclass
class Stations:
    key: list[str] = field(default_factory=list)
    name: list[str] = field(default_factory=list)
    lat: array.array = field(default_factory=lambda: array.array("d"))
    lon: array.array = field(default_factory=lambda: array.array("d"))
    regions: array.array = field(default_factory=lambda: array.array("q"))
    of_stop: dict[str, int] = field(default_factory=dict)  # GTFS stop_id -> station
    change_s: dict[int, int] = field(default_factory=dict)
    links: dict[tuple[int, int], int] = field(default_factory=dict)  # listed transfers between stations


@dataclass
class StopRow:
    stop_id: str
    parent: str
    name: str
    lat: float
    lon: float
    is_station: bool


def read_stop_rows(gtfs: Gtfs) -> list[StopRow]:
    out = []
    cols, rows = table(gtfs, "stops.txt")
    for row in rows:
        try:
            lat, lon = float(col(row, cols, "stop_lat")), float(col(row, cols, "stop_lon"))
        except ValueError:
            continue
        out.append(
            StopRow(
                col(row, cols, "stop_id"), col(row, cols, "parent_station"), col(row, cols, "stop_name"),
                lat, lon, col(row, cols, "location_type") == "1",
            )
        )  # fmt: skip
    return out


def region_bits(lat: float, lon: float, regions: list[dict]) -> int:
    bits = 0
    for i, region in enumerate(regions):
        south, west, north, east = region["bbox"]
        if south <= lat <= north and west <= lon <= east:
            bits |= 1 << i
    return bits


def read_stations(gtfs: Gtfs, regions: list[dict]) -> Stations:
    """Merges platforms into stations (their DHID's first three parts)."""
    rows = read_stop_rows(gtfs)
    by_id = {r.stop_id: r for r in rows}
    groups: dict[str, list[StopRow]] = defaultdict(list)
    keys = {}
    for r in rows:
        parent = by_id.get(r.parent)
        parent_key = station_key(parent.stop_id, parent.parent) if parent else ""
        keys[r.stop_id] = station_key(r.stop_id, parent_key)
        groups[keys[r.stop_id]].append(r)
    st = Stations()
    index = {}
    for key, members in groups.items():
        named = [m for m in members if m.is_station and m.stop_id == key] or members
        lat = sum(m.lat for m in named) / len(named)
        lon = sum(m.lon for m in named) / len(named)
        index[key] = len(st.key)
        st.key.append(key)
        st.name.append(Counter(m.name for m in named).most_common(1)[0][0])
        st.lat.append(lat)
        st.lon.append(lon)
        st.regions.append(region_bits(lat, lon, regions))
    st.of_stop = {stop_id: index[key] for stop_id, key in keys.items()}
    return st


def read_transfers(gtfs: Gtfs, st: Stations) -> None:
    """Change times within a station and listed walks between stations. DELFI lists 300 s for most
    changes at a station as a whole and 120-180 s between its platforms; the shortest listed (at
    least DEFAULT_CHANGE_S) matches what Transitous plans with."""
    if not gtfs.has("transfers.txt"):
        return
    inside: dict[int, list[int]] = defaultdict(list)
    cols, rows = table(gtfs, "transfers.txt")
    for row in rows:
        if col(row, cols, "transfer_type") != "2" or col(row, cols, "from_trip_id"):
            continue
        a, b = st.of_stop.get(col(row, cols, "from_stop_id")), st.of_stop.get(col(row, cols, "to_stop_id"))
        try:
            seconds = int(col(row, cols, "min_transfer_time"))
        except ValueError:
            continue
        if a is None or b is None or seconds > MAX_FOOT_S:
            continue
        if a == b:
            inside[a].append(seconds)
        else:
            st.links[(a, b)] = min(st.links.get((a, b), MAX_FOOT_S), seconds)
    for station, times in inside.items():
        st.change_s[station] = max(DEFAULT_CHANGE_S, min(MAX_CHANGE_S, *times))


@dataclass
class RegionRides:
    """The rides (one vehicle from one stop to the next) inside one region."""

    dep: array.array = field(default_factory=lambda: array.array("i"))
    arr: array.array = field(default_factory=lambda: array.array("i"))
    trip: array.array = field(default_factory=lambda: array.array("i"))
    src: array.array = field(default_factory=lambda: array.array("i"))
    dst: array.array = field(default_factory=lambda: array.array("i"))
    flags: array.array = field(default_factory=lambda: array.array("b"))
    headsign: dict[int, str] = field(default_factory=dict)  # trip -> its last stop, when it names no headsign

    def add(self, trip: int, a: tuple, b: tuple) -> None:
        self.dep.append(a[2])
        self.arr.append(b[1])
        self.trip.append(trip)
        self.src.append(a[0])
        self.dst.append(b[0])
        self.flags.append((FLAG_NO_PICKUP if a[3] else 0) | (FLAG_NO_DROPOFF if b[4] else 0))


class TimeParser:
    """GTFS "H:MM:SS" (hours may pass 24) to seconds, memoized: the same few thousand strings repeat."""

    def __init__(self):
        self.memo: dict[str, int] = {}

    def __call__(self, text: str) -> int:
        seconds = self.memo.get(text)
        if seconds is None:
            parts = text.split(":")
            seconds = int(parts[0]) * 3600 + int(parts[1]) * 60 + int(parts[2]) if len(parts) == 3 else -1  # noqa: PLR2004
            self.memo[text] = seconds
        return seconds


def stops_of_trip(rows: list[tuple], st: Stations) -> list[tuple]:
    """(station, arrival, departure, no pickup, no drop-off), in order, one entry per station visit."""
    rows.sort()
    out: list[tuple] = []
    for _, stop_id, arr, dep, no_pickup, no_dropoff in rows:
        station = st.of_stop.get(stop_id)
        if station is None or arr < 0 or dep < 0 or dep > MAX_SERVICE_S:
            continue
        if out and out[-1][0] == station:  # two platforms of one station in a row: one visit
            prev = out[-1]
            out[-1] = (station, prev[1], dep, no_pickup, prev[4])
            continue
        out.append((station, arr, dep, no_pickup, no_dropoff))
    return out


def add_trip(trip: int, rows: list[tuple], st: Stations, rides: list[RegionRides]) -> None:
    visits = stops_of_trip(rows, st)
    regions = st.regions
    for a, b in itertools.pairwise(visits):
        if b[1] < a[2]:
            continue  # arrives before it leaves: broken data
        both = regions[a[0]] & regions[b[0]]
        while both:
            low = both & -both
            rides[low.bit_length() - 1].add(trip, a, b)
            both ^= low


def read_stop_times(gtfs: Gtfs, trips: Trips, st: Stations, rides: list[RegionRides]) -> int:
    """Streams stop_times.txt (grouped by trip, as DELFI writes it). Returns the rows read."""
    cols, rows = table(gtfs, "stop_times.txt")
    i_trip, i_stop, i_seq = cols["trip_id"], cols["stop_id"], cols["stop_sequence"]
    i_arr, i_dep = cols["arrival_time"], cols["departure_time"]
    i_pick, i_drop = cols.get("pickup_type"), cols.get("drop_off_type")
    seconds = TimeParser()
    current, current_rows = -1, []
    count = 0
    for row in rows:
        count += 1
        trip = trips.index.get(row[i_trip])
        if trip is None:
            continue
        if trip != current:  # the previous trip is complete
            if current_rows:
                add_trip(current, current_rows, st, rides)
            current, current_rows = trip, []
        arr_text, dep_text = row[i_arr] or row[i_dep], row[i_dep] or row[i_arr]
        current_rows.append(
            (
                int(row[i_seq]), row[i_stop], seconds(arr_text), seconds(dep_text),
                i_pick is not None and row[i_pick] == GTFS_NO_SERVICE,
                i_drop is not None and row[i_drop] == GTFS_NO_SERVICE,
            )
        )  # fmt: skip
    if current_rows:
        add_trip(current, current_rows, st, rides)
    return count


# ----------------------------------------------------------- building a pack
class Strings:
    """The STRS section: NUL-terminated UTF-8, each text once."""

    def __init__(self):
        self.data = bytearray(b"\0")  # offset 0 is the empty text
        self.at: dict[str, int] = {"": 0}

    def add(self, text: str) -> int:
        offset = self.at.get(text)
        if offset is None:
            offset = len(self.data)
            self.data += text.encode("utf-8").replace(b"\0", b" ") + b"\0"
            self.at[text] = offset
        return offset


@dataclass
class Local:
    """A region's stations, trips and routes renumbered from 0, with each trip's rides and days."""

    stations: list[int]
    station_of: dict[int, int]
    trips: list[int]  # the feed's trip of each local trip
    trip_rides: list[list[int]]  # its rides, in order
    trip_mask: list[int]  # the days it runs (merged twins included)
    routes: list[int]
    route_of: dict[int, int]
    headsign_trip: list[int]  # the feed's trip whose headsign it shows (the last of joined trips)


def merge_twins(rides: RegionRides, trips: Trips) -> dict[int, tuple[list[int], int]]:
    """Trip -> (its rides in order, its days). DELFI often writes one run as several trips, each for
    some of the days: those twins (same route, headsign and rides) become one trip."""
    by_trip: dict[int, list[int]] = defaultdict(list)
    for c in range(len(rides.dep)):
        if trips.mask[rides.trip[c]]:  # a trip that runs on none of the pack's days stays out
            by_trip[rides.trip[c]].append(c)
    first_of: dict[tuple, int] = {}
    out: dict[int, tuple[list[int], int]] = {}
    for trip, ride_list in by_trip.items():
        ride_list.sort(key=lambda c: rides.dep[c])
        rows = tuple(
            (rides.dep[c], rides.arr[c], rides.src[c], rides.dst[c], rides.flags[c]) for c in ride_list
        )
        twin = first_of.setdefault((trips.route[trip], trips.headsign[trip], rows), trip)
        if twin == trip:
            out[trip] = (ride_list, trips.mask[trip])
        else:
            out[twin] = (out[twin][0], out[twin][1] | trips.mask[trip])
    return out


def join_blocks(merged: dict[int, tuple[list[int], int]], rides: RegionRides, trips: Trips) -> dict[int, int]:
    """One vehicle's trips of one line on the same days (same block_id and route), each starting where
    and soon after the one before ends, become one trip: the router then stays seated. DELFI cuts
    Berlin's S41/S42 ring at Beusselstr. this way. A vehicle turning back (its next ride goes back
    to where the last one came from), or going on as another line (DELFI's RE9 goes on from Berlin
    Hbf as RE20), stays apart, so the line and the headsign shown stay right. Changes `merged`;
    returns joined trip -> its last part."""
    by_block: dict[tuple[int, int, int], list[int]] = defaultdict(list)
    for trip, (_, mask) in merged.items():
        if trips.block[trip]:
            by_block[(trips.block[trip], trips.route[trip], mask)].append(trip)
    last_part: dict[int, int] = {}
    for group in by_block.values():
        group.sort(key=lambda t: rides.dep[merged[t][0][0]])
        head = group[0]
        for trip in group[1:]:
            end, start = merged[head][0][-1], merged[trip][0][0]
            wait = rides.dep[start] - rides.arr[end]
            turns = rides.dst[start] == rides.src[end]
            if rides.src[start] == rides.dst[end] and 0 <= wait <= STAY_SEATED_MAX_S and not turns:
                merged[head] = (merged[head][0] + merged.pop(trip)[0], merged[head][1])
                last_part[head] = trip
            else:
                head = trip
    return last_part


def localize(rides: RegionRides, trips: Trips, st: Stations) -> Local:
    merged = merge_twins(rides, trips)
    last_part = join_blocks(merged, rides, trips)
    # Trips by their first departure: the trips of one window get near numbers (small deltas).
    order = sorted(merged, key=lambda t: (rides.dep[merged[t][0][0]], trips.route[t], t))
    used = {c for ride_list, _ in merged.values() for c in ride_list}
    stations = sorted({rides.src[c] for c in used} | {rides.dst[c] for c in used}, key=lambda s: st.key[s])
    routes = sorted({trips.route[t] for t in order})
    return Local(
        stations, {s: i for i, s in enumerate(stations)},
        order, [merged[t][0] for t in order], [merged[t][1] for t in order],
        routes, {r: i for i, r in enumerate(routes)}, [last_part.get(t, t) for t in order],
    )  # fmt: skip


def walks(local: Local, st: Stations) -> list[list[tuple[int, int]]]:
    """Footpaths per local station: listed transfers, and every station within WALK_RADIUS_M."""
    cell_lat = WALK_RADIUS_M / EARTH_M_PER_DEG
    grid: dict[tuple[int, int], list[int]] = defaultdict(list)
    for i, s in enumerate(local.stations):
        grid[(int(st.lat[s] / cell_lat), int(st.lon[s] / cell_lat))].append(i)
    out: list[dict[int, int]] = [{} for _ in local.stations]
    for i, s in enumerate(local.stations):
        cy, cx = int(st.lat[s] / cell_lat), int(st.lon[s] / cell_lat)
        m_per_lon = EARTH_M_PER_DEG * math.cos(math.radians(st.lat[s]))
        reach = math.ceil(EARTH_M_PER_DEG / m_per_lon)  # a cell spans fewer metres east-west
        for dy in (-1, 0, 1):
            for dx in range(-reach, reach + 1):
                for j in grid.get((cy + dy, cx + dx), ()):
                    t = local.stations[j]
                    dist = math.hypot(
                        (st.lat[t] - st.lat[s]) * EARTH_M_PER_DEG, (st.lon[t] - st.lon[s]) * m_per_lon
                    )
                    if j != i and dist <= WALK_RADIUS_M:
                        out[i][j] = WALK_EXTRA_S + math.ceil(dist / WALK_SPEED_MPS)
    for (a, b), seconds in st.links.items():
        i, j = local.station_of.get(a), local.station_of.get(b)
        if i is not None and j is not None:
            out[i][j] = min(out[i].get(j, MAX_FOOT_S), max(seconds, MIN_CHANGE_S))
    return [sorted(d.items()) for d in out]


def name_entries(folded: list[str]) -> list[tuple[str, int, int, int]]:
    """(key, station, offset of the word, flags): one per word start (words of 2+ letters, and the first)."""
    entries = []
    for station, name in enumerate(folded):
        offset = 0
        for word_no, word in enumerate(name.split(" ")):
            if word and (word_no == 0 or len(word) >= 2):  # noqa: PLR2004
                entries.append((name[offset:], station, offset, 1 if word_no == 0 else 0))
            offset += len(word) + 1
    entries.sort()
    return entries


def time_code(seconds: int) -> int:
    """Whole minutes take one bit and a byte less."""
    return (seconds // 60) << 1 | 1 if seconds % 60 == 0 else seconds << 1


@dataclass
class Chain:
    """Rides of one trip in one window, each leaving where the one before arrived."""

    trip: int
    rides: list[int]


def chains_of(rides: RegionRides, by_trip: dict[int, list[int]]) -> list[Chain]:
    out = []
    for trip in sorted(by_trip):
        current: list[int] = []
        for c in by_trip[trip]:
            if current and rides.src[c] != rides.dst[current[-1]]:
                out.append(Chain(trip, current))
                current = []
            current.append(c)
        out.append(Chain(trip, current))
    return out


def encode_block(
    rides: RegionRides, local: Local, chains: list[Chain], window_start: int, masks: dict
) -> bytes:
    """docs/transit-pack.md "Blocks": the rides as chains, ordered by trip. `masks` (pooled blocks
    only) gives each trip's mask index."""
    out = bytearray()
    varint(len(chains), out)
    last_trip = 0
    for chain in chains:
        varint(chain.trip - last_trip, out)
        last_trip = chain.trip
        if masks:
            varint(masks[chain.trip], out)
        first = chain.rides[0]
        varint(time_code(rides.dep[first] - window_start), out)
        varint(local.station_of[rides.src[first]], out)
        varint(len(chain.rides), out)
        previous_arr = rides.dep[first]
        for c in chain.rides:
            varint(time_code(rides.dep[c] - previous_arr), out)
            varint(time_code(rides.arr[c] - rides.dep[c]) << 2 | rides.flags[c], out)
            varint(local.station_of[rides.dst[c]], out)
            previous_arr = rides.arr[c]
    return bytes(out)


@dataclass
class Blocks:
    table: bytearray = field(default_factory=bytearray)
    data: bytearray = field(default_factory=bytearray)
    first_of_window: list[int] = field(default_factory=list)
    masks: dict[int, int] = field(default_factory=dict)  # day mask -> its index in MASK
    counts: list[int] = field(default_factory=list)
    block_masks: list[int] = field(default_factory=list)
    raw_bytes: int = 0


def mask_index(blocks: Blocks, mask: int) -> int:
    return blocks.masks.setdefault(mask, len(blocks.masks))


def window_groups(rides: RegionRides, local: Local) -> dict[int, dict[int, dict[int, list[int]]]]:
    """window -> day mask -> local trip -> its rides leaving in that window, in order."""
    out: dict[int, dict[int, dict[int, list[int]]]] = defaultdict(
        lambda: defaultdict(lambda: defaultdict(list))
    )
    for trip, ride_list in enumerate(local.trip_rides):
        mask = local.trip_mask[trip]
        for c in ride_list:
            out[rides.dep[c] // WINDOW_S][mask][trip].append(c)
    return out


def build_blocks(rides: RegionRides, local: Local) -> Blocks:
    """Per five-minute window, one block per day mask with POOL_MIN_RIDES rides or more there, and
    one pooled block for the rest, whose rides carry their mask."""
    groups = window_groups(rides, local)
    out = Blocks()
    for mask in sorted({m for g in groups.values() for m in g}):
        mask_index(out, mask)
    windows = max(groups) + 1 if groups else 1
    for w in range(windows):
        out.first_of_window.append(len(out.counts))
        by_mask = groups.get(w, {})
        size = {m: sum(len(v) for v in by_mask[m].values()) for m in by_mask}
        pooled: dict[int, list[int]] = {}
        pool_mask = 0
        for mask in sorted(by_mask, key=lambda m: (-size[m], m)):
            if size[mask] >= POOL_MIN_RIDES:
                add_block(out, chains_of(rides, by_mask[mask]), (w, mask, {}), rides, local)
            else:
                pooled.update(by_mask[mask])
                pool_mask |= mask
        if pooled:
            trip_masks = {t: out.masks[local.trip_mask[t]] for t in pooled}
            add_block(out, chains_of(rides, pooled), (w, pool_mask, trip_masks), rides, local)
    out.first_of_window.append(len(out.counts))
    return out


def add_block(out: Blocks, chains: list[Chain], where: tuple, rides: RegionRides, local: Local) -> None:
    window, mask, trip_masks = where
    raw = encode_block(rides, local, chains, window * WINDOW_S, trip_masks)
    packer = zlib.compressobj(DEFLATE_LEVEL, zlib.DEFLATED, RAW_DEFLATE_BITS)
    packed = packer.compress(raw) + packer.flush()
    count = sum(len(chain.rides) for chain in chains)
    flags = BLOCK_POOLED if trip_masks else 0
    out.table += BLOCK_RECORD.pack(
        len(out.data), len(packed), len(raw), count, zlib.crc32(packed), mask_index(out, mask), flags
    )
    out.data += packed
    out.counts.append(count)
    out.block_masks.append(mask)
    out.raw_bytes += len(raw)


@dataclass
class PackInput:
    region: dict
    rides: RegionRides
    trips: Trips
    routes: Routes
    stations: Stations
    first: dt.date
    days: int
    built: int = 0  # UTC seconds; 0 keeps the tiny test pack the same on every run


def stop_section(p: PackInput, local: Local, strings: Strings) -> tuple[bytes, list[str]]:
    departures: Counter = Counter()
    for trip, ride_list in enumerate(local.trip_rides):
        runs = local.trip_mask[trip].bit_count()
        for c in ride_list:
            departures[p.rides.src[c]] += runs
    out, folded = bytearray(), []
    for s in local.stations:
        name = p.stations.name[s]
        folded.append(fold(name))
        out += STOP_RECORD.pack(
            round(p.stations.lat[s] * 1e6), round(p.stations.lon[s] * 1e6),
            strings.add(name), strings.add(folded[-1]), strings.add(p.stations.key[s]),
            p.stations.change_s.get(s, DEFAULT_CHANGE_S), min(0xFFFF, departures[s] // max(1, p.days)),
            0, 0,
        )  # fmt: skip
    return bytes(out), folded


def walk_section(p: PackInput, local: Local) -> bytes:
    paths = walks(local, p.stations)
    out = bytearray()
    for s in local.stations:
        out += struct.pack("<H", p.stations.change_s.get(s, DEFAULT_CHANGE_S))
    first = 0
    for links in paths:
        out += struct.pack("<I", first)
        first += len(links)
    out += struct.pack("<I", first)
    for links in paths:
        for to, seconds in links:
            out += FOOT_RECORD.pack(to, min(seconds, 0xFFFF))
    return bytes(out)


def index_sections(folded: list[str], keys: list[str]) -> tuple[bytes, bytes]:
    names = bytearray()
    for key, station, offset, flags in name_entries(folded):
        names += NAME_RECORD.pack(key.encode("ascii")[:NAME_KEY_BYTES], station, offset, flags)
    ids = sorted((fnv1a64(k.encode("utf-8")), i) for i, k in enumerate(keys))
    return bytes(names), b"".join(ID_RECORD.pack(h, i) for h, i in ids)


def trip_sections(p: PackInput, local: Local, strings: Strings) -> tuple[bytes, bytes]:
    trips = bytearray()
    for t, ride_list, shown in zip(local.trips, local.trip_rides, local.headsign_trip, strict=True):
        headsign = p.trips.headsign[shown] or p.stations.name[p.rides.dst[ride_list[-1]]]
        trips += TRIP_RECORD.pack(strings.add(headsign), local.route_of[p.trips.route[t]])
    routes = b"".join(
        ROUTE_RECORD.pack(strings.add(p.routes.line[r]), p.routes.mode[r]) for r in local.routes
    )
    return bytes(trips), routes


def day_sections(p: PackInput, blocks: Blocks) -> list[tuple[bytes, bytes]]:
    bases = b"".join(
        struct.pack("<q", service_day_base(p.first + dt.timedelta(days=d))) for d in range(p.days)
    )
    windows = struct.pack(f"<{len(blocks.first_of_window)}I", *blocks.first_of_window)
    masks = b"".join(struct.pack("<Q", m) for m, _ in sorted(blocks.masks.items(), key=lambda kv: kv[1]))
    return [(b"DAYS", bases), (b"WIND", windows), (b"MASK", masks)]


def assemble(sections: list[tuple[bytes, bytes]], header_fields: tuple) -> bytes:
    table_bytes = bytearray()
    offset = HEADER_BYTES + SECTION_ENTRY.size * len(sections)
    for tag, data in sections:
        table_bytes += SECTION_ENTRY.pack(tag, offset, len(data), zlib.crc32(data))
        offset += len(data)
    head = HEADER.pack(*header_fields)
    crc = zlib.crc32(head + bytes(table_bytes))
    return head + struct.pack("<I", crc) + bytes(table_bytes) + b"".join(data for _, data in sections)


@dataclass
class DayLoad:
    """What one day asks of the card: its busiest hour and window, and the most trips it runs."""

    peak_hour: int = 0
    peak_day: str = ""
    max_window: int = 0
    max_trips: int = 0
    read_ratio: float = 0.0


def day_load(p: PackInput, blocks: Blocks, local: Local) -> DayLoad:
    load = DayLoad()
    needed = read = 0
    windows = len(blocks.first_of_window) - 1
    for day in range(p.days):
        hours: Counter = Counter()
        for w in range(windows):
            here = range(blocks.first_of_window[w], blocks.first_of_window[w + 1])
            taken = sum(blocks.counts[b] for b in here if blocks.block_masks[b] >> day & 1)
            hours[w * WINDOW_S // 3600] += taken
            load.max_window = max(load.max_window, taken)
            read += taken
        top = max(hours.values(), default=0)
        if top > load.peak_hour:
            load.peak_hour, load.peak_day = top, (p.first + dt.timedelta(days=day)).isoformat()
        load.max_trips = max(load.max_trips, sum(m >> day & 1 for m in local.trip_mask))
        needed += sum(len(r) for r, m in zip(local.trip_rides, local.trip_mask, strict=True) if m >> day & 1)
    load.read_ratio = read / max(1, needed)
    return load


@dataclass
class PackStats:
    rides: int
    stations: int
    trips: int
    blocks: int
    raw_bytes: int
    load: DayLoad
    size: int = 0
    sections: dict[str, int] = field(default_factory=dict)


def build_pack(p: PackInput) -> tuple[bytes, PackStats]:
    local = localize(p.rides, p.trips, p.stations)
    strings = Strings()
    blocks = build_blocks(p.rides, local)
    stops, folded = stop_section(p, local, strings)
    names, ids = index_sections(folded, [p.stations.key[s] for s in local.stations])
    trips, routes = trip_sections(p, local, strings)
    sections = [
        *day_sections(p, blocks), (b"BLKT", bytes(blocks.table)), (b"WALK", walk_section(p, local)),
        (b"STOP", stops), (b"NAME", names), (b"IDIX", ids), (b"TRIP", trips), (b"ROUT", routes),
        (b"STRS", bytes(strings.data)), (b"BLKD", bytes(blocks.data)),
    ]  # fmt: skip
    data_at = HEADER_BYTES + SECTION_ENTRY.size * len(sections) + sum(len(d) for _, d in sections[:-1])
    table = bytearray(blocks.table)
    for i in range(len(blocks.counts)):  # block offsets count from the start of the file
        at = i * BLOCK_RECORD.size
        struct.pack_into("<I", table, at, struct.unpack_from("<I", table, at)[0] + data_at)
    sections[3] = (b"BLKT", bytes(table))
    load = day_load(p, blocks, local)
    header = (
        MAGIC, VERSION, HEADER_BYTES, len(sections), (p.first - dt.date(1970, 1, 1)).days, p.days,
        len(blocks.first_of_window) - 1, p.built, len(local.stations), len(local.trips),
        len(local.routes), len(blocks.counts), len(blocks.masks), load.max_trips, WINDOW_S, POOL_MIN_RIDES,
        p.region["id"].encode("ascii")[:16], load.max_window, 0, 0, 0,
    )  # fmt: skip
    data = assemble(sections, header)
    stats = PackStats(
        sum(len(r) for r in local.trip_rides), len(local.stations), len(local.trips), len(blocks.counts),
        blocks.raw_bytes, load, len(data), {tag.decode(): len(d) for tag, d in sections},
    )  # fmt: skip
    return data, stats


# ------------------------------------------------------------------ the run
def download(url: str, target: Path) -> Path:
    print(f"downloading {url}", flush=True)
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(request, timeout=600) as reply, open(target, "wb") as out:
        shutil.copyfileobj(reply, out, 1 << 20)
    return target


def load_regions(path: Path, only: str) -> list[dict]:
    regions = json.loads(path.read_text(encoding="utf-8"))["regions"]
    if only:
        wanted = only.split(",")
        regions = [r for r in regions if r["id"] in wanted]
        if len(regions) != len(wanted):
            sys.exit(f"unknown region in --only {only}")
    return regions


def feed_version(gtfs: Gtfs) -> str:
    if not gtfs.has("feed_info.txt"):
        return ""
    cols, rows = table(gtfs, "feed_info.txt")
    for row in rows:
        return col(row, cols, "feed_version")
    return ""


def write_manifest(out_dir: Path, entries: list[dict], source_version: str) -> None:
    manifest = {
        "format": VERSION,
        "built": dt.datetime.now(dt.UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source": "DELFI e.V., Deutschlandweite Sollfahrplandaten (GTFS), CC BY 4.0",
        "source_version": source_version,
        "packs": entries,
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=1, ensure_ascii=False) + "\n", "utf-8")


def manifest_entry(region: dict, first: dt.date, days: int, data: bytes, name: str) -> dict:
    return {
        "region": region["id"],
        "name": region["name"],
        "bbox": region["bbox"],
        "valid_from": first.isoformat(),
        "valid_to": (first + dt.timedelta(days=days - 1)).isoformat(),
        "days": days,
        "size": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "file": name,
    }


def report(region: dict, stats: PackStats, seconds: float) -> None:
    mb = stats.size / 1e6
    load = stats.load
    print(
        f"{region['id']}: {mb:.1f} MB, {stats.stations} stations, {stats.trips} trips, {stats.rides} rides "
        f"in {stats.blocks} blocks ({stats.raw_bytes / 1e6:.1f} MB unpacked); "
        f"peak {load.peak_hour} rides/hour ({load.peak_day}), {load.max_window} in a window, "
        f"{load.max_trips} trips a day, "
        f"a day reads {load.read_ratio:.2f}x its rides; {seconds:.0f} s",
        flush=True,
    )
    print("   sections: " + ", ".join(f"{k} {v / 1e3:.0f} KB" for k, v in stats.sections.items()), flush=True)


def read_feed(gtfs: Gtfs, regions: list[dict], first: dt.date, days: int):
    clock = time.time()
    services = read_services(gtfs, first, days)
    routes = read_routes(gtfs)
    trips = read_trips(gtfs, routes, services)
    print(
        f"{len(services)} services, {len(routes.line)} routes, {len(trips.mask)} trips run in the window",
        flush=True,
    )
    stations = read_stations(gtfs, regions)
    read_transfers(gtfs, stations)
    print(
        f"{len(stations.key)} stations, {len(stations.links)} listed walks ({time.time() - clock:.0f} s)",
        flush=True,
    )
    rides = [RegionRides() for _ in regions]
    count = read_stop_times(gtfs, trips, stations, rides)
    print(f"{count} stop times read ({time.time() - clock:.0f} s)", flush=True)
    return routes, trips, stations, rides


def run(args: argparse.Namespace) -> None:
    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    source = Path(args.gtfs) if args.gtfs and not args.gtfs.startswith("http") else None
    if source is None:
        source = download(args.gtfs or DELFI_URL, out_dir / "gtfs.zip")
    gtfs = Gtfs(source)
    regions = load_regions(Path(args.regions), args.only)
    first = dt.date.fromisoformat(args.start) if args.start else berlin_today()
    days = max(1, min(MAX_DAYS, args.days))
    routes, trips, stations, rides = read_feed(gtfs, regions, first, days)
    entries = []
    for region, region_rides in zip(regions, rides, strict=True):
        clock = time.time()
        built = int(time.time())
        data, stats = build_pack(PackInput(region, region_rides, trips, routes, stations, first, days, built))
        name = f"{region['id']}.trp"
        (out_dir / name).write_bytes(data)
        entries.append(manifest_entry(region, first, days, data, name))
        report(region, stats, time.time() - clock)
    write_manifest(out_dir, entries, feed_version(gtfs))
    print(f"total {sum(e['size'] for e in entries) / 1e6:.1f} MB in {len(entries)} packs", flush=True)


def run_tiny(args: argparse.Namespace) -> None:
    """One pack of a hand-written feed, no region cut: the host tests' fixture."""
    region = {"id": "tiny", "name": "Tiny", "bbox": [-90.0, -180.0, 90.0, 180.0]}
    gtfs = Gtfs(Path(args.tiny_test))
    first = dt.date.fromisoformat(args.start)
    routes, trips, stations, rides = read_feed(gtfs, [region], first, args.days)
    data, _ = build_pack(PackInput(region, rides[0], trips, routes, stations, first, args.days))
    Path(args.out).write_bytes(data)


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--out", required=True, help="folder for the packs and manifest.json (--tiny-test: the file)"
    )
    parser.add_argument("--gtfs", default="", help="a GTFS zip or URL (default: DELFI's newest)")
    parser.add_argument("--regions", default=str(REGIONS_FILE), help="the region list")
    parser.add_argument("--only", default="", help="region ids, comma separated (default: all)")
    parser.add_argument("--start", default="", help="the first day, YYYY-MM-DD (default: today in Berlin)")
    parser.add_argument("--days", type=int, default=DEFAULT_DAYS, help="days a pack covers")
    parser.add_argument("--tiny-test", default="", help="a folder of GTFS .txt files: one pack of all of it")
    args = parser.parse_args()
    if args.tiny_test:
        run_tiny(args)
    else:
        run(args)


if __name__ == "__main__":
    main()
