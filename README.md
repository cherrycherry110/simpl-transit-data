# SIMPL OS timetable packs

Offline timetables for the Transit app of SIMPL OS: one file per German city
region, with local transport and regional rail for the next 28 days. A device
plans journeys from them when it has no network.

The files of the release **latest** are rebuilt every Tuesday by
`.github/workflows/build.yml` (and by hand: Actions, "Timetable packs", Run
workflow):

- `manifest.json`: the format version, when and from which feed it was built,
  and per pack its region id, name, bounding box (`[south, west, north,
  east]`), first and last day, size and sha256.
- `<region>.trp`: the packs (Berlin-Brandenburg about 26 MB).

Download URLs stay the same from week to week:
`https://github.com/<owner>/<this repo>/releases/latest/download/manifest.json`
and `.../releases/latest/download/berlin.trp`.

## The source

DELFI e.V., "Deutschlandweite Sollfahrplandaten (GTFS)", from
[opendata-oepnv.de](https://www.opendata-oepnv.de), licensed
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The feed is the one
Transitous uses, so stop ids match between the two. The packs are an adapted
form of it: long-distance trains, coaches and taxis are left out, and platforms
are merged into stations.

## Files here

- `transit_pack.py`: the packer (Python 3.12, standard library only).
- `transit_regions.json`: the regions and their boxes.

Both are copies from the SIMPL OS repository (`tools/`). When the pack
format changes there, copy both here in the same week as the firmware that
reads the new format ships. The manifest's `format` tells a device whether it
can read the packs.

Run it locally:

```sh
python -I transit_pack.py --regions transit_regions.json --out out            # all regions
python -I transit_pack.py --regions transit_regions.json --out out --only berlin
```
