# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "pillow"]
# ///
"""Fetch the test images from Wikimedia Commons, check their licence, write data/.

For each title the licence is read from the Commons API at fetch time, and the image is
written only if it is CC0. The record of what was fetched, with the licence string the API
returned, goes to data/images.json; data/README.md is written by hand from it.

The committed file is a derivative of Commons' 2048-pixel-wide rendition (not the original): in
grey (Rec. 601 luma), its central square, reduced by area averaging to SIZE x SIZE. CC0 permits
that and redistribution.
"""

import io
import json
import sys
import urllib.parse
import urllib.request
from pathlib import Path

import numpy as np
from PIL import Image

SIZE = 512
DATA = Path(__file__).resolve().parent / "data"
AGENT = {"User-Agent": "pyramids-reference-implementation/0.1 (https://github.com/danielfagerstrom/spatial-hemigroup-pyramids-computation)"}

IMAGES = {
    "leaves": "File:5733Kintsay textures Sampalok leaves 06.jpg",
    "brick": "File:Brick Facade Odense Denmark.jpg",
    "facade": "File:Detail facade, Aachen, Germany-2.jpg",
}


def get(url):
    with urllib.request.urlopen(urllib.request.Request(url, headers=AGENT), timeout=120) as r:
        return r.read()


def info(title):
    q = {"action": "query", "format": "json", "prop": "imageinfo", "titles": title,
         "iiprop": "url|extmetadata|size", "iiurlwidth": 2048}
    d = json.loads(get("https://commons.wikimedia.org/w/api.php?" + urllib.parse.urlencode(q)))
    return next(iter(d["query"]["pages"].values()))["imageinfo"][0]


def square_gray(data):
    im = Image.open(io.BytesIO(data)).convert("L")
    w, h = im.size
    m = min(w, h)
    im = im.crop(((w - m) // 2, (h - m) // 2, (w - m) // 2 + m, (h - m) // 2 + m))
    return im.resize((SIZE, SIZE), Image.BOX)


def main():
    DATA.mkdir(exist_ok=True)
    records = []
    for name, title in IMAGES.items():
        ii = info(title)
        meta = ii["extmetadata"]
        licence = meta["LicenseShortName"]["value"]
        if licence != "CC0":
            print(f"skip {name}: licence {licence!r}, not CC0", file=sys.stderr)
            continue
        # the 2048-pixel rendition keeps the download small; the crop is then reduced to SIZE
        square_gray(get(ii["thumburl"])).save(DATA / f"{name}.png")
        records.append({
            "name": name,
            "file": f"{name}.png",
            "title": title,
            "page": ii["descriptionurl"],
            "licence": licence,
            "licence_url": meta["LicenseUrl"]["value"],
            "artist": meta["Artist"]["value"],
            "original_pixels": [ii["width"], ii["height"]],
        })
        print("fetched", name, licence)
    (DATA / "images.json").write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
