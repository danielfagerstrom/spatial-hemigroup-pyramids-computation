"""Test inputs: three synthetic images and the openly licensed ones listed in data/README.md."""

import json
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parent.parent / "data"


def disc(n, radius=0.3):
    """Indicator of a disc of the given radius (fraction of n), blurred over one sample."""
    y, x = (np.mgrid[:n, :n] - n / 2 + 0.5) / n
    return np.clip(0.5 + (radius - np.hypot(x, y)) * n, 0, 1)


def grating(n, wavelength=8.0, angle_deg=30.0):
    """Sinusoidal grating of the given wavelength in samples, at the given angle to the axis."""
    y, x = np.mgrid[:n, :n]
    a = np.deg2rad(angle_deg)
    return 0.5 + 0.5 * np.sin(2 * np.pi * (x * np.cos(a) + y * np.sin(a)) / wavelength)


def noise(n, seed=0):
    return np.random.default_rng(seed).standard_normal((n, n))


def synthetic(n):
    return {"disc": disc(n), "grating": grating(n), "noise": noise(n)}


def licensed():
    """The images committed under data/, as {name: array in [0, 1]}, with their records."""
    from PIL import Image

    out = {}
    for rec in json.loads((DATA / "images.json").read_text(encoding="utf-8")):
        out[rec["name"]] = np.asarray(Image.open(DATA / rec["file"]), dtype=float) / 255.0
    return out
