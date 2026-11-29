"""The run on synthetic inputs and the licensed images, as markdown tables.

Two things are measured, neither a claim about images:

* the discrepancy between a pyramid and the cascade on one grid with the same ranges, sampled
  on the coarse grid. At level 1 they are the same computation. From level 2 the difference is
  what decimation costs: for the frame family Proposition 3.1(2)'s error, for the Helmholtz
  family the same plus the inexactness of Remark 3.4;
* the gain of one undecimated step on a grating, along an axis and along a diagonal at the same
  wave number: the anisotropy of the implementation, to compare with the transfer's formula.
"""

import numpy as np

from planepyr import families as fam
from planepyr import images

Q = 2
LEVELS = 3
EPS = (0.25, 0.5, 1.0)


def discrepancy(x, eps, gamma=1):
    """Relative L2 distance, levels 1..LEVELS, of the (frame, Helmholtz) pyramids from the cascade."""
    s = 1.0 / eps
    out = {}
    for name, casc, step in (
        ("frame", fam.frame_cascade, lambda v: fam.frame_step(v, s, gamma, Q)),
        ("helmholtz", fam.helmholtz_cascade_fft, lambda v: fam.helmholtz_step(v, s, gamma, Q)),
    ):
        ref = casc(x, s, Q, LEVELS, gamma)
        y, row = x, []
        for k in range(1, LEVELS + 1):
            y = step(y)
            r = ref[k - 1][:: Q ** k, :: Q ** k]
            row.append(np.linalg.norm(y - r) / np.linalg.norm(r))
        out[name] = row
    return out


def inputs(n=512):
    d = images.synthetic(n)
    d.update(images.licensed())
    return d


def discrepancy_table(n=512, gamma=1):
    rows = ["| Input | ε = h/(ct) | frame, level 1 | 2 | 3 | Helmholtz, level 1 | 2 | 3 |",
            "|---|---|---|---|---|---|---|---|"]
    for name, x in inputs(n).items():
        for eps in EPS:
            d = discrepancy(x, eps, gamma)
            cells = [f"{v:.1e}" if i == 0 else f"{100 * v:.2f} %"
                     for fam_ in ("frame", "helmholtz") for i, v in enumerate(d[fam_])]
            rows.append(f"| {name} | {eps} | " + " | ".join(cells) + " |")
    return "\n".join(rows)


def grating_gain(family, k, n=64, s=2.0):
    """Amplitude gain of one undecimated step on cos(2 pi (k1 x + k2 y)/n), measured."""
    y, x = np.mgrid[:n, :n]
    wave = np.cos(2 * np.pi * (k[0] * x + k[1] * y) / n)
    if family == "helmholtz":
        out = fam.helmholtz_cascade_fft(wave, s, Q, 1)[0]
    else:
        a = np.exp(-1.0 / s)
        out = fam.frame_pass(fam.frame_pass(wave, a, 1), a, 0)
    return float(np.sum(out * wave) / np.sum(wave * wave))


def grating_table(n=64, s=2.0):
    rows = ["| wave vector (periods per N=64) | angle | frame, measured | frame, formula | "
            "Helmholtz, measured | Helmholtz, formula |", "|---|---|---|---|---|---|"]
    for k in ((5, 0), (4, 3), (10, 0), (8, 6)):
        th = 2 * np.pi * np.array(k) / n
        f_formula = float(fam.frame_transfer(th[0], th[1], s, 1))
        h_formula = float(fam.helmholtz_transfer(th[0], th[1], s, 1))
        rows.append(f"| {k} | {np.degrees(np.arctan2(k[1], k[0])):.1f}° | "
                    f"{grating_gain('frame', k, n, s):.5f} | {f_formula:.5f} | "
                    f"{grating_gain('helmholtz', k, n, s):.5f} | {h_formula:.5f} |")
    return "\n".join(rows)
