"""The price of the plane: anisotropy of the exact frame pyramid and aliasing of the isotropic
one, both against eps = h/(ct). The measures are defined in planepyr/measures.py and in
records/pyramids/MEASURED.md."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from planepyr.measures import aliasing, anisotropy

ROOT = Path(__file__).resolve().parent.parent
EPS = np.geomspace(0.05, 3.0, 31)
NAMES = {"frame": "frame Matérn", "helmholtz": "discrete Helmholtz, five-point"}
COLOR = {"frame": "#1b6ca8", "helmholtz": "#c1531b"}


def curves():
    """The numbers behind the figure, as {key: array over EPS}."""
    out = {}
    for fam in NAMES:
        for g in (1, 2):
            out[f"aniso-{fam}-{g}"] = np.array([anisotropy(fam, e, g) for e in EPS])
        for n in (1, 5):
            out[f"alias-{fam}-1-{n}"] = np.array([aliasing(fam, e, 1, level=n) for e in EPS])
    return out


def draw(c, path):
    # printed at the text width (6.3 in) from 10 in: 11 pt here is about 7 pt on the page
    plt.rcParams.update({"font.size": 11, "xtick.labelsize": 10.5, "ytick.labelsize": 10.5,
                         "legend.fontsize": 10})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10, 4.8), constrained_layout=True)
    for fam in NAMES:
        ax1.loglog(EPS, np.maximum(c[f"aniso-{fam}-1"], 1e-9), color=COLOR[fam], label=f"{NAMES[fam]}, γ=1")
        ax1.loglog(EPS, np.maximum(c[f"aniso-{fam}-2"], 1e-9), color=COLOR[fam], ls="--", label="γ=2")
        ax2.semilogx(EPS, c[f"alias-{fam}-1-1"], color=COLOR[fam], label=f"{NAMES[fam]}, level 1")
        ax2.semilogx(EPS, c[f"alias-{fam}-1-5"], color=COLOR[fam], ls=":", label="level 5")
    ax1.set_ylim(1e-6, 0.3)
    ax1.set_title("Anisotropy of the knot kernel")
    ax2.set_title("Aliasing of the decimated level")
    for ax, y in ((ax1, "(max F − min F) / max F, worst circle in the passband"),
                  (ax2, "share of white-noise power that folds, q = 2")):
        ax.set_xlabel("ρ = h/(ct)")
        ax.set_ylabel(y, fontsize=10.5)
        ax.grid(alpha=0.3, which="both")
        ax.legend(fontsize=9.5)
    fig.savefig(path, dpi=160)
    plt.close(fig)


def make(path=None):
    path = path or ROOT / "figures" / "price-of-the-plane.png"
    path.parent.mkdir(exist_ok=True)
    c = curves()
    draw(c, path)
    return c
