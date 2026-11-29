# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "matplotlib"]
# ///
"""The data figures of the computation paper (paper-b/), other than the price of the plane.

    uv run scripts/make_figures_computation.py

writes three files into figures/:

  knot-level-sets.png   the level sets of the knot kernel's transfer, frame Matern pyramid against
                        the five-point Helmholtz pyramid, q = 2, index 1, at one grid ratio
                        (Section 3.3 of the paper; the measures are planepyr/measures.py's)
  pyramid-plateau.png   TV(A_n, S_n) / rho^2 against the level n for the three stencils
                        (Section 4.4; the construction is stencil_pyramid_levels.py's, whose
                        level-8 values are Table "pyramid-plateau")
  jet-corner.png        one index-1 Matern step applied to the indicator of a square: the output,
                        its Laplacian r^{-2}(u - f) and its mixed derivative (Section 5.2; the
                        check of the corner's logarithm is records/pyramids/check-hessian-roughness.py)

Every array is computed on a periodic grid by the discrete Fourier transform, as in the scripts
named. The figures assert nothing the tables and statements of the paper do not.
"""

import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.lines import Line2D

# each figure prints at about 0.63 of its size: 11 pt here is about 7 pt on the page
plt.rcParams.update({"font.size": 11, "xtick.labelsize": 10.5, "ytick.labelsize": 10.5,
                     "legend.fontsize": 10})

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from planepyr.measures import knot_kernel  # noqa: E402
from stencil_lib import tv  # noqa: E402
from stencil_pyramid_levels import continuum_level, pyramid  # noqa: E402

FIG = HERE.parent / "figures"
COLOR = {"frame": "#1b6ca8", "helmholtz": "#c1531b", "five": "#c1531b", "nine": "#2a8a4a",
         "star": "#6b4c9a"}


def knot_level_sets(path, rho=0.5, b_max=5.0, n=401):
    """Contours of the knot kernel's transfer F over the frequency square, in units of omega c t."""
    b = np.linspace(-b_max, b_max, n)
    w1, w2 = np.meshgrid(b, b, indexing="ij")
    levels = [0.1, 0.3, 0.5, 0.7, 0.9]
    fig, axes = plt.subplots(1, 2, figsize=(8.4, 4.7), constrained_layout=True)
    names = {"frame": "frame Matérn pyramid", "helmholtz": "five-point Helmholtz pyramid"}
    for ax, fam in zip(axes, names):
        f = knot_kernel(fam, rho * w1, rho * w2, rho, 1)
        cs = ax.contour(w1, w2, f, levels=levels, colors=COLOR[fam], linewidths=1.2)
        ax.clabel(cs, fmt="%.1f", fontsize=10.5)
        # the circles through the axis points of each contour: a round contour lies on its circle
        for lv in levels:
            row = f[n // 2:, n // 2]
            k = np.argmin(np.abs(row - lv))
            r = b[n // 2 + k]
            ax.add_patch(plt.Circle((0, 0), r, fill=False, ls=":", lw=0.8, color="0.45"))
        ax.set_aspect("equal")
        ax.set_xlim(-b_max, b_max)
        ax.set_ylim(-b_max, b_max)
        ax.set_xlabel(r"$\omega_1 ct$")
        ax.set_ylabel(r"$\omega_2 ct$")
        ax.set_title(names[fam], fontsize=11.5)
    fig.savefig(path, dpi=160)
    plt.close(fig)


def plateau(path, rhos=(0.5, 0.25, 0.1), levels=8):
    """TV(A_n, S_n) / rho^2 for n = 1..levels, per stencil and grid ratio."""
    style = {0.5: "-", 0.25: "--", 0.1: ":"}
    names = {"five": "five-point", "nine": "nine-point", "star": "full Mehrstellen"}
    fig, ax = plt.subplots(figsize=(6.4, 4.2), constrained_layout=True)
    out = {}
    for st in names:
        for rho in rhos:
            arrs = pyramid(st, rho, levels)
            vals = [tv(a, continuum_level(k, rho, a.shape[0])) / rho**2 for k, a in enumerate(arrs, 1)]
            out[(st, rho)] = vals
            ax.semilogy(range(1, levels + 1), vals, style[rho], marker="o", ms=3, color=COLOR[st])
    ax.set_xlabel("level n")
    ax.set_ylabel(r"TV$(A_n, \mathcal{S}_n)\,/\,\rho^2$")
    ax.grid(alpha=0.3, which="both")
    by_stencil = [Line2D([], [], color=COLOR[st], label=names[st]) for st in names]
    by_rho = [Line2D([], [], color="0.3", ls=style[r], label=f"ρ = {r}") for r in rhos]
    ax.add_artist(ax.legend(handles=by_stencil, fontsize=9.5, loc="upper right"))
    ax.legend(handles=by_rho, fontsize=9.5, loc="lower left")
    fig.savefig(path, dpi=160)
    plt.close(fig)
    return out


def square_step(r, side, n):
    """(x, f, u, Delta u, d1 d2 u) for the indicator f of [-1, 1]^2 on the periodic n-point square."""
    x = (np.arange(n) - n // 2) * side / n
    xx, yy = np.meshgrid(x, x, indexing="ij")
    f = ((np.abs(xx) <= 1) & (np.abs(yy) <= 1)).astype(float)
    w = 2 * np.pi * np.fft.fftfreq(n, d=side / n)
    w1, w2 = np.meshgrid(w, w, indexing="ij")
    step = 1.0 / (1.0 + r * r * (w1**2 + w2**2))
    fh = np.fft.fft2(np.fft.ifftshift(f))

    def back(mult):
        return np.fft.fftshift(np.fft.ifft2(fh * mult).real)

    u = back(step)
    return x, f, u, (u - f) / (r * r), back(-w1 * w2 * step)


def jet_corner(path, r=0.5, side=8.0, n=512, sizes=(256, 512, 1024, 2048)):
    """One index-1 Matern step on a square: u, Delta u, d1 d2 u, and d1 d2 u near the corner (1, 1)
    against the distance, under refinement of the grid."""
    x, f, u, lap, mixed = square_step(r, side, n)
    fig, axes = plt.subplots(1, 4, figsize=(10, 3.4), constrained_layout=True,
                             gridspec_kw={"width_ratios": (1, 1, 1, 1.5)})
    ext = [x[0], x[-1], x[0], x[-1]]
    for ax, arr, title, cmap in ((axes[0], u, r"$u = G_r * f$", "viridis"),
                                 (axes[1], lap, r"$\Delta u = r^{-2}(u - f)$", "RdBu_r"),
                                 (axes[2], mixed, r"$\partial_1\partial_2 u$", "RdBu_r")):
        lim = np.abs(arr).max()
        kw = {"vmin": -lim, "vmax": lim} if cmap == "RdBu_r" else {}
        im = ax.imshow(arr.T, origin="lower", extent=ext, cmap=cmap, **kw)
        ax.set_xlim(-2, 2)
        ax.set_ylim(-2, 2)
        ax.set_title(title, fontsize=11)
        fig.colorbar(im, ax=ax, shrink=0.8)
    # d1 d2 u on the diagonal inside the corner (1, 1), against the distance to the corner
    ax = axes[3]
    shades = np.linspace(0.75, 0.15, len(sizes))
    for m, g in zip(sizes, shades):
        xm, _, _, _, mx = square_step(r, side, m)
        i1 = int(np.argmin(np.abs(xm - 1.0)))
        k = np.arange(1, m // 16)
        dist = np.sqrt(2.0) * (xm[i1] - xm[i1 - k])
        ax.semilogx(dist, mx[i1 - k, i1 - k], color=str(g), label=f"n = {m}")
    d = np.geomspace(1e-3, 0.5, 50)
    slope = 1.0 / (2 * np.pi * r * r)
    ref = slope * np.log(1.0 / d)
    xm, _, _, _, mx = square_step(r, side, sizes[-1])
    i1 = int(np.argmin(np.abs(xm - 1.0)))
    k = 64
    off = mx[i1 - k, i1 - k] - slope * np.log(1.0 / (np.sqrt(2.0) * (xm[i1] - xm[i1 - k])))
    ax.semilogx(d, ref + off, ls="--", color="#c1531b", label=r"$(2\pi r^2)^{-1}\log(1/|x - x_c|)$")
    ax.set_xlabel(r"$|x - x_c|$")
    ax.set_title(r"$\partial_1\partial_2 u$ inside the corner", fontsize=11)
    ax.grid(alpha=0.3, which="both")
    ax.legend(fontsize=9, loc="lower left")
    fig.savefig(path, dpi=160)
    plt.close(fig)
    return float(np.abs(lap).max()), float(np.abs(mixed).max())


def main():
    FIG.mkdir(exist_ok=True)
    knot_level_sets(FIG / "knot-level-sets.png")
    vals = plateau(FIG / "pyramid-plateau.png")
    for (st, rho), v in vals.items():
        print(f"{st:5s} rho={rho:<5} " + " ".join(f"{x:.4f}" for x in v))
    lap, mixed = jet_corner(FIG / "jet-corner.png")
    print(f"jet: max |Delta u| = {lap:.3f}, max |d1 d2 u| = {mixed:.3f} on the n = 512 grid")
    print("wrote", ", ".join(str(FIG / p) for p in ("knot-level-sets.png", "pyramid-plateau.png",
                                                     "jet-corner.png")))


if __name__ == "__main__":
    main()
