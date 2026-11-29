# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "matplotlib", "pillow"]
# ///
"""The pyramids on images: the figures and tables of Section 6 of the computation paper.

    uv run scripts/image_experiments.py

writes four figures into figures/ and the tables between the ``<!-- table:images-… -->`` markers of
records/pyramids/MEASURED.md, Section 5. ``--no-figures`` writes the tables only. The figures:

  images-levels.png      the five-point Helmholtz pyramid of the facade photograph, levels 1-4, and
                         three pyramids' differences from the band-limited Matern pyramid
  images-zone-plate.png  level 3 of the pyramid of a zone plate: the output and the deviation of its
                         envelope from its mean on each circle, the anisotropy seen on pixels
  images-decimation.png  the decimated pyramid against the continuum levels applied to the input,
                         sampled on the level's grid: difference images and the error over rho^2
  images-jet.png         the second-order jet of the five-point pyramid of the photograph (the
                         Laplacian read off the level difference, the Hessian's determinant) and the
                         residual of a rotation test

Everything is computed on the periodic grid, h = 1, q = 2, index gamma = 1, and rho = h/s with s the
range of a step in the units of the grid it acts on, the same at every level. Each pyramid is the
code of planepyr/families.py: a family's step on the level's grid, then every second sample. The
families:

  five, nine, star  the discrete Helmholtz pyramid of the five-point, nine-point and full
                    Mehrstellen stencil, by transform division (planepyr.families.helmholtz_step)
  frame             the frame Matern pyramid, by its first-order recursions (frame_step)
  gauss             the sampled Gaussian of the same variance 2 s^2 per axis, 4 sigma taps
                    (gaussian_step), for reference
  matern            the continuum Matern step (1 + s^2 |omega|^2)^{-1} applied by the transform to
                    the band-limited interpolant of the level: the isotropic pyramid the grid
                    families approximate, computed on the same grid

Distances are root-mean-square differences in units of the input's root-mean-square contrast (its
deviation from its mean), so that a distance is comparable across levels. The images are the CC0
photograph scripts/data/facade.png (scripts/data/README.md) and synthetic inputs made here. Nothing
is random. The paper makes no claim about recognition or the statistics of natural images (adr/0002).
"""

import re
import sys
from pathlib import Path

import numpy as np
import scipy.ndimage
from scipy.ndimage import map_coordinates

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from planepyr import families as fam  # noqa: E402
from planepyr import images  # noqa: E402
from planepyr.measures import knot_kernel  # noqa: E402

ROOT = HERE.parent
FIG = ROOT / "figures"
RECORD = ROOT / "records" / "pyramids" / "MEASURED.md"
Q = 2
COLOR = {"frame": "#1b6ca8", "five": "#c1531b", "nine": "#2a8a4a", "star": "#6b4c9a",
         "gauss": "0.45", "matern": "0.1"}
NAME = {"five": "five-point", "nine": "nine-point", "star": "full Mehrstellen",
        "frame": "frame Matérn", "gauss": "Gaussian", "matern": "continuum Matérn"}


# ---------------------------------------------------------------- the pyramids

def phases(n):
    th = 2 * np.pi * np.fft.fftfreq(n)
    return np.meshgrid(th, th, indexing="ij")


def matern_symbol(n, s):
    t1, t2 = phases(n)
    return 1.0 / (1.0 + s * s * (t1 ** 2 + t2 ** 2))


def smooth(x, family, s):
    """One step of range s on the grid of x, not decimated."""
    if family in ("five", "nine", "star"):
        t1, t2 = phases(x.shape[0])
        return fam.apply_symbol(x, fam.helmholtz_transfer(t1, t2, s, 1, family))
    if family == "frame":
        a = np.exp(-1.0 / s)
        return fam.frame_pass(fam.frame_pass(x, a, 1), a, 0)
    if family == "gauss":
        taps = fam.gaussian_taps(np.sqrt(2.0) * s)
        y = scipy.ndimage.convolve1d(x, taps, axis=1, mode="wrap")
        return scipy.ndimage.convolve1d(y, taps, axis=0, mode="wrap")
    if family == "matern":
        return fam.apply_symbol(x, matern_symbol(x.shape[0], s))
    raise ValueError(family)


def step(x, family, s):
    """One level: the step, then every second sample (frame and gauss decimate between the axes,
    which commutes with their separable passes and gives the same array)."""
    if family == "frame":
        return fam.frame_step(x, s, 1, Q)
    if family == "gauss":
        return fam.gaussian_step(x, np.sqrt(2.0) * s, Q)
    return smooth(x, family, s)[::Q, ::Q]


def pyramid(x, family, s, levels):
    """[level 0 = x, level 1, ..., level L]."""
    out = [x]
    for _ in range(levels):
        out.append(step(out[-1], family, s))
    return out


def continuum_level(x, s, n):
    """The continuum level n, n Matern steps of ranges s, qs, ..., q^{n-1}s in the input's units,
    applied to the band-limited interpolant of x and sampled on the grid of level n."""
    t1, t2 = phases(x.shape[0])
    w2 = t1 ** 2 + t2 ** 2
    m = np.ones_like(w2)
    for i in range(n):
        m = m / (1.0 + (s * Q ** i) ** 2 * w2)
    return fam.apply_symbol(x, m)[:: Q ** n, :: Q ** n]


def contrast(x):
    return float(np.sqrt(np.mean((x - x.mean()) ** 2)))


def rms(a):
    return float(np.sqrt(np.mean(a ** 2)))


def facade():
    return images.licensed()["facade"]


# ---------------------------------------------------------------- 1. the levels of a photograph

LEVEL_FAMILIES = ("five", "nine", "star", "frame", "gauss")
RHO_LEVELS = (1.0, 0.5, 0.25)


def level_distances(x, rho, levels=4):
    """{family: [distance of level k from the band-limited Matern pyramid, k = 1..levels]}."""
    s = 1.0 / rho
    ref = pyramid(x, "matern", s, levels)
    c = contrast(x)
    return {f: [rms(lv - r) / c for lv, r in zip(pyramid(x, f, s, levels)[1:], ref[1:])]
            for f in LEVEL_FAMILIES}


def levels_table():
    x = facade()
    rows = ["| ρ | family | level 1 | 2 | 3 | 4 |", "|---|---|---|---|---|---|"]
    for rho in RHO_LEVELS:
        d = level_distances(x, rho)
        for f in LEVEL_FAMILIES:
            rows.append(f"| {rho} | {NAME[f]} | " + " | ".join(f"{100 * v:.3f} %" for v in d[f]) + " |")
    return "\n".join(rows)


# ---------------------------------------------------------------- 2. the zone plate

ZP_SIZE, ZP_LEVEL, ZP_RHO = 2048, 3, 0.5
ZP_CUTS = (1.0, 2.0, 3.0)
ZP_FAMILIES = ("frame", "five", "nine", "star", "gauss", "matern")


def zone_plate(n=ZP_SIZE, level=ZP_LEVEL):
    """The pair cos, sin of alpha r^2 on the n x n grid, centred, windowed to the disc r < n/2.

    The local phase frequency 2 alpha r reaches pi / 2^level at r = n/2, so that the decimations to
    the given level alias nothing, and on that level's grid it reaches pi at the window's edge.
    """
    c = np.arange(n) - n / 2
    yy, xx = np.meshgrid(c, c, indexing="ij")
    r = np.hypot(xx, yy)
    alpha = np.pi / (2 ** level * n)
    w = np.sin(0.5 * np.pi * np.clip((0.5 * n - r) / (0.03 * n), 0, 1)) ** 2
    return w * np.cos(alpha * r * r), w * np.sin(alpha * r * r)


def zone_envelope(family, rho=ZP_RHO, level=ZP_LEVEL):
    """(level of the cos plate, envelope sqrt(cos^2 + sin^2) of the two levels)."""
    zc, zs = zone_plate(level=level)
    a = pyramid(zc, family, 1.0 / rho, level)[-1]
    b = pyramid(zs, family, 1.0 / rho, level)[-1]
    return a, np.hypot(a, b)


def ring_points(m, b, rho, angles=91):
    """Points of the circle |Theta| s = b on the level grid of size m, over the angles 0..pi/4.

    On that grid the local frequency is Theta = pi r / (m/2), so the circle has radius
    r = b (m/2) / (pi s) = b rho m / (2 pi)."""
    r = b * rho * m / (2 * np.pi)
    phi = np.linspace(0, np.pi / 4, angles)
    return np.array([m / 2 + r * np.sin(phi), m / 2 + r * np.cos(phi)])


def ring_spread(env, b, rho):
    e = map_coordinates(env, ring_points(env.shape[0], b, rho), order=3)
    return float((e.max() - e.min()) / e.max())


def predicted_spread(family, b, rho, terms):
    """The relative spread of prod_{j <= terms} mask(Theta / q^j) on the circle |Theta| s = b."""
    key = "helmholtz" if family == "five" else family
    phi = np.linspace(0, np.pi / 4, 91)
    r = b * rho
    f = knot_kernel(key, r * np.cos(phi), r * np.sin(phi), rho, 1, Q, terms)
    return float((f.max() - f.min()) / f.max())


def zone_table():
    rows = ["| family | b = \\|Θ\\|s | spread on the image | level-3 kernel | knot kernel (40 factors) |",
            "|---|---|---|---|---|"]
    for f in ZP_FAMILIES:
        _, env = zone_envelope(f)
        for b in ZP_CUTS:
            meas = ring_spread(env, b, ZP_RHO)
            if f in ("frame", "five", "nine", "star"):
                p3 = f"{predicted_spread(f, b, ZP_RHO, ZP_LEVEL):.3e}"
                p40 = f"{predicted_spread(f, b, ZP_RHO, 40):.3e}"
            else:
                p3 = p40 = "–"
            rows.append(f"| {NAME[f]} | {b:g} | {meas:.3e} | {p3} | {p40} |")
    return "\n".join(rows)


# ---------------------------------------------------------------- 3. decimated against continuum

DEC_STENCILS = ("five", "nine", "star")
DEC_RHOS = (1.0, 0.5, 0.25, 0.125)
DEC_LEVELS = 5


def decimation_errors(x, family, rho, levels=DEC_LEVELS):
    s = 1.0 / rho
    c = contrast(x)
    lv = pyramid(x, family, s, levels)
    return [rms(lv[k] - continuum_level(x, s, k)) / c for k in range(1, levels + 1)]


def decimation_table():
    x = facade()
    rows = ["| stencil | ρ | level 1 | 2 | 3 | 4 | 5 | (level 1..5) / ρ² |", "|---|---|---|---|---|---|---|---|"]
    for f in DEC_STENCILS:
        for rho in DEC_RHOS:
            e = decimation_errors(x, f, rho)
            rows.append(f"| {NAME[f]} | {rho} | " + " | ".join(f"{v:.2e}" for v in e) + " | "
                        + ", ".join(f"{v / rho ** 2:.4f}" for v in e) + " |")
    return "\n".join(rows)


# ---------------------------------------------------------------- 4. the jet and a rotation

JET_LEVELS = 4
ROT_SIZE, ROT_LEVEL, ROT_BAND = 512, 2, 0.2
ROT_ANGLE = 30.0
ROT_RHOS = (1.0, 0.5, 0.25)
ROT_FAMILIES = ("matern", "five", "nine", "star", "frame")


def jet(f, family, s, mixed="half"):
    """The step u of range s applied to f on f's grid, and its second-order jet there.

    lap   the Laplacian: for the three Helmholtz stencils the identity (u - f)/s^2, which is the
          stencil's own Laplacian of u (prop:grid-jet(1) for the five-point); for the frame family
          the five-point Laplacian of u; for the continuum step the exact multiplier -|theta|^2
    h11, h22, h12  the Hessian: second differences on the diagonal, and as mixed entry either the
          product of central differences (``local``, multiplier -sin theta1 sin theta2) or the product
          of half-sample differences (``half``, multiplier -4 sin(theta1/2) sin(theta2/2), the
          non-local root of prop:grid-jet(4)); exact multipliers for the continuum step

    The mixed multipliers are odd in each phase. On the Nyquist lines |theta_i| = pi of an even
    grid their two one-sided values are opposite, and a real output takes their mean, 0, which is
    set explicitly (the half-sample one's jump there is the subject of prop:grid-jet(5)).
    """
    u = smooth(f, family, s)
    t1, t2 = phases(f.shape[0])
    nyquist = (np.abs(t1) == np.pi) | (np.abs(t2) == np.pi)
    if family == "matern":
        h11 = fam.apply_symbol(u, -t1 ** 2)
        h22 = fam.apply_symbol(u, -t2 ** 2)
        h12 = fam.apply_symbol(u, np.where(nyquist, 0.0, -t1 * t2))
        lap = h11 + h22
    else:
        h11 = np.roll(u, 1, 0) - 2 * u + np.roll(u, -1, 0)
        h22 = np.roll(u, 1, 1) - 2 * u + np.roll(u, -1, 1)
        sym = -np.sin(t1) * np.sin(t2) if mixed == "local" else -4 * np.sin(t1 / 2) * np.sin(t2 / 2)
        h12 = fam.apply_symbol(u, np.where(nyquist, 0.0, sym))
        lap = (u - f) / s ** 2 if family in ("five", "nine", "star") else h11 + h22
    return {"u": u, "lap": lap, "h11": h11, "h22": h22, "h12": h12, "det": h11 * h22 - h12 ** 2}


def jet_levels(x, s, levels=JET_LEVELS, family="five"):
    """[(f, jet of the step applied to f)] for f = level 0 .. levels-1: the step that makes level n+1,
    before its decimation, read on the grid of level n."""
    lv = pyramid(x, family, s, levels - 1)
    return [(f, jet(f, family, s)) for f in lv]


def laplacian_identity_residual(x, s, levels=JET_LEVELS):
    """max |Delta_5 u - (u - f)/s^2| over the grids of the levels, against max |(u - f)/s^2|."""
    worst, scale = 0.0, 0.0
    for f, j in jet_levels(x, s, levels):
        u = j["u"]
        d5 = np.roll(u, 1, 0) + np.roll(u, -1, 0) + np.roll(u, 1, 1) + np.roll(u, -1, 1) - 4 * u
        worst = max(worst, float(np.abs(d5 - j["lap"]).max()))
        scale = max(scale, float(np.abs(j["lap"]).max()))
    return worst, scale


def shear(img, a):
    """Shift row i along axis 1 by a (i - n/2) samples, by the transform (exact on each row's
    trigonometric interpolant)."""
    n = img.shape[0]
    k = 2 * np.pi * np.fft.fftfreq(n)
    shift = a * (np.arange(n) - n / 2)
    return np.fft.ifft(np.fft.fft(img, axis=1) * np.exp(-1j * np.outer(shift, k)), axis=1).real


def rotate(img, deg):
    """Rotation about the sample (n/2, n/2) by three shears (Paeth's decomposition)."""
    phi = np.deg2rad(deg)
    out = shear(img, -np.tan(phi / 2))
    out = shear(out.T, np.sin(phi)).T
    return shear(out, -np.tan(phi / 2))


def rotation_input(n=ROT_SIZE, band=ROT_BAND):
    """The facade, mean removed, in a disc of radius 0.3 n with a smooth edge, centred on a zero
    canvas of n x n, and band-limited to |theta| <= band * pi with a raised-cosine roll-off.

    The disc keeps the shears from wrapping. The band limit keeps the decimations to ROT_LEVEL free
    of aliasing and leaves the content of that level inside the disc |Theta| <= 0.8 pi, which each
    of the three shears enlarges by at most a factor 1.12 (that of sin 30 deg), so that no shear
    folds it past the Nyquist frequency.
    """
    x = facade()
    m = x.shape[0]
    img = np.zeros((n, n))
    o = (n - m) // 2
    img[o:o + m, o:o + m] = x - x.mean()
    c = np.arange(n) - n / 2
    yy, xx = np.meshgrid(c, c, indexing="ij")
    r = np.hypot(xx, yy)
    img *= np.sin(0.5 * np.pi * np.clip((0.3 * n - r) / (0.05 * n), 0, 1)) ** 2
    t1, t2 = phases(n)
    rb = np.hypot(t1, t2) / (np.pi * band)
    return fam.apply_symbol(img, np.sin(0.5 * np.pi * np.clip((1 - rb) / 0.15, 0, 1)) ** 2)


def rotation_errors(family, rho, mixed="half", deg=ROT_ANGLE, level=ROT_LEVEL):
    """Rotate the input, take the pyramid to ``level``, the step there and its jet, rotate back;
    the distance from the jet of the unrotated input, on the central disc, relative to its norm.

    The Hessian is compared as a tensor: the rotated-back components are turned by the rotation,
    H -> R^T H R, before the comparison (the mixed entry alone is not invariant)."""
    s = 1.0 / rho
    x0 = rotation_input()
    x1 = rotate(x0, deg)
    f0 = pyramid(x0, family, s, level)[-1]
    f1 = pyramid(x1, family, s, level)[-1]
    j0, j1 = jet(f0, family, s, mixed), jet(f1, family, s, mixed)
    m = f0.shape[0]
    c = np.arange(m) - m / 2
    yy, xx = np.meshgrid(c, c, indexing="ij")
    disc = np.hypot(xx, yy) < 0.28 * m
    back = {k: rotate(j1[k], -deg) for k in ("u", "lap", "h11", "h22", "h12")}
    # ``rotate(., deg)`` moves the content at p (axis 0, axis 1) to P p, P = [[c, s], [-s, c]];
    # so the Hessian of the rotated image at P p is P H0(p) P^T, and back = P H0 P^T at p.
    phi = np.deg2rad(deg)
    cs, sn = np.cos(phi), np.sin(phi)
    P = np.array([[cs, sn], [-sn, cs]])
    H = np.array([[back["h11"], back["h12"]], [back["h12"], back["h22"]]])
    Ht = np.einsum("ia,ij...,jb->ab...", P, H, P)
    H0 = np.array([[j0["h11"], j0["h12"]], [j0["h12"], j0["h22"]]])
    out = {k: float(np.linalg.norm((back[k] - j0[k])[disc]) / np.linalg.norm(j0[k][disc]))
           for k in ("u", "lap")}
    out["hess"] = float(np.linalg.norm((Ht - H0)[:, :, disc]) / np.linalg.norm(H0[:, :, disc]))
    out["_maps"] = (back["lap"] - j0["lap"], j0["lap"], disc)
    return out


def rotation_table():
    rows = ["| family | ρ | value u | Laplacian | Hessian, half-sample mixed | Hessian, central mixed |",
            "|---|---|---|---|---|---|"]
    for f in ROT_FAMILIES:
        for rho in ROT_RHOS:
            a = rotation_errors(f, rho, "half")
            if f == "matern":
                hl = "–"
            else:
                hl = f"{rotation_errors(f, rho, 'local')['hess']:.2e}"
            rows.append(f"| {NAME[f]} | {rho} | {a['u']:.2e} | {a['lap']:.2e} | {a['hess']:.2e} | {hl} |")
    worst, scale = laplacian_identity_residual(facade(), 2.0)
    rows.append("")
    rows.append(f"Laplacian identity on the facade, ρ = 0.5, levels 0-3: max |Δ₅u − (u − f)/s²| = "
                f"{worst:.1e}, against max |(u − f)/s²| = {scale:.3f}.")
    return "\n".join(rows)


# ---------------------------------------------------------------- the figures

def _plt():
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    # printed at the text width (6.3 in) from 10 in: 11 pt here is about 7 pt on the page
    plt.rcParams.update({"font.size": 11, "xtick.labelsize": 10.5, "ytick.labelsize": 10.5,
                         "legend.fontsize": 10})
    return plt


def _show(ax, arr, cmap="gray", lim=None, extent=None):
    kw = {"interpolation": "nearest", "cmap": cmap, "extent": extent}
    if lim is not None:
        kw.update(vmin=-lim, vmax=lim)
    im = ax.imshow(arr, **kw)
    ax.set_xticks([])
    ax.set_yticks([])
    return im


def figure_levels(path, rho=0.5, levels=4):
    plt = _plt()
    x = facade()
    s = 1.0 / rho
    ref = pyramid(x, "matern", s, levels)
    c = contrast(x)
    rows = ("five", "frame", "gauss")
    fig, axes = plt.subplots(len(rows) + 1, levels + 1, figsize=(10, 8.4), constrained_layout=True)
    five = pyramid(x, "five", s, levels)
    for k in range(levels + 1):
        _show(axes[0, k], five[k], extent=(0, 1, 0, 1))
        axes[0, k].set_title("input, 512²" if k == 0 else f"level {k}, {five[k].shape[0]}²", fontsize=11)
    axes[0, 0].set_ylabel("five-point", fontsize=11)
    for i, f in enumerate(rows, 1):
        lv = pyramid(x, f, s, levels)
        diffs = [(lv[k] - ref[k]) / c for k in range(1, levels + 1)]
        lim = max(float(np.quantile(np.abs(d), 0.999)) for d in diffs)
        axes[i, 0].axis("off")
        axes[i, 0].text(0.5, 0.5, f"{NAME[f]}\nminus band-limited\nMatérn\n\nscale ±{lim:.3f}",
                        ha="center", va="center", fontsize=11, transform=axes[i, 0].transAxes)
        for k, d in enumerate(diffs, 1):
            _show(axes[i, k], d, "RdBu_r", lim, extent=(0, 1, 0, 1))
            axes[i, k].set_title(f"{100 * rms(d):.2f} %", fontsize=10.5)
    fig.savefig(path, dpi=160)
    plt.close(fig)


def envelope_deviation(env, angles=720):
    """(env / P(r) - 1, r): P(r) is the envelope's mean over the circle of radius r, read by cubic
    interpolation at ``angles`` angles on radii a quarter sample apart and interpolated to each
    sample's radius; zero beyond 0.47 of the grid."""
    m = env.shape[0]
    radii = np.arange(0, 0.48 * m, 0.25)
    phi = np.linspace(0, 2 * np.pi, angles, endpoint=False)
    pts = np.array([m / 2 + np.outer(radii, np.sin(phi)).ravel(), m / 2 + np.outer(radii, np.cos(phi)).ravel()])
    prof = map_coordinates(env, pts, order=3).reshape(len(radii), angles).mean(axis=1)
    c = np.arange(m) - m / 2
    yy, xx = np.meshgrid(c, c, indexing="ij")
    r = np.hypot(xx, yy)
    dev = np.where(r < 0.47 * m, env / np.interp(r, radii, prof) - 1, 0.0)
    return dev, r


def figure_zone_plate(path):
    plt = _plt()
    fig, axes = plt.subplots(2, 3, figsize=(10, 6.9), constrained_layout=True)
    zc, _ = zone_plate()
    _show(axes[0, 0], zc[::4, ::4], extent=(-1, 1, -1, 1))
    axes[0, 0].set_title(f"input, {ZP_SIZE}²\n(every 4th sample)", fontsize=11)
    a, env = zone_envelope("five")
    _show(axes[0, 1], a, extent=(-1, 1, -1, 1))
    axes[0, 1].set_title(f"five-point, level {ZP_LEVEL}, {a.shape[0]}²", fontsize=11)
    im = axes[0, 2].imshow(env, cmap="gray", vmin=0, vmax=1, extent=(-1, 1, -1, 1))
    axes[0, 2].set_xticks([])
    axes[0, 2].set_yticks([])
    axes[0, 2].set_title("its envelope, from the\ncos and sin plates", fontsize=11)
    fig.colorbar(im, ax=axes[0, 2], shrink=0.75)
    for ax, f in zip(axes[1], ("frame", "five", "nine")):
        _, env = zone_envelope(f)
        dev, r = envelope_deviation(env)
        # the colour scale is the largest deviation inside the circle b = 3; outside it saturates
        lim = float(np.abs(dev[r <= ZP_CUTS[-1] * ZP_RHO * env.shape[0] / (2 * np.pi)]).max())
        im = _show(ax, dev, "RdBu_r", lim, extent=(-1, 1, -1, 1))
        for b in ZP_CUTS:
            rr = b * ZP_RHO / np.pi
            ax.add_patch(plt.Circle((0, 0), rr, fill=False, ls=":", lw=0.8, color="0.2"))
        ax.set_title(f"{NAME[f]}:\nenvelope / mean − 1", fontsize=11)
        ax.set_xlim(-0.95, 0.95)
        ax.set_ylim(-0.95, 0.95)
        fig.colorbar(im, ax=ax, shrink=0.75)
    fig.savefig(path, dpi=160)
    plt.close(fig)


def figure_decimation(path, rho=0.5, levels=4):
    plt = _plt()
    from matplotlib.lines import Line2D

    x = facade()
    s = 1.0 / rho
    c = contrast(x)
    five = pyramid(x, "five", s, levels)
    fig = plt.figure(figsize=(10, 4.3), constrained_layout=True)
    gs = fig.add_gridspec(2, 4, width_ratios=(1, 1, 1.25, 1.25))
    diffs = [(five[k] - continuum_level(x, s, k)) / c for k in range(1, levels + 1)]
    lim = max(np.abs(d).max() for d in diffs)
    for k, d in enumerate(diffs):
        ax = fig.add_subplot(gs[k // 2, k % 2])
        _show(ax, d, "RdBu_r", lim, extent=(0, 1, 0, 1))
        ax.set_title(f"level {k + 1}: {100 * rms(d):.2f} %", fontsize=11)
    ax = fig.add_subplot(gs[:, 2:])
    style = {1.0: "-", 0.5: "--", 0.25: "-.", 0.125: ":"}
    for f in DEC_STENCILS:
        for r in DEC_RHOS:
            e = decimation_errors(x, f, r)
            ax.semilogy(range(1, DEC_LEVELS + 1), [v / r ** 2 for v in e], style[r], marker="o", ms=3,
                        color=COLOR[f])
    ax.set_xlabel("level n")
    ax.set_ylabel(r"distance $/\,\rho^2$")
    ax.set_xticks(range(1, DEC_LEVELS + 1))
    ax.grid(alpha=0.3, which="both")
    h1 = [Line2D([], [], color=COLOR[f], label=NAME[f]) for f in DEC_STENCILS]
    h2 = [Line2D([], [], color="0.3", ls=style[r], label=f"ρ = {r}") for r in DEC_RHOS]
    ax.add_artist(ax.legend(handles=h1, fontsize=10.5, loc="lower left"))
    ax.legend(handles=h2, fontsize=10.5, loc="lower right")
    fig.suptitle(f"five-point, ρ = {rho}: level minus once-sampled level, scale ±{lim:.3f}", fontsize=11,
                 x=0.25, ha="center")
    fig.savefig(path, dpi=160)
    plt.close(fig)


def figure_jet(path, rho=0.5):
    """Row 1: u - f at levels 0-3. Row 2: the blobs, and s^4 det H at levels 1-3. Row 3: the rotation
    test at level 2, the Laplacian of the unrotated input and three families' residuals."""
    plt = _plt()
    from scipy.ndimage import maximum_filter

    x = facade()
    s = 1.0 / rho
    lv = jet_levels(x, s)
    fig, axes = plt.subplots(3, 4, figsize=(10, 8.2), constrained_layout=True)
    marks = []
    for n, (f, j) in enumerate(lv):
        b = s * s * j["lap"]            # = u - f, the level difference with its sign
        lim = float(np.quantile(np.abs(b), 0.999))
        _show(axes[0, n], b, "RdBu_r", lim, extent=(0, 1, 1, 0))
        axes[0, n].set_title(rf"$u - f = s^2\Delta_h u$, grid {f.shape[0]}²", fontsize=11)
        if n >= 1:
            det = s ** 4 * j["det"]
            dl = float(np.quantile(np.abs(det), 0.999))
            _show(axes[1, n], det, "PuOr_r", dl, extent=(0, 1, 1, 0))
            axes[1, n].set_title(rf"$s^4\det H$, grid {f.shape[0]}²", fontsize=11)
        # blobs: local maxima of |u - f| where det H > 0, the twelve strongest per level
        m = f.shape[0]
        score = np.where(j["det"] > 0, np.abs(b), 0.0)
        peak = (score == maximum_filter(score, size=3, mode="wrap")) & (score > 0)
        peak[:3] = peak[-3:] = False
        peak[:, :3] = peak[:, -3:] = False
        idx = np.argwhere(peak)
        for i0, i1 in idx[np.argsort(score[peak])[::-1][:12]]:
            marks.append((n, (i0 + 0.5) / m, (i1 + 0.5) / m, np.sqrt(2.0) * s / m))
    _show(axes[1, 0], x, extent=(0, 1, 1, 0))
    for n, yy, xx, r in marks:
        axes[1, 0].add_patch(plt.Circle((xx, yy), r, fill=False, lw=0.9,
                                        color=(COLOR["five"], COLOR["nine"], COLOR["frame"], COLOR["star"])[n]))
    axes[1, 0].set_title("blobs, steps from levels 0–3", fontsize=11)
    first = True
    for ax, f in zip(axes[2, 1:], ("five", "nine", "frame")):
        e = rotation_errors(f, rho)
        diff, ref, disc = e["_maps"]
        if first:
            rl = float(np.abs(ref[disc]).max())
            _show(axes[2, 0], np.where(disc, ref, 0.0), "RdBu_r", rl, extent=(0, 1, 1, 0))
            axes[2, 0].set_title(rf"rotation test: $\Delta u$, grid {ref.shape[0]}²", fontsize=11)
            first = False
        d = np.where(disc, diff, 0.0)
        lim = float(np.abs(d).max())
        _show(ax, d, "RdBu_r", lim, extent=(0, 1, 1, 0))
        ax.set_title(f"{NAME[f]}: residual {100 * e['lap']:.2f} %\n"
                     f"scale ±{lim / rl:.1e} of max", fontsize=11)
    fig.savefig(path, dpi=160)
    plt.close(fig)


# ---------------------------------------------------------------- the record

TABLES = {
    "images-levels": levels_table,
    "images-zone-plate": zone_table,
    "images-decimation": decimation_table,
    "images-rotation": rotation_table,
}


def fill(text, name, body):
    pat = re.compile(rf"(<!-- table:{name} -->\n).*?(\n<!-- /table:{name} -->)", re.S)
    if not pat.search(text):
        raise SystemExit(f"MEASURED.md has no markers for table {name!r}")
    return pat.sub(lambda m: m.group(1) + body + m.group(2), text)


def main(argv):
    sys.stdout.reconfigure(encoding="utf-8")
    if "--no-figures" not in argv:
        FIG.mkdir(exist_ok=True)
        figure_levels(FIG / "images-levels.png")
        figure_zone_plate(FIG / "images-zone-plate.png")
        figure_decimation(FIG / "images-decimation.png")
        figure_jet(FIG / "images-jet.png")
        print("wrote", ", ".join(f"figures/images-{p}.png" for p in ("levels", "zone-plate", "decimation", "jet")))
    text = RECORD.read_text(encoding="utf-8")
    for name, build in TABLES.items():
        body = build()
        print(f"<!-- table:{name} -->\n{body}\n")
        text = fill(text, name, body)
    RECORD.write_text(text, encoding="utf-8", newline="\n")
    print("wrote", RECORD.relative_to(ROOT))


if __name__ == "__main__":
    main(sys.argv[1:])
