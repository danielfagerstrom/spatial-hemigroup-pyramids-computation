"""The two measures of the price of the plane, both functions of eps = h/(c t).

Anisotropy. A family is given by its mask transfer m(theta) on the grid of spacing h = 1 with
range s = 1/eps. Its covariant knot kernel is the infinite product of draft eq. (4.1),

    F(theta) = prod_{m >= 1} m(q^-m theta),

the kernel the pyramid applies from the finest scale up to the knot. Its passband is
|omega| s <= 1, that is |theta| <= eps, cut at the Brillouin zone |theta| <= pi. On a circle
|theta| = r of the passband the spread is (max F - min F) / max F; the anisotropy is its
maximum over r in the passband. Both families have the symmetries of the square, so the
angles 0..pi/4 suffice.

Aliasing. The pyramid applies the kernel K_n(theta) = prod_{k<n} m(q^k theta) from the
original grid to level n and keeps one sample in q^n per axis. White noise through K_n has
spectral power |K_n|^2; the part outside the coarse Nyquist cell |theta_i| <= pi/q^n folds
onto the cell. The aliasing is that part's share of the total power,

    alpha_n = 1 - int_cell |K_n|^2 / int_zone |K_n|^2 .

alpha_1 is the share of one step, and by covariance every later step is the same step at
the same eps on a coarser grid.
"""

import numpy as np

from .families import frame_transfer, helmholtz_transfer


def mask(family, theta1, theta2, eps, gamma):
    """``helmholtz`` is the five-point resolvent; ``nine`` and ``star`` are the other two stencils."""
    s = 1.0 / eps
    if family == "helmholtz":
        return helmholtz_transfer(theta1, theta2, s, gamma)
    if family in ("nine", "star"):
        return helmholtz_transfer(theta1, theta2, s, gamma, family)
    if family == "frame":
        return frame_transfer(theta1, theta2, s, gamma)
    raise ValueError(family)


def knot_kernel(family, theta1, theta2, eps, gamma, q=2, terms=40):
    f = np.ones_like(theta1 * theta2)
    for m in range(1, terms + 1):
        f = f * mask(family, theta1 / q ** m, theta2 / q ** m, eps, gamma)
    return f


def anisotropy(family, eps, gamma=1, q=2, band=1.0, radii=40, angles=46):
    r_max = min(band * eps, np.pi)
    r = r_max * np.linspace(1 / radii, 1, radii)[:, None]
    phi = np.linspace(0, np.pi / 4, angles)[None, :]
    f = knot_kernel(family, r * np.cos(phi), r * np.sin(phi), eps, gamma, q)
    return float(np.max((f.max(axis=1) - f.min(axis=1)) / f.max(axis=1)))


def circle_spread(family, eps, gamma=1, b=1.0, q=2, angles=91):
    """The knot kernel on the one circle |omega| c t = b, that is |theta| = b eps.

    Returns (relative spread, absolute spread, max F), or None when b eps lies beyond the zone
    edge pi. Relative is (max F - min F)/max F, absolute is max F - min F.
    """
    r = b * eps
    if r > np.pi:
        return None
    phi = np.linspace(0, np.pi / 4, angles)
    f = knot_kernel(family, r * np.cos(phi), r * np.sin(phi), eps, gamma, q)
    top, spread = float(f.max()), float(f.max() - f.min())
    return spread / top, spread, top


def aliasing(family, eps, gamma=1, q=2, level=1, points=1024):
    th = (np.arange(points) + 0.5) * 2 * np.pi / points - np.pi
    t1, t2 = np.meshgrid(th, th, indexing="ij")
    k = np.ones_like(t1)
    for j in range(level):
        k = k * mask(family, q ** j * t1, q ** j * t2, eps, gamma)
    power = k * k
    cell = (np.abs(t1) <= np.pi / q ** level) & (np.abs(t2) <= np.pi / q ** level)
    return float(1 - power[cell].sum() / power.sum())
