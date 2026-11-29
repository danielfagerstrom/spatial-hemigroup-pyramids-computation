"""Shared definitions for the stencil checks of records/pyramids/STENCIL.md.

All symbols are in grid units: theta = h omega, rho = h/t, so that the transfer of the resolvent
of range t is m(theta) = rho^2 / (rho^2 + Dt(theta)), with Dt = h^2 D_h.

  five   the five-point Laplacian
  nine   the nine-point Mehrstellen Laplacian, (6 h^2)^{-1} [1 4 1; 4 -20 4; 1 4 1]
  star   the full Mehrstellen scheme (B - t^2 Delta_9) u = B f with B = 1 + (h^2/12) Delta_5,
         whose transfer is the resolvent of Dt_nine / (1 - Dt_five / 12)
"""

import numpy as np

STENCILS = ("five", "nine", "star")


def dt_five(tx, ty):
    return 4.0 - 2.0 * np.cos(tx) - 2.0 * np.cos(ty)


def dt_nine(tx, ty):
    cx, cy = np.cos(tx), np.cos(ty)
    return 10.0 / 3.0 - (4.0 / 3.0) * (cx + cy) - (2.0 / 3.0) * cx * cy


def dt_star(tx, ty):
    return dt_nine(tx, ty) / (1.0 - dt_five(tx, ty) / 12.0)


SYMBOL = {"five": dt_five, "nine": dt_nine, "star": dt_star}


def axes(n):
    """The frequencies of the n-point torus, in fft order."""
    return 2.0 * np.pi * np.fft.fftfreq(n)


def mesh(n):
    t = axes(n)
    return np.meshgrid(t, t, indexing="ij")


def transfer(stencil, rho, tx, ty, gamma=1):
    """The transfer (1 + t^2 D_h)^{-gamma} at the grid frequencies (tx, ty)."""
    d = SYMBOL[stencil](tx, ty)
    return (rho * rho / (rho * rho + d)) ** gamma


def kernel(stencil, rho, n, gamma=1):
    """The kernel on the n-point torus, origin at index (0, 0)."""
    tx, ty = mesh(n)
    return np.fft.ifft2(transfer(stencil, rho, tx, ty, gamma)).real


def tv(a, b):
    """Total-variation distance of two arrays of mass one: half the l^1 norm."""
    return 0.5 * np.abs(a - b).sum()


def centred_index(n):
    """Signed site index of each torus position."""
    return np.fft.fftfreq(n, 1.0 / n).round().astype(int)
