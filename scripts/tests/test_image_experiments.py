"""The checks behind Section 6 of the computation paper (scripts/image_experiments.py).

Run: uv run --with pytest --with numpy --with scipy --with pillow --with matplotlib pytest scripts/tests
"""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import image_experiments as ie  # noqa: E402


def test_rotation_round_trip_returns_the_test_input():
    """Rotating the band-limited test input by 30 degrees and back returns it, to 1e-5."""
    x = ie.rotation_input()
    back = ie.rotate(ie.rotate(x, ie.ROT_ANGLE), -ie.ROT_ANGLE)
    assert np.linalg.norm(back - x) / np.linalg.norm(x) < 1e-5


def test_rotation_moves_a_point_as_documented():
    """rotate(., deg) moves the content at p to P p, P = [[c, s], [-s, c]] (rotation_errors relies on it)."""
    n = 128
    c = np.arange(n) - n / 2
    yy, xx = np.meshgrid(c, c, indexing="ij")
    g = np.exp(-((yy - 20) ** 2 + (xx + 10) ** 2) / 30.0)
    r = ie.rotate(g, 30.0)
    i = np.unravel_index(np.argmax(r), r.shape)
    phi = np.deg2rad(30.0)
    p = np.array([[np.cos(phi), np.sin(phi)], [-np.sin(phi), np.cos(phi)]]) @ [20.0, -10.0]
    assert np.allclose([i[0] - n / 2, i[1] - n / 2], p, atol=1.0)


def test_laplacian_identity_holds_to_rounding():
    """prop:grid-jet(1): Delta_5 u = (u - f)/s^2 for the five-point step, on a random input."""
    f = np.random.default_rng(0).standard_normal((64, 64))
    j = ie.jet(f, "five", 2.0)
    u = j["u"]
    d5 = np.roll(u, 1, 0) + np.roll(u, -1, 0) + np.roll(u, 1, 1) + np.roll(u, -1, 1) - 4 * u
    assert np.abs(d5 - j["lap"]).max() < 1e-12


def test_half_sample_hessian_is_the_continuum_form_at_v():
    """With the half-sample mixed entry the five-point Hessian has multiplier -v_i v_j/(1 + s^2|v|^2)."""
    n, s = 32, 2.0
    f = np.zeros((n, n))
    f[0, 0] = 1.0
    j = ie.jet(f, "five", s, "half")
    t1, t2 = ie.phases(n)
    v1, v2 = 2 * np.sin(t1 / 2), 2 * np.sin(t2 / 2)
    den = 1 + s * s * (v1 ** 2 + v2 ** 2)
    nyquist = (np.abs(t1) == np.pi) | (np.abs(t2) == np.pi)
    mixed = np.where(nyquist, 0.0, -v1 * v2 / den)  # the convention of ie.jet on the Nyquist lines
    for key, sym in (("h11", -v1 * v1 / den), ("h22", -v2 * v2 / den), ("h12", mixed)):
        assert np.allclose(np.fft.fft2(j[key]).real, sym, atol=1e-12)


def test_continuum_pyramid_passes_the_rotation_test():
    """The floor of the rotation test is far below every grid pyramid's residual."""
    e = ie.rotation_errors("matern", 0.5)
    assert max(e["u"], e["lap"], e["hess"]) < 1e-5
