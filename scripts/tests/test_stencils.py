"""The nine-point and the full Mehrstellen scheme against the symbols of records/pyramids/STENCIL.md."""

import sys
from pathlib import Path

import numpy as np
import pytest
import scipy.fft

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from planepyr import families as fam  # noqa: E402
from planepyr import measures  # noqa: E402

N = 64
TH = fam.frequencies(N)
T1, T2 = TH[:, None], TH[None, :]


def delta(n=N):
    x = np.zeros((n, n))
    x[0, 0] = 1.0
    return x


def dft(x):
    return scipy.fft.fft2(x).real


def rel(a, b):
    return np.max(np.abs(a - b)) / np.max(np.abs(b))


def g(x):
    return 2 - 2 * np.cos(x)


def test_symbols_of_the_note():
    """Equation (1.1): D_9 in three forms; D* = D_9 / (1 - D_5/12); and the five-point is unchanged."""
    x, y = np.meshgrid(np.linspace(-np.pi, np.pi, 41), np.linspace(-np.pi, np.pi, 37), indexing="ij")
    d9 = 10 / 3 - 4 / 3 * (np.cos(x) + np.cos(y)) - 2 / 3 * np.cos(x) * np.cos(y)
    d5 = g(x) + g(y)
    assert np.allclose(d9, 2 / 3 * (g(x) + g(y)) + (g(x + y) + g(x - y)) / 6, atol=1e-13)
    assert np.allclose(d9, d5 - g(x) * g(y) / 6, atol=1e-13)
    assert np.allclose(1 - d5 / 12, 2 / 3 * (1 + (np.cos(x) + np.cos(y)) / 4), atol=1e-13)
    s = 1.7
    for stencil, d in (("five", d5), ("nine", d9), ("star", d9 / (1 - d5 / 12))):
        assert np.allclose(fam.helmholtz_transfer(x, y, s, 2, stencil), (1 + s * s * d) ** -2, atol=1e-13)
    assert np.allclose(fam.helmholtz_transfer(x, y, s, 2), fam.helmholtz_transfer(x, y, s, 2, "five"))


def test_taylor_expansions_of_the_note():
    """Prop. 1(3): 0 <= D_9 - r^2 + r^4/12 <= P_6/360; section 5: D* = r^2 + r^6(-1/240 + 7/1440 sin^2 2phi)."""
    for rho_r, phi in [(0.3, 0.0), (0.3, np.pi / 4), (0.2, 0.5), (0.1, 1.1)]:
        x, y = rho_r * np.cos(phi), rho_r * np.sin(phi)
        r2 = rho_r**2
        d9 = fam.SYMBOL["nine"](x, y)
        p6 = x**6 + 5 * x**4 * y**2 + 5 * x**2 * y**4 + y**6
        e = d9 - r2 + r2 * r2 / 12
        assert -1e-15 <= e <= p6 / 360 * (1 + 1e-9)
        assert abs(e - p6 / 360) <= rho_r**8 / 6048
        dstar = fam.SYMBOL["star"](x, y)
        lead = r2 + rho_r**6 * (-1 / 240 + 7 / 1440 * np.sin(2 * phi) ** 2)
        assert abs(dstar - lead) < 5 * rho_r**8


def test_nine_point_minimum_ratio():
    """min D_9 / r^2 on the square |theta_i| <= pi is 8 / (3 pi^2) (Prop. 1(3))."""
    t = np.linspace(-np.pi, np.pi, 801)
    x, y = np.meshgrid(t, t, indexing="ij")
    r2 = x * x + y * y
    ratio = np.where(r2 > 0, fam.SYMBOL["nine"](x, y) / np.where(r2 > 0, r2, 1), np.inf)
    assert abs(ratio.min() - 8 / (3 * np.pi**2)) < 1e-6


@pytest.mark.parametrize("stencil", ["nine", "star"])
@pytest.mark.parametrize("gamma", [1, 2, 3])
@pytest.mark.parametrize("s", [0.7, 2.0, 8.0])
def test_transfer_fft_and_sparse(stencil, s, gamma):
    """Both solvers realize (1 + s^2 D)^-gamma for the stencil's symbol, to rounding."""
    want = fam.helmholtz_transfer(T1, T2, s, gamma, stencil)
    x = delta()
    u_fft = fam.helmholtz_cascade_fft(x, s, 2, 1, gamma, stencil=stencil)[0]
    u_sp = fam.helmholtz_solve_sparse(x, s, gamma, stencil=stencil)
    assert rel(dft(u_fft), want) < 1e-12
    assert rel(dft(u_sp), want) < 1e-10


@pytest.mark.parametrize("stencil", ["five", "nine", "star"])
def test_sparse_cascade_and_step_match_fft(stencil):
    x = np.random.default_rng(1).standard_normal((32, 32))
    a = fam.helmholtz_cascade_fft(x, 2.0, 2, 3, 2, stencil=stencil)
    b = fam.helmholtz_cascade_sparse(x, 2.0, 2, 3, 2, stencil=stencil)
    assert all(rel(u, v) < 1e-10 for u, v in zip(a, b))
    step_f = fam.helmholtz_step(x, 2.0, 1, stencil=stencil)
    step_s = fam.helmholtz_step(x, 2.0, 1, solver="sparse", stencil=stencil)
    assert step_f.shape == (16, 16) and rel(step_f, step_s) < 1e-10


def test_five_point_sparse_signature_unchanged():
    """The bare Laplacian matrix is still accepted as ``lap``."""
    x = np.random.default_rng(2).standard_normal((16, 16))
    a = fam.helmholtz_solve_sparse(x, 1.5, 2)
    b = fam.helmholtz_solve_sparse(x, 1.5, 2, lap=fam.periodic_laplacian(16))
    assert rel(a, b) < 1e-14


def test_nine_matrix_has_the_nine_point_weights():
    n = 16
    row = fam.periodic_nine(n)[0].toarray().reshape(n, n)
    assert row[0, 0] == pytest.approx(20 / 6)
    assert row[1, 0] == row[0, 1] == row[-1, 0] == row[0, -1] == pytest.approx(-4 / 6)
    assert row[1, 1] == row[1, -1] == row[-1, 1] == row[-1, -1] == pytest.approx(-1 / 6)
    assert np.count_nonzero(row) == 9


def test_mass_and_positivity():
    """Prop. 1(1): the nine-point kernel is a probability; section 5: the full scheme's is for nu >= 1/8."""
    for nu in (0.01, 1.0, 100.0):
        s = np.sqrt(nu)
        k = fam.helmholtz_solve_sparse(delta(32), s, stencil="nine")
        assert abs(k.sum() - 1) < 1e-12 and k.min() > -1e-15
    for nu in (0.2, 1.0, 10.0):
        k = fam.helmholtz_solve_sparse(delta(32), np.sqrt(nu), stencil="star")
        assert abs(k.sum() - 1) < 1e-12 and k.min() > -1e-15
    # the star scheme's kernel peaks at the origin
    k = fam.helmholtz_solve_sparse(delta(32), np.sqrt(0.2), stencil="star")
    assert k[0, 0] > k[1, 0] > 0


def test_anisotropy_and_aliasing_run_for_the_new_families():
    """Five-point > nine-point in anisotropy at a passband where D_9 is rotation-covariant at order h^4."""
    a5 = measures.anisotropy("helmholtz", 0.25)
    a9 = measures.anisotropy("nine", 0.25)
    a_star = measures.anisotropy("star", 0.25)
    assert a9 < a5 and a_star < a5
    assert a_star > a9  # the 3.5 times larger constant of section 5, here by a factor of the same order
    for f in ("nine", "star"):
        assert 0 < measures.aliasing(f, 0.5, points=256) < 1


def test_stencil_tables_and_only_validation():
    import measure_costs
    import reproduce

    rows = measure_costs.stencil_cost_table(n=256, sizes=(32,)).splitlines()
    assert len(rows) == 2 + 3
    for row in rows[2:]:
        assert row.split(" | ")[2] == "81.5"
    assert len(measure_costs.stencil_timing_table(sizes=(32,)).splitlines()) == 2 + 6
    assert len(reproduce.stencil_measures_table().splitlines()) == 2 + 2 * len(reproduce.EPS_TABLE)
    with pytest.raises(SystemExit, match="unknown table"):
        reproduce.main(["--only", "nosuch"])
    with pytest.raises(SystemExit, match="needs"):
        reproduce.main(["--only"])
