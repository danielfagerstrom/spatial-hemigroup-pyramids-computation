"""The families against what the draft proves. Run: uv run --with pytest --with numpy --with scipy pytest scripts/tests"""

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


@pytest.mark.parametrize("gamma", [1, 2, 3])
@pytest.mark.parametrize("s", [0.7, 2.0, 8.0])
def test_helmholtz_transfer_fft_and_sparse(s, gamma):
    """Both solvers have the transfer (1 + s^2 D)^-gamma, to rounding (draft Remark 3.4)."""
    want = fam.helmholtz_transfer(T1, T2, s, gamma)
    x = delta()
    u_fft = fam.helmholtz_cascade_fft(x, s, 2, 1, gamma)[0]
    u_sp = fam.helmholtz_solve_sparse(x, s, gamma)
    assert rel(dft(u_fft), want) < 1e-12
    assert rel(dft(u_sp), want) < 1e-10


@pytest.mark.parametrize("gamma", [1, 2])
@pytest.mark.parametrize("s", [0.5, 1.5, 6.0])
def test_frame_transfer(s, gamma):
    """gamma forward and backward sections per axis have the transfer lam_a^gamma (eq. 3.1)."""
    a = np.exp(-1 / s)
    y = fam.frame_pass(fam.frame_pass(delta(), a, 0, gamma), a, 1, gamma)
    assert rel(dft(y), fam.frame_transfer(T1, T2, s, gamma)) < 1e-12
    assert abs(y.sum() - 1) < 1e-12  # unit mass


def test_frame_atoms_are_the_levy_measure():
    """-log lam_a has Fourier coefficients -a^|n|/|n| off the origin: Proposition 4.3(3), eq. (4.2)."""
    n, a = 4096, 0.6
    psi = -np.log(fam.sampled_laplace_symbol(fam.frequencies(n), a))
    atoms = -scipy.fft.fft(psi).real / n
    k = np.arange(1, 12)
    assert np.max(np.abs(atoms[k] - a ** k / k)) < 1e-12
    assert np.all(atoms[1:200] > -1e-15)  # a compound Poisson law: nonnegative atoms, to rounding


def test_classical_transfers():
    sigma = 2.5
    taps = fam.gaussian_taps(sigma)
    th = fam.frequencies(256)
    got = fam.taps_transfer(taps, th)
    # sampled, truncated at 4 sigma, renormalized: close to the Gaussian where it resolves
    band = np.abs(th) < 1.2
    assert np.max(np.abs(got[band] - np.exp(-sigma ** 2 * th[band] ** 2 / 2))) < 2e-3
    # the binomial mask is exactly cos^4(theta/2)
    assert np.max(np.abs(fam.taps_transfer(fam.BINOMIAL, th) - np.cos(th / 2) ** 4)) < 1e-15


@pytest.mark.parametrize("gamma", [1, 2])
def test_cascade_identity_on_one_grid(gamma):
    """Level k is the product of the steps: sequential sparse solves, the cascade by transform
    division and the one-shot product symbol agree to rounding."""
    rng = np.random.default_rng(1)
    x = rng.standard_normal((32, 32))
    levels, s0, q = 4, 0.8, 2
    fft_levels = fam.helmholtz_cascade_fft(x, s0, q, levels, gamma)
    sp_levels = fam.helmholtz_cascade_sparse(x, s0, q, levels, gamma)
    th = fam.frequencies(32)
    sym = np.ones((32, 32))
    for k, s in enumerate(fam.cascade_ranges(s0, q, levels)):
        sym = sym * fam.helmholtz_transfer(th[:, None], th[None, :], s, gamma)
        one_shot = fam.apply_symbol(x, sym)
        assert rel(fft_levels[k], one_shot) < 1e-12
        assert rel(sp_levels[k], one_shot) < 1e-9


@pytest.mark.parametrize("gamma", [1, 2])
def test_frame_pyramid_is_exact_across_levels(gamma):
    """Sense (i) of Convention 3.0, at every level. The decimated pipeline equals the sample of
    the undecimated kernel with transfer prod_{k<n} m(q^k theta): the same array on the
    grid q^k h at every level is the dilated mask on the fine grid (noble identity)."""
    rng = np.random.default_rng(2)
    n, q, s, levels = 64, 2, 1.3, 3
    x = rng.standard_normal((n, n))
    th = fam.frequencies(n)
    y = x
    sym = np.ones((n, n))
    for k in range(1, levels + 1):
        y = fam.frame_step(y, s, gamma, q)
        sym = sym * fam.frame_transfer(q ** (k - 1) * th[:, None], q ** (k - 1) * th[None, :], s, gamma)
        ref = fam.apply_symbol(x, sym)[:: q ** k, :: q ** k]
        assert y.shape == ref.shape
        assert rel(y, ref) < 1e-12


def test_gaussian_and_binomial_pyramids_equal_their_dilated_kernels():
    rng = np.random.default_rng(3)
    n, q = 64, 2
    x = rng.standard_normal((n, n))
    th = fam.frequencies(n)
    taps = fam.gaussian_taps(1.4)
    for step, taps in ((lambda v: fam.gaussian_step(v, 1.4), taps), (fam.binomial_step, fam.BINOMIAL)):
        y, sym = x, np.ones((n, n))
        for k in range(1, 4):
            y = step(y)
            m = fam.taps_transfer(taps, q ** (k - 1) * th)
            sym = sym * m[:, None] * m[None, :]
            assert rel(y, fam.apply_symbol(x, sym)[:: q ** k, :: q ** k]) < 1e-12


def test_level_difference_is_a_laplacian():
    """Remark 3.3 on the grid: u_k - u_{k+1} = s_k^2 (-Delta_h) u_{k+1}, at index 1."""
    rng = np.random.default_rng(4)
    n = 32
    x = rng.standard_normal((n, n))
    lap = fam.periodic_laplacian(n)
    s0, q, levels = 0.9, 2, 3
    us = [x] + fam.helmholtz_cascade_fft(x, s0, q, levels, 1)
    for k, s in enumerate(fam.cascade_ranges(s0, q, levels)):
        lhs = us[k] - us[k + 1]
        rhs = s * s * (lap @ us[k + 1].ravel()).reshape(n, n)
        assert rel(lhs, rhs) < 1e-12


def test_helmholtz_discrete_laplacian_is_five_point():
    n = 16
    x = np.random.default_rng(5).standard_normal((n, n))
    direct = 4 * x - np.roll(x, 1, 0) - np.roll(x, -1, 0) - np.roll(x, 1, 1) - np.roll(x, -1, 1)
    assert rel((fam.periodic_laplacian(n) @ x.ravel()).reshape(n, n), direct) < 1e-14


def test_measures_behave_as_the_orders_say():
    """Helmholtz anisotropy is O(eps^2); the frame's does not vanish with eps; aliasing rises with eps."""
    a = [measures.anisotropy("helmholtz", e) for e in (0.1, 0.2)]
    assert 3.5 < a[1] / a[0] < 4.5
    f = [measures.anisotropy("frame", e) for e in (0.1, 0.2, 0.5)]
    assert max(f) / min(f) < 1.02 and f[0] > 5 * a[1]
    al = [measures.aliasing("frame", e, points=512) for e in (0.1, 0.5, 2.0)]
    assert al[0] < al[1] < al[2] < 1


def test_circle_spread_zone_edge_and_frame_constant():
    """None past the zone edge b eps > pi; the frame's relative spread at b = 1, gamma = 1 is the
    constant 0.0133 whatever eps."""
    assert measures.circle_spread("frame", 4.0, b=1.0) is None
    assert measures.circle_spread("frame", 1.0, b=3.2) is None
    rels = [measures.circle_spread("frame", e, gamma=1, b=1.0)[0] for e in (0.05, 0.25, 0.5, 1.0)]
    assert all(abs(r - 0.0133) < 5e-4 for r in rels)
    assert max(rels) - min(rels) < 2e-4


@pytest.mark.parametrize("gamma", [1, 2, 3])
def test_frame_step_counts_nine_gamma_per_sample(gamma):
    """Per input sample: 6 gamma along the first axis at full size plus 3 gamma along the second
    at half size, each section counting the wrap-around correction."""
    n = 256
    ops = fam.Ops()
    fam.frame_step(np.zeros((n, n)), 1.3, gamma, 2, ops)
    assert ops.total() == 9 * gamma * n * n
