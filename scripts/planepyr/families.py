"""The plane's pyramid families on a periodic N x N grid, with spacing h = 1.

Notation follows the draft. The grid transfer of a family is a function of theta = h*omega.
A range ``s`` is in grid units, so eps = h/s = 1/s is the one parameter the axioms leave free.

    discrete Helmholtz   (1 + s^2 D(theta))^(-gamma),  D = 4 - 2cos(theta1) - 2cos(theta2)
                         (the five-point stencil; ``stencil="nine"`` and ``"star"`` take the symbols
                         of records/pyramids/STENCIL.md, defined in stencil_lib.py)
    frame Matern         lam_a(theta1)^gamma * lam_a(theta2)^gamma, a = exp(-1/s),
                         lam_a(theta) = (1-a)^2 / (1 - 2a cos(theta) + a^2)     (draft eq. 3.1)
    Gaussian             exp(-sigma^2 |omega|^2 / 2), sampled and truncated at 4 sigma
    binomial             (cos(theta1/2) cos(theta2/2))^4,  the kernel [1,4,6,4,1]/16

A pyramid applies a step and keeps every q-th sample in each axis. ``Ops`` counts the
multiply-adds a pass performs, so the table of costs is counted and not only derived.
"""

from dataclasses import dataclass, field

import numpy as np
import scipy.fft
import scipy.ndimage
import scipy.sparse
import scipy.sparse.linalg
from scipy.signal import lfilter

from stencil_lib import SYMBOL


@dataclass
class Ops:
    """Multiply-adds by kind, counted by the passes that take an ``ops`` argument."""

    counts: dict = field(default_factory=dict)

    def add(self, kind, n):
        self.counts[kind] = self.counts.get(kind, 0) + int(n)

    def total(self):
        return sum(self.counts.values())


# ---------------------------------------------------------------- transfers

def frequencies(n):
    """theta = 2 pi k / n for the DFT of length n, as numpy orders them."""
    return 2 * np.pi * np.fft.fftfreq(n)


def laplacian_symbol(theta1, theta2):
    """D(theta), the symbol of -Delta_h for the five-point Laplacian."""
    return 4 - 2 * np.cos(theta1) - 2 * np.cos(theta2)


def sampled_laplace_symbol(theta, a):
    """lam_a(theta), draft eq. (3.1)."""
    return (1 - a) ** 2 / (1 - 2 * a * np.cos(theta) + a * a)


def helmholtz_transfer(theta1, theta2, s, gamma, stencil="five"):
    return (1 + s * s * SYMBOL[stencil](theta1, theta2)) ** (-gamma)


def frame_transfer(theta1, theta2, s, gamma):
    a = np.exp(-1.0 / s)
    return (sampled_laplace_symbol(theta1, a) * sampled_laplace_symbol(theta2, a)) ** gamma


def gaussian_taps(sigma, radius=None):
    """Sampled Gaussian on -radius..radius, renormalized to unit mass; radius = ceil(4 sigma)."""
    if radius is None:
        radius = int(np.ceil(4 * sigma))
    k = np.arange(-radius, radius + 1)
    g = np.exp(-k * k / (2 * sigma * sigma))
    return g / g.sum()


BINOMIAL = np.array([1, 4, 6, 4, 1]) / 16.0


def taps_transfer(taps, theta):
    """Transfer of a symmetric odd-length tap array, along one axis."""
    r = len(taps) // 2
    k = np.arange(-r, r + 1)
    return np.sum(taps[None, :] * np.cos(np.outer(theta, k)), axis=1)


def apply_symbol(x, symbol):
    """Multiply the DFT of x by ``symbol`` (an N x N array) and return the real inverse."""
    return scipy.fft.irfft2(scipy.fft.rfft2(x) * symbol[:, : x.shape[1] // 2 + 1], s=x.shape)


# ---------------------------------------------------------------- the cascade on one grid

def cascade_ranges(s0, q, levels):
    """Ranges s0, s0 q, s0 q^2, ...: the octave steps of the Matern ladder on one grid."""
    return [s0 * q ** k for k in range(levels)]


def helmholtz_cascade_fft(x, s0, q, levels, gamma=1, ops=None, stencil="five"):
    """Levels u_1..u_L of the exact cascade on one grid by transform division.

    u_k has transfer prod_{j<k} (1 + s_j^2 D)^(-gamma). One forward transform, one inverse per
    level and a multiplication by a symbol that already holds the power gamma.
    """
    n = x.shape[0]
    th = frequencies(n)
    D = SYMBOL[stencil](th[:, None], th[None, :])[:, : n // 2 + 1]
    X = scipy.fft.rfft2(x)
    out = []
    for s in cascade_ranges(s0, q, levels):
        X = X / (1 + s * s * D) ** gamma
        out.append(scipy.fft.irfft2(X, s=x.shape))
    if ops is not None:
        ops.add("fft", (levels + 1) * 2.5 * x.size * np.log2(x.size) + levels * 3 * X.size)
    return out


def periodic_laplacian(n):
    """-Delta_h as a sparse matrix on the periodic n x n grid, five-point stencil."""
    e = scipy.sparse.identity(n, format="csr")
    i = np.arange(n)
    up = scipy.sparse.csr_matrix((np.ones(n), (i, (i + 1) % n)), shape=(n, n))
    d = 2 * e - up - up.T
    return (scipy.sparse.kron(d, e) + scipy.sparse.kron(e, d)).tocsc()


def periodic_nine(n):
    """-Delta_9 as a sparse matrix on the periodic n x n grid: (20 I - 4 axis - diagonal) / 6."""
    i = np.arange(n)
    up = scipy.sparse.csr_matrix((np.ones(n), (i, (i + 1) % n)), shape=(n, n))
    e = scipy.sparse.identity(n, format="csr")
    ax, ay = scipy.sparse.kron(up + up.T, e), scipy.sparse.kron(e, up + up.T)
    return ((20 * scipy.sparse.identity(n * n, format="csr") - 4 * (ax + ay) - ax @ ay) / 6).tocsc()


def periodic_operators(n, stencil="five"):
    """(M0, M1, B): the system is (M0 + s^2 M1) u = B x, with B = None for the identity.

    five, nine: I + s^2 (-Delta). star, the full Mehrstellen scheme (B - s^2 Delta_9) u = B x with
    B = I + Delta_5 / 12, whose transfer is the resolvent of D_9 / (1 - D_5 / 12).
    """
    eye = scipy.sparse.identity(n * n, format="csc")
    if stencil == "five":
        return eye, periodic_laplacian(n), None
    if stencil == "nine":
        return eye, periodic_nine(n), None
    if stencil == "star":
        b = (eye - periodic_laplacian(n) / 12).tocsc()
        return b, periodic_nine(n), b
    raise ValueError(stencil)


def helmholtz_solve_sparse(x, s, gamma=1, ops=None, lap=None, stencil="five"):
    """Solve the stencil's Helmholtz system gamma times: one sparse LU, gamma back-substitutions.

    ``lap`` is the tuple of ``periodic_operators``, or for the five-point the bare matrix of -Delta_5.
    """
    n = x.shape[0]
    if lap is None:
        lap = periodic_operators(n, stencil)
    elif not isinstance(lap, tuple):
        lap = (scipy.sparse.identity(n * n, format="csc"), lap, None)
    m0, m1, b = lap
    lu = scipy.sparse.linalg.splu((m0 + s * s * m1).tocsc())
    u = x.ravel().copy()
    for _ in range(gamma):
        u = lu.solve(u if b is None else b @ u)
    if ops is not None:
        ops.add("sparse solve", gamma * (lu.L.nnz + lu.U.nnz))
        if b is not None:
            ops.add("right side", gamma * b.nnz)
    return u.reshape(n, n)


def helmholtz_cascade_sparse(x, s0, q, levels, gamma=1, ops=None, stencil="five"):
    """The same levels as ``helmholtz_cascade_fft``, level by level with a sparse solver."""
    lap = periodic_operators(x.shape[0], stencil)
    out, u = [], x
    for s in cascade_ranges(s0, q, levels):
        u = helmholtz_solve_sparse(u, s, gamma, ops, lap)
        out.append(u)
    return out


# ---------------------------------------------------------------- the frame pass

def _periodic_first_order(x, a, axis, reverse, ops):
    """y[n] = (1-a) x[n] + a y[n-1], periodic in ``axis``; anticausal when ``reverse``.

    lfilter starts at rest; the periodic solution is the rest solution plus a^(n+1) times the
    wrapped-around state, y_p[N-1] = y_rest[N-1] / (1 - a^N).
    """
    if reverse:
        x = np.flip(x, axis)
    y = lfilter([1 - a], [1, -a], x, axis=axis)
    n = x.shape[axis]
    last = np.take(y, [n - 1], axis=axis) / (1 - a ** n)
    shape = [1] * x.ndim
    shape[axis] = n
    y = y + last * (a ** (np.arange(n) + 1)).reshape(shape)
    if ops is not None:
        ops.add("recursion", 3 * x.size)  # two for the recursion, one for the wrap-around correction
    return np.flip(y, axis) if reverse else y


def frame_pass(x, a, axis, gamma=1, ops=None):
    """gamma forward and gamma backward first-order sections along one axis: lam_a^gamma."""
    for _ in range(gamma):
        x = _periodic_first_order(x, a, axis, False, ops)
        x = _periodic_first_order(x, a, axis, True, ops)
    return x


def frame_cascade(x, s0, q, levels, gamma=1, ops=None):
    """Levels of the frame Matern ladder on one grid, ranges s0, s0 q, ...: no decimation."""
    out = []
    for s in cascade_ranges(s0, q, levels):
        a = np.exp(-1.0 / s)
        x = frame_pass(frame_pass(x, a, 1, gamma, ops), a, 0, gamma, ops)
        out.append(x)
    return out


def frame_step(x, s, gamma=1, q=2, ops=None):
    """One level of the frame Matern pyramid: a pass along each axis, decimating after each.

    The passes along different axes commute, so decimating after the first axis is legal and
    halves the work of the second.
    """
    a = np.exp(-1.0 / s)
    y = frame_pass(x, a, 1, gamma, ops)[:, ::q]
    return frame_pass(y, a, 0, gamma, ops)[::q, :]


# ---------------------------------------------------------------- the pyramids

def helmholtz_step(x, s, gamma=1, q=2, solver="fft", ops=None, stencil="five"):
    """One level of the decimated discrete Helmholtz pyramid."""
    if solver == "fft":
        n = x.shape[0]
        th = frequencies(n)
        sym = helmholtz_transfer(th[:, None], th[None, :], s, gamma, stencil)
        if ops is not None:
            ops.add("fft", 2 * 2.5 * x.size * np.log2(x.size) + 3 * x.size // 2)
        return apply_symbol(x, sym)[::q, ::q]
    return helmholtz_solve_sparse(x, s, gamma, ops, stencil=stencil)[::q, ::q]


def separable_taps_step(x, taps, q=2, ops=None):
    """Filter with ``taps`` along each axis (periodic), decimating after each axis."""
    y = scipy.ndimage.convolve1d(x, taps, axis=1, mode="wrap")[:, ::q]
    if ops is not None:
        ops.add("fir", len(taps) * y.size)
    z = scipy.ndimage.convolve1d(y, taps, axis=0, mode="wrap")[::q, :]
    if ops is not None:
        ops.add("fir", len(taps) * z.size)
    return z


def gaussian_step(x, sigma, q=2, ops=None):
    return separable_taps_step(x, gaussian_taps(sigma), q, ops)


def binomial_step(x, q=2, ops=None):
    return separable_taps_step(x, BINOMIAL, q, ops)


def pyramid(x, step, levels):
    """[level 1, ..., level L] for a ``step`` that maps one level's array to the next."""
    out = []
    for _ in range(levels):
        x = step(x)
        out.append(x)
    return out
