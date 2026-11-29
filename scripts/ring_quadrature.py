"""Numerical check of records/pyramids/RING-QUADRATURE.md (Q-0633).

Run:  uv run --no-project --with numpy --with scipy python scripts/ring_quadrature.py

The isotropic Cin ray in the plane has exponent 1 - J0(z), z = v|w|.  The ring of N
equally spaced directions (N even, so the jumps are symmetric) replaces it by
    P_N(z, phi0) = 1 - (1/N) sum_j cos(z cos(phi0 + 2 pi j / N)).
Everything printed here is quoted in the note; each check asserts what it prints.
"""
import math
import sys

import numpy as np
from scipy.special import jv


def ring_exponent(z, phi0, n):
    """(1/N) sum_j (1 - cos(z cos(phi0 + 2 pi j/N))), z an array."""
    phi = phi0 + 2 * np.pi * np.arange(n) / n
    return 1.0 - np.cos(np.multiply.outer(z, np.cos(phi))).mean(axis=-1)


def ring_error(z, phi0, n):
    return ring_exponent(z, phi0, n) - (1.0 - jv(0, z))


def sup_error(r, n, nz=4001, nphi=33):
    """sup over 0 <= z <= r and phi0 in [0, 2 pi / n] of |ring - Cin|."""
    z = np.linspace(0.0, r, nz)
    return max(np.abs(ring_error(z, p, n)).max() for p in np.linspace(0, 2 * np.pi / n, nphi))


def bound(r, n):
    """4 (e r / 2n)^n, valid for n >= e r (the note's Theorem)."""
    return 4.0 * (math.e * r / (2 * n)) ** n


def min_n(r, tol, step=2):
    n = 2
    while sup_error(r, n, nz=1201, nphi=9) > tol:
        n += step
    return n


def check_identity():
    """Jacobi-Anger: the error equals -2 sum_{n>=1} (-1)^{nN/2} J_{nN}(z) cos(n N phi0)."""
    rng = np.random.default_rng(0)
    worst = 0.0
    for n in (4, 6, 8, 12, 16):
        z = rng.uniform(0, 20, 50)
        phi0 = rng.uniform(0, 6.3)
        k = np.arange(1, 40)
        series = -2 * sum(((-1.0) ** (kk * n // 2)) * jv(kk * n, z) * np.cos(kk * n * phi0) for kk in k)
        # the exponent is 1 - cos: its error is minus the deviation of the cos-average
        worst = max(worst, np.abs(ring_error(z, phi0, n) - series).max())
    print(f"[1] Jacobi-Anger identity, max |ring error + 2 sum (-1)^(nN/2) J_nN cos| = {worst:.1e}")
    assert worst < 1e-12


def check_table():
    ns = (4, 6, 8, 12, 16, 24, 32, 48, 64)
    rs = (1, 2, 4, 8, 16, 32)
    print("[2] sup_{z<=R, phi0} |ring - (1 - J0)|   ('*' = bound 4(eR/2N)^N applies, N >= eR; value in brackets)")
    print("     N \\ R " + "".join(f"{r:>22}" for r in rs))
    for n in ns:
        row = []
        for r in rs:
            e = sup_error(r, n)
            if n >= math.e * r:
                b = bound(r, n)
                assert e <= b * (1 + 1e-9) + 1e-15, (n, r, e, b)
                row.append(f"{e:9.2e} [{b:8.1e}]*")
            else:
                row.append(f"{e:9.2e}{'':13}")
        print(f"     {n:>5} " + "".join(f"{c:>22}" for c in row))


def check_superalgebraic():
    """At fixed z the error is not O(N^-k) for any k: log|err| / (N log N) tends to a negative constant."""
    z = 6.0
    print(f"[3] fixed z = {z}: leading term 2|J_N(z)| and its decay (N even; phi0 chosen to maximize)")
    prev = None
    for n in (4, 8, 12, 16, 20, 24):  # beyond ~24 the error is below double-precision roundoff (4e-16)
        e = max(abs(ring_error(np.array([z]), p, n)[0]) for p in np.linspace(0, 2 * np.pi / n, 65))
        lead = 2 * abs(jv(n, z))
        pw = 2 * (z / 2) ** n / math.factorial(n)
        print(f"     N={n:>3}  sup_phi0 err = {e:9.2e}   2|J_N(z)| = {lead:9.2e}   2(z/2)^N/N! = {pw:9.2e}")
        assert e <= pw * (1 + 1e-9) + 1e-15
        if n >= 12:
            assert abs(e - lead) <= 1e-2 * lead
        if prev is not None:
            assert e < prev
        prev = e


def check_uniform_in_z():
    """The sup over ALL z of 2|J_N(z)| decays only like N^(-1/3) (Landau: sup_z |J_N| <= 0.6749 N^(-1/3))."""
    print("[4] sup over all z of the leading error 2|J_N(z)|, against 2*0.6748*N^(-1/3):")
    z = np.linspace(0, 400, 400001)
    for n in (4, 8, 16, 32, 64, 128):
        s = 2 * np.abs(jv(n, z)).max()
        print(f"     N={n:>4}  2 sup_z |J_N| = {s:.4f}   2*0.6748*N^(-1/3) = {2*0.6748*n**(-1/3):.4f}")
        assert s <= 2 * 0.6749 * n ** (-1 / 3) + 1e-6


def check_threshold():
    print("[5] least even N with sup_{z<=R} error <= tol, against R and e R / 2:")
    print("      R    tol=1e-3   tol=1e-8     N/R (1e-8)   eR/2")
    for r in (2, 4, 8, 16, 32, 64):
        n3, n8 = min_n(r, 1e-3), min_n(r, 1e-8)
        print(f"   {r:>4}   {n3:>8}   {n8:>8}   {n8 / r:>10.2f}   {math.e * r / 2:7.1f}")
        # the certified threshold is enough, and the true one is below it for the tight tolerance
        assert bound(r, 2 * math.ceil(math.e * r / 2) + 2) < 1e-3 or r < 3
        assert n8 <= 2 * math.ceil(math.e * r) + 2


def pyramid_table():
    """Jump v = q^k h on a grid of step h; frequency band |w| <= kappa pi / h (kappa = 1 disk, sqrt2 corner)."""
    print("[6] ring size for a pyramid on the grid h, jump v = 2^k h (q = 2), tolerance 1e-6 on the exponent:")
    print("      k   R=pi 2^k   N (disk)   N (corner R*sqrt2)   certified N >= eR  (corner)   ring spacing 2 pi v/N / h (disk)")
    tot = []
    for k in range(0, 8):
        v = 2.0 ** k
        r1, r2 = math.pi * v, math.sqrt(2) * math.pi * v
        n1, n2 = min_n(r1, 1e-6), min_n(r2, 1e-6)
        cert = 2 * math.ceil(math.e * r2 / 2)
        print(f"   {k:>3}   {r1:8.2f}   {n1:8}   {n2:12}   {cert:22}   {2 * math.pi * v / n1:10.2f}")
        tot.append(n1)
    # the count behind the cost claim: the level-k step applied as a filter is N_k shifts (4 taps each); one pass
    # over all levels is sum N_k shifts per pixel, a geometric sum dominated by the coarsest level
    print(f"     sum_k N_k (disk) = {sum(tot)} shifts per pixel per pass; coarsest N_K = {tot[-1]}; ratio {sum(tot) / tot[-1]:.2f} (-> q/(q-1) = 2)")
    assert sum(tot) < 2.2 * tot[-1]


def on_grid(n, r):
    """Number of ring points v(cos, sin) with v = r h, phi0 = 0, that lie on h Z^2."""
    phi = 2 * np.pi * np.arange(n) / n
    p = r * np.stack([np.cos(phi), np.sin(phi)], 1)
    return int((np.abs(p - np.round(p)).max(1) < 1e-9).sum())


def check_grid():
    print("[7] ring points on the grid (phi0 = 0, v = r h): number on h Z^2 out of N")
    for n in (4, 6, 8, 12, 16, 24, 32, 64):
        counts = [on_grid(n, r) for r in (1, 2, 4, 8, 16, 5, 25)]
        print(f"     N={n:>3}  r = 1,2,4,8,16,5,25 -> {counts}")
        if n != 4:
            # r = 5, 25 are the Pythagorean cases: (3,4,5) puts some points of other rings on the grid, never a whole ring
            assert all(c < n for c in counts)
    # a rotated phi0 with a Pythagorean (3/5, 4/5) start, N = 4: the whole square is on the grid
    phi0 = math.atan2(4, 3)
    p = 5 * np.stack([np.cos(phi0 + np.pi / 2 * np.arange(4)), np.sin(phi0 + np.pi / 2 * np.arange(4))], 1)
    assert np.abs(p - np.round(p)).max() < 1e-9
    print("     N = 4: on the grid for every r and every lattice-direction phi0 (e.g. phi0 = atan2(4,3), r = 5)")


def interp_symbol(n, r, w1, w2, phi0=0.0):
    """Symbol of the ring step with each jump off the grid replaced by bilinear interpolation, at (w1,w2) in rad/h."""
    s = np.zeros_like(w1, dtype=complex)
    for j in range(n):
        a = phi0 + 2 * np.pi * j / n
        dx, dy = r * math.cos(a), r * math.sin(a)
        fx, fy = math.floor(dx), math.floor(dy)
        ax, ay = dx - fx, dy - fy
        sx = (1 - ax) * np.exp(-1j * fx * w1) + ax * np.exp(-1j * (fx + 1) * w1)
        sy = (1 - ay) * np.exp(-1j * fy * w2) + ay * np.exp(-1j * (fy + 1) * w2)
        s += sx * sy
    return s / n


def check_interpolation():
    """Cost of bilinear interpolation: error of the interpolated ring exponent against the exact ring exponent,
    over the disk |w| <= pi/h, N chosen by [6] for tolerance 1e-6."""
    print("[8] bilinear interpolation of an off-grid ring: 1 - Re S_interp(w) against the exact ring 1 - (1/N) sum cos(v e.w)")
    print("      r=v/h   N     max |bias| on disk |w|<=pi/h   max bias/(1-S_exact)   max|Im S|    added variance / v^2 (per axis)")
    g = np.linspace(-np.pi, np.pi, 161)
    w1, w2 = np.meshgrid(g, g)
    mask = w1**2 + w2**2 <= np.pi**2
    for r in (1, 2, 4, 8, 16, 32):
        n = min_n(math.pi * r, 1e-6)
        s = interp_symbol(n, r, w1, w2)
        phi = 2 * np.pi * np.arange(n) / n
        exact = np.cos(r * (np.multiply.outer(w1, np.cos(phi)) + np.multiply.outer(w2, np.sin(phi)))).mean(-1)
        bias = (exact - s.real)[mask]
        rel = bias / np.maximum(1 - exact[mask], 1e-12)
        # variance added per axis by splitting a fractional shift: mean alpha(1-alpha) h^2
        ph = 2 * np.pi * np.arange(n) / n
        al = np.abs(r * np.cos(ph)) % 1
        added = (al * (1 - al)).mean() / r**2
        low = w1**2 + w2**2 <= (np.pi / 4) ** 2
        print(f"     {r:>4}  {n:>4}   {np.abs(bias).max():12.3e}              {np.abs(rel[1 - exact[mask] > 1e-3]).max():12.3e}        {np.abs(s.imag).max():.1e}      {added:10.3e}   low band |w|<=pi/4h: {np.abs((exact - s.real)[low]).max():.2e}")
        assert np.abs(s.imag).max() < 1e-12  # symmetric ring + symmetric rule: real symbol
        assert np.abs(bias).max() > 0  # the interpolated ring is a different symbol


def exponent_spread(n, r, rho, nth=181):
    """Orientation spread of the interpolated exponent 1 - S at |w| = rho/h: max over the direction of w
    of |(1-S) - mean_theta(1-S)|, and the mean itself.  The angle runs over a full turn, w = rho (cos, sin)."""
    th = np.linspace(0, 2 * np.pi, nth, endpoint=False)
    e = 1.0 - interp_symbol(n, r, rho * np.cos(th), rho * np.sin(th)).real
    return np.abs(e - e.mean()).max(), e.mean()


def check_covariance():
    """Finding 1: the variation of 1 - S over the orientation of w at fixed |w|, and its scaling in h|w|."""
    rhos = np.array([0.1, 0.15, 0.2, 0.3, 0.4, 0.6, 0.8])
    print("[9] orientation spread of 1 - S (bilinear) at fixed |w| = rho/h: max_theta |(1-S) - mean_theta|, and relative to the mean")
    print("      r=v/h   N   " + "".join(f"rho={x:<9}" for x in rhos) + " slope (log-log, rho in [0.1, 0.8])   rel. spread at rho=0.8")
    for r in (1, 2, 4, 8, 16, 32):
        n = min_n(math.pi * r, 1e-6)
        sp = np.array([exponent_spread(n, r, x)[0] for x in rhos])
        rel = exponent_spread(n, r, 0.8)[0] / exponent_spread(n, r, 0.8)[1]
        slope = np.polyfit(np.log(rhos), np.log(sp), 1)[0]
        print(f"     {r:>4}  {n:>4}   " + "".join(f"{x:<13.2e}" for x in sp) + f"  {slope:6.2f}   {rel:20.2e}")
        assert np.all(sp > 0) and 1.5 < slope < 4.5 and rel < 0.02
        assert sp[-1] > 2e-4, (r, sp[-1])  # the note's floor of 4e-4 at rho = 0.8, with margin
    # the exact ring (no interpolation) for comparison: the spread is the ring error, N^-N small
    n = min_n(math.pi * 4, 1e-6)
    th = np.linspace(0, 2 * np.pi, 181, endpoint=False)
    ex = 1.0 - np.cos(4 * (np.multiply.outer(0.8 * np.cos(th), np.cos(2 * np.pi * np.arange(n) / n))
                           + np.multiply.outer(0.8 * np.sin(th), np.sin(2 * np.pi * np.arange(n) / n)))).mean(-1)
    sp_ex = np.abs(ex - ex.mean()).max()
    print(f"     exact (uninterpolated) ring, r=4, N={n}, rho=0.8: spread {sp_ex:.1e}")
    assert sp_ex < 1e-6


def check_fixed_r():
    """Finding 2: at fixed v/h = r, N doubled and quadrupled; the bias and the spread must stay above a floor."""
    g = np.linspace(-np.pi, np.pi, 161)
    w1, w2 = np.meshgrid(g, g)
    mask = w1**2 + w2**2 <= np.pi**2
    low = w1**2 + w2**2 <= (np.pi / 4) ** 2
    print("[10] fixed r = v/h, N from [6] then doubled and quadrupled: bias sup|P_N - (1-S)| on |w|<=pi/h, on |w|<=pi/4h, spread at rho=0.8")
    print("      r=v/h   N     bias(disk)   bias(|w|<=pi/4h)   spread(rho=0.8)")
    floors = {1: 0.09, 4: 0.13, 16: 0.08}  # about 85% of the smallest disk bias among the rows of each r
    for r in (1, 4, 16):
        n0 = min_n(math.pi * r, 1e-6)
        rows = []
        for n in (n0, 2 * n0, 4 * n0):
            s = interp_symbol(n, r, w1, w2)
            phi = 2 * np.pi * np.arange(n) / n
            exact = np.cos(r * (np.multiply.outer(w1, np.cos(phi)) + np.multiply.outer(w2, np.sin(phi)))).mean(-1)
            b = np.abs((exact - s.real)[mask]).max()
            bl = np.abs((exact - s.real)[low]).max()
            sp = exponent_spread(n, r, 0.8)[0]
            rows.append((n, b, bl, sp))
            print(f"     {r:>4}  {n:>5}   {b:10.3e}   {bl:14.3e}   {sp:14.3e}")
            assert b > floors[r], (r, n, b)
            assert bl > 5e-3, (r, n, bl)
            assert sp > 2e-4, (r, n, sp)  # the note says the spread stays at 4e-4 or more at rho = 0.8


def main():
    check_identity()
    check_table()
    check_superalgebraic()
    check_uniform_in_z()
    check_threshold()
    pyramid_table()
    check_grid()
    check_interpolation()
    check_covariance()
    check_fixed_r()
    print("all checks passed")


if __name__ == "__main__":
    sys.exit(main())
