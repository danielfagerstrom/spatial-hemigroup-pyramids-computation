"""Item 4 of records/pyramids/STENCIL.md: the per-level error of the decimated Helmholtz pyramid.

A_n is the array the algorithm produces: from a unit impulse on the finest grid, n times over,
convolve with the mask of range c t in the current grid's units (rho = h/(c t) at every level) and
decimate by q, renormalizing to mass one. It is compared with two targets on the grid q^n h:

  S_n the sample of the continuum level-n kernel, with transform the product over k < n of
      (1 + b_k^2 |omega|^2)^{-1}, b_k = c t q^k, renormalized. In the plane the level-1 kernel is
      unbounded at the origin, so the origin value at level 1 is the average over the coarse cell.
  F_n the subsample of the exact cascade on the one fine grid, the product over k < n of the
      resolvents of range b_k on h Z^2, renormalized.

The line, q = 2, is recomputed first, with two masks. "sampled" is the sampled Laplace mask a = e^{-rho},
P-0001's, which should give its 6.3, 6.7, 6.6 % at rho = 1; it is the three-point resolvent at the
renormalized ratio 2 sinh(rho/2). "resolvent" is the three-point resolvent at rho itself, the plane
rows' like. The plane's row "five-renorm" is the five-point at that same renormalized ratio, at which
its kernel decays along an axis at the continuum's rate e^{-rho} per site.

"cond" is the total variation of the two laws conditioned off the origin, each restricted to the other
sites and renormalized, which does not depend on the value chosen for S at the origin; "aniso" the sup
over x of the transfer of A_n at (x, 0) against (x, x)/sqrt 2.

Run: uv run --no-project --with numpy --with scipy python scripts/stencil_pyramid_levels.py
"""

import numpy as np
from scipy.special import k0

from stencil_lib import SYMBOL, centred_index, mesh, tv

Q = 2
LEVELS = 8
RHOS = (1.0, 0.5, 0.25, 0.1)


def renormalized(rho):
    """The ratio at which the three-point resolvent is the sampled Laplace mask of ratio rho."""
    return 2.0 * np.sinh(rho / 2.0)


def resolvent_a(rho):
    """The three-point resolvent of ratio rho is the two-sided geometric sequence of this ratio."""
    b = 2.0 + rho * rho
    return (b - np.sqrt(b * b - 4.0)) / 2.0


def conditioned_tv(a, s, origin):
    """Total variation of a and s conditioned off the given site."""
    a_off, s_off = a.copy(), s.copy()
    a_off[origin] = 0.0
    s_off[origin] = 0.0
    return tv(a_off / a_off.sum(), s_off / s_off.sum())


def line_table(a, rho, levels=6, m0=1 << 14):
    """TV(A_n, S_n) and its conditioned form, for the mask a^{|n|} against the continuum at ratio rho."""
    arr = np.zeros(2 * m0 + 1)
    arr[m0] = 1.0
    m = m0
    out = []
    for n in range(1, levels + 1):
        idx = np.arange(-m, m + 1)
        mask = a ** np.abs(idx)
        mask /= mask.sum()
        arr = np.convolve(arr, mask, mode="same")[m % Q :: Q]
        m = (len(arr) - 1) // 2
        arr = arr / arr.sum()
        x = np.arange(-m, m + 1) * rho * Q**n
        s = np.zeros_like(x)
        ranges = [float(Q**k) for k in range(n)]
        for bk in ranges:
            ak = 1.0
            for bj in ranges:
                if bj != bk:
                    ak /= 1.0 - bj * bj / (bk * bk)
            s += ak * np.exp(-np.abs(x) / bk) / (2 * bk)
        s /= s.sum()
        out.append((tv(arr, s), conditioned_tv(arr, s, m)))
    return out


def plane_size(rho):
    n = int(32.0 / rho)
    n += n % 2
    return max(n, 96)


def mask_on(stencil, rho, n):
    tx, ty = mesh(n)
    return rho * rho / (rho * rho + SYMBOL[stencil](tx, ty))


def cell_average_k0(side, b, grid=1024):
    """The average over the square of the given side of K_0(|x|/b)/(2 pi b^2), by the midpoint rule."""
    u = (np.arange(grid) + 0.5) / grid * side - side / 2.0
    xx, yy = np.meshgrid(u, u, indexing="ij")
    return float(k0(np.hypot(xx, yy) / b).mean()) / (2 * np.pi * b * b)


def continuum_level(n, rho, size):
    """The sample of the continuum level on the torus of the grid q^n h, in units c t = 1."""
    idx = centred_index(size)
    h_n = rho * Q**n
    xx, yy = np.meshgrid(idx * h_n, idx * h_n, indexing="ij")
    r = np.hypot(xx, yy)
    ranges = [float(Q**k) for k in range(n)]
    out = np.zeros_like(r)
    origin = 0.0
    r_safe = np.where(r > 0, r, 1.0)
    for bk in ranges:
        ak = 1.0
        for bj in ranges:
            if bj != bk:
                ak /= 1.0 - bj * bj / (bk * bk)
        out += ak * k0(r_safe / bk) / (2 * np.pi * bk * bk)
        origin += (ak / (bk * bk)) * np.log(bk) / (2 * np.pi)
    if n == 1:
        out[0, 0] = cell_average_k0(h_n, 1.0)
    else:
        # the logarithms cancel at the origin, the sum of ak/bk^2 being zero
        out[0, 0] = origin
    return out / out.sum()


def pyramid(stencil, rho, levels):
    """A_1, ..., A_levels, each on the n-point torus of its own grid, origin at (0, 0)."""
    n = plane_size(rho)
    big = n * Q
    mask = mask_on(stencil, rho, big)
    arr = np.zeros((n, n))
    arr[0, 0] = 1.0
    out = []
    idx = centred_index(n)
    for _ in range(levels):
        pad = np.zeros((big, big))
        pad[np.ix_(idx % big, idx % big)] = arr
        res = np.fft.ifft2(np.fft.fft2(pad) * mask).real
        sub = res[:: Q, :: Q]
        arr = sub / sub.sum()
        out.append(arr.copy())
    return out


def fine_target(stencil, rho, level, n_coarse):
    """F_n on the n_coarse-point torus of the grid q^level h."""
    big = n_coarse * Q**level
    if big > 6000:
        return None
    tx, ty = mesh(big)
    d = SYMBOL[stencil](tx, ty)
    transfer = np.ones_like(d)
    for k in range(level):
        transfer = transfer * rho * rho / (rho * rho + Q ** (2 * k) * d)
    res = np.fft.ifft2(transfer).real
    sub = res[:: Q**level, :: Q**level]
    return sub / sub.sum()


def transfer_anisotropy(a, samples=48):
    """sup over x in (0, pi] of the transfer of a at (x, 0) against (x, x)/sqrt 2."""
    idx = centred_index(a.shape[0])
    best = 0.0
    for x in np.linspace(np.pi / samples, np.pi, samples):
        c1 = np.cos(x * idx)
        c2 = np.cos(x * idx / np.sqrt(2.0))
        s2 = np.sin(x * idx / np.sqrt(2.0))
        v1 = c1 @ a.sum(axis=1)
        v2 = c2 @ a @ c2 - s2 @ a @ s2
        best = max(best, abs(v1 - v2))
    return best


def plane_table(stencil, rho, mask_rho=None, label=None):
    """Print the table of one family and return its (TV, conditioned TV, origin A - S) at each level."""
    print(f"\n--- plane, {label or stencil}, rho = h/(c t) = {rho} ---")
    levels = pyramid(stencil, rho if mask_rho is None else mask_rho, LEVELS)
    table = []
    for n, a in enumerate(levels, 1):
        s = continuum_level(n, rho, a.shape[0])
        d_s = tv(a, s)
        d_c = conditioned_tv(a, s, (0, 0))
        f = fine_target(stencil, rho, n, a.shape[0]) if mask_rho is None else None
        d_f = f"{tv(a, f):.3e} (over TV(A,S) {tv(a, f) / d_s:.3f})" if f is not None else "   --    "
        print(f"  level {n}: TV(A,S) = {d_s:.3e} ({100 * d_s:7.4f} %)  cond ({100 * d_c:.3e} %)"
              f"  origin A-S = {a[0, 0] - s[0, 0]: .3e}  TV(A,F) = {d_f}"
              f"  aniso {transfer_anisotropy(a):.3e}")
        table.append((d_s, d_c, a[0, 0] - s[0, 0]))
    step = [tv(levels[i], levels[i + 1]) for i in range(LEVELS - 1)]
    print("  TV(A_n, A_{n+1}): " + "  ".join(f"{v:.3e}" for v in step)
          + "   ratios " + "  ".join(f"{step[i] / step[i + 1]:.2f}" for i in range(LEVELS - 2)))
    return table


def line_rows():
    """The line's two masks, with the checks that tie them together and to P-0001."""
    print("=== the line, q = 2, TV(A, S) at levels 1 to 6, then cond at levels 1 to 6")
    rows = {}
    for rho in RHOS:
        b = 2.0 + rho * rho
        a = resolvent_a(rho)
        assert abs(a + 1.0 / a - b) < 1e-12
        assert abs(resolvent_a(renormalized(rho)) - np.exp(-rho)) < 1e-12
        sampled = line_table(np.exp(-rho), rho)
        resolvent = line_table(a, rho)
        for label, row in (("sampled", sampled), ("resolvent", resolvent)):
            print(f"  rho = {rho}, {label}: " + "  ".join(f"{100 * v[0]:.4f} %" for v in row)
                  + "  | cond " + "  ".join(f"{100 * v[1]:.4f} %" for v in row))
        assert sampled[0][0] < 1e-12, "the sampled mask is exact at level 1"
        assert resolvent[0][0] > 1e-4, "the resolvent is not exact at level 1"
        rows[rho] = (sampled, resolvent)
    for got, want in zip(rows[1.0][0][1:4], (6.25, 6.72, 6.60)):
        assert abs(100 * got[0] - want) < 0.01, "P-0001's figures at rho = 1"
    return rows


def plateau_constant(dim, quartic, renorm, size=1 << 11, width=120.0, terms=30):
    """The rho -> 0 limit of the plateau over rho^2, to first order in the masks' errors.

    In the variable s of the coarsest mask, level infinity is C = the product over j >= 0 of
    (1 + |s|^2 / 4^j)^{-1}, and the masks' errors add C times the sum over j of (Q(s_j) + R |s_j|^2)
    / (12 (1 + |s_j|^2)), s_j = s / 2^j, with Q the quartic of the stencil's h^2 term and R = 1 for the
    renormalized range. The constant is half the L^1 norm of the inverse transform.
    """
    dx = width / size
    t = 2.0 * np.pi * np.fft.fftfreq(size, dx)
    grid = np.meshgrid(*([t] * dim), indexing="ij")
    r2 = sum(g * g for g in grid)
    product = np.ones_like(r2)
    total = np.zeros_like(r2)
    for j in range(terms):
        scale = 2.0 ** (-j)
        s2 = r2 * scale**2
        product = product / (1.0 + s2)
        q4 = quartic(*[g * scale for g in grid])
        total = total + (q4 + (s2 if renorm else 0.0)) / (12.0 * (1.0 + s2))
    symbol = product * total
    kernel_values = np.fft.ifftn(symbol).real / dx**dim
    return 0.5 * np.abs(kernel_values).sum() * dx**dim


def plateau_rows(line, plane):
    """Each measured plateau over rho^2 at rho = 0.1 against its first-order constant."""
    axial = lambda *g: sum(x**4 for x in g)
    radial = lambda *g: sum(x**2 for x in g) ** 2
    print("\n=== the plateau over rho^2: rho = 0.25, rho = 0.1, first-order constant")
    rows = (
        ("line, resolvent", 1, axial, False, lambda rho: line[rho][1][-1][0]),
        ("line, sampled", 1, axial, True, lambda rho: line[rho][0][-1][0]),
        ("five", 2, axial, False, lambda rho: plane[rho]["five"][-1][0]),
        ("five-renorm", 2, axial, True, lambda rho: plane[rho]["five-renorm"][-1][0]),
        ("nine", 2, radial, False, lambda rho: plane[rho]["nine"][-1][0]),
    )
    for label, dim, quartic, renorm, measured in rows:
        limit = plateau_constant(dim, quartic, renorm)
        at_25, at_10 = measured(0.25) / 0.25**2, measured(0.1) / 0.1**2
        print(f"  {label:16s} {at_25:.4f}  {at_10:.4f}  {limit:.4f}")
        assert abs(at_10 / limit - 1.0) < 0.05, label
    print("=== the constant is not monotone in the symbol: first-order constant at a_phi, in the plane")
    values = {}
    for label, quartic in (
        ("3/4, the five-point's radial part", lambda x, y: 0.75 * (x * x + y * y) ** 2),
        ("3/4 + cos(4 phi)/4, the five-point", axial),
        ("1, the nine-point", radial),
        ("1/2 + cos(4 phi)/2, below the five-point", lambda x, y: (x * x - y * y) ** 2),
    ):
        values[label] = plateau_constant(2, quartic, False)
        print(f"  a_phi = {label:42s} {values[label]:.4f}")
    low, five, nine, below = values.values()
    assert low < five < nine < below, "a pointwise smaller a_phi with the largest constant"


def check_rankings(line, plane):
    """What STENCIL.md § 4 reads off the tables; each line prints only after its assertion passes."""
    for rho in RHOS:
        five, nine = plane[rho]["five"], plane[rho]["nine"]
        assert five[0][0] < nine[0][0]
        assert nine[0][1] < five[0][1]
        assert all(five[i][0] < nine[i][0] for i in range(1, LEVELS))
        assert five[-1][0] > line[rho][1][-1][0] and five[-1][1] > line[rho][1][-1][1]
        assert plane[rho]["five-renorm"][-1][0] > five[-1][0]
        assert plane[rho]["five-renorm"][-1][1] > five[-1][1]
        sampled, resolvent = line[rho]
        assert all(sampled[i][0] > resolvent[i][0] for i in range(1, len(sampled)))
        assert five[0][2] >= 0.96 * five[0][0] and nine[0][2] >= 0.96 * nine[0][0]
    assert line[1.0][0][-1][1] < line[1.0][1][-1][1]
    for rho in (0.5, 0.25, 0.1):
        assert line[rho][0][-1][1] > line[rho][1][-1][1]
    for rho in (1.0, 0.5):
        assert all(plane[rho]["nine"][i][1] < plane[rho]["five"][i][1] for i in range(LEVELS))
    for rho in (0.25, 0.1):
        assert all(plane[rho]["nine"][i][1] > plane[rho]["five"][i][1] for i in range(1, LEVELS))
    for rho in RHOS:
        assert max(v[1] for v in plane[rho]["five"]) == plane[rho]["five"][0][1]
    for rho in (0.5, 0.25, 0.1):
        assert plane[rho]["nine"][0][1] < plane[rho]["nine"][1][1]
    for rho in (0.25, 0.1):
        assert plane[rho]["nine"][0][1] < plane[rho]["nine"][-1][1]
    for rho in RHOS:
        sampled, resolvent = line[rho]
        nine, renorm, five = plane[rho]["nine"], plane[rho]["five-renorm"], plane[rho]["five"]
        assert nine[-1][0] > resolvent[-1][0]
        assert (nine[-1][1] > resolvent[-1][1]) == (rho != 1.0), "nine against the three-point line, conditioned"
        assert renorm[-1][0] > sampled[-1][0] and renorm[-1][1] > sampled[-1][1]
        assert (five[-1][0] < sampled[-1][0]) == (rho <= 0.5), "five against the sampled line, with the origin"
        assert (five[-1][1] < sampled[-1][1]) == (rho <= 0.25), "five against the sampled line, conditioned"
    print("\nLevels 2, 4, 5 of the five-point over its level 8, TV and cond:")
    for rho in RHOS:
        five = plane[rho]["five"]
        print(f"  rho = {rho}: TV " + "  ".join(f"{five[n - 1][0] / five[-1][0]:.3f}" for n in (2, 4, 5))
              + "; cond " + "  ".join(f"{five[n - 1][1] / five[-1][1]:.3f}" for n in (2, 4, 5)))
    for label, row in (("sampled", 0), ("three-point", 1)):
        values = line[0.1][row]
        print(f"  line, {label}, rho = 0.1, level 2 over level 6: TV {values[1][0] / values[-1][0]:.2f},"
              f" cond {values[1][1] / values[-1][1]:.2f}")
    print("\nPlateau, TV and cond: five (level 8) > three-point line (level 6) at every rho; so is nine, except cond at rho = 1;")
    print("  five-renorm > sampled line at every rho. Five < sampled line: with the origin at rho <= 0.5, cond at rho <= 0.25.")
    print("\nAt every rho, TV: five < nine at every level; five-renorm > five at level 8; five (level 8) > three-point line (level 6).")
    print("At every rho, TV: the sampled line > the three-point line from level 2; origin A - S >= 96 % of level 1's TV, both stencils.")
    print("At every rho, cond: nine < five at n = 1; five (level 8) > three-point line (level 6); level 1 is the five-point's largest;")
    print("  five-renorm > five at level 8. The sampled line's level 6 > the three-point's at rho <= 0.5, and < it at rho = 1.")
    print("At rho >= 0.5, cond: nine < five at every level. At rho <= 0.25, cond: five < nine at n >= 2.")
    print("At rho <= 0.5, cond: the nine-point's level 1 is below its level 2; at rho <= 0.25, below its level 8.")


if __name__ == "__main__":
    line = line_rows()
    plane = {}
    for rho in RHOS:
        plane[rho] = {stencil: plane_table(stencil, rho) for stencil in ("five", "nine", "star")}
        plane[rho]["five-renorm"] = plane_table("five", rho, renormalized(rho), "five-renorm")
    check_rankings(line, plane)
    plateau_rows(line, plane)
