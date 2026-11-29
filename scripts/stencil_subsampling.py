"""Item 3 of records/pyramids/STENCIL.md: subsampling a member against the nearest coarse member.

S is the subsample of the fine kernel of range t, renormalized to mass one; its transfer on the
coarse torus is the alias sum over r in (Z/q)^2 of m((Theta + 2 pi r)/q), divided by its value at 0.
The coarse member of range t' has rho' = q h / t'. TV is half the l^1 norm, sup the sup norm of the
transfer difference, both on a torus large enough that the wrap-around is far below the figures.

Run: uv run --no-project --with numpy --with scipy python scripts/stencil_subsampling.py
"""

import numpy as np
from scipy.optimize import minimize_scalar

from stencil_lib import SYMBOL, axes, tv, transfer

C2 = {"five": 4.0 / np.pi**2, "nine": 8.0 / (3.0 * np.pi**2)}


def alias_sum(stencil, rho, q, n, gamma, include_zero=True):
    t = axes(n)
    tx, ty = np.meshgrid(t, t, indexing="ij")
    out = np.zeros_like(tx)
    for a in range(q):
        for b in range(q):
            if not include_zero and a == 0 and b == 0:
                continue
            ax = (tx + 2 * np.pi * a) / q
            ay = (ty + 2 * np.pi * b) / q
            out += transfer(stencil, rho, ax, ay, gamma)
    return out


def subsample(stencil, rho, q, n, gamma):
    """The transfer and the kernel of S."""
    s = alias_sum(stencil, rho, q, n, gamma)
    s = s / s[0, 0]
    return s, np.fft.ifft2(s).real


def coarse(stencil, rho_c, n, gamma):
    t = axes(n)
    tx, ty = np.meshgrid(t, t, indexing="ij")
    m = transfer(stencil, rho_c, tx, ty, gamma)
    return m, np.fft.ifft2(m).real


def nearest(stencil, rho, q, n, gamma, kernel_s):
    """The coarse range minimizing TV, by a bounded search in log(t'/t)."""

    def obj(eta):
        return tv(kernel_s, coarse(stencil, q * rho * np.exp(-eta), n, gamma)[1])

    grid = np.linspace(-2.0, 0.5, 26)
    start = grid[int(np.argmin([obj(g) for g in grid]))]
    res = minimize_scalar(obj, bounds=(start - 0.1, start + 0.1), method="bounded",
                          options={"xatol": 1e-6})
    at_t = obj(0.0)  # below the search's resolution when the discrepancy is very small
    return (1.0, at_t) if at_t <= res.fun else (np.exp(res.x), res.fun)


def size_for(rho, q):
    n = int(40.0 / (q * rho))
    n = max(n, 128)
    return min(int(2 ** np.ceil(np.log2(n))), 2048)


def y0(stencil, q):
    """The lattice sum Y_0 = sum over r != 0 of 1/Dt(2 pi r/q)."""
    total = 0.0
    for a in range(q):
        for b in range(q):
            if a or b:
                total += 1.0 / SYMBOL[stencil](np.array(2 * np.pi * a / q), np.array(2 * np.pi * b / q))
    return float(total)


def y_sup(stencil, q, n=512):
    """sup over the coarse square of the sum over r != 0 of 1/Dt((Theta + 2 pi r)/q)."""
    t = np.linspace(-np.pi, np.pi, n + 1)
    tx, ty = np.meshgrid(t, t, indexing="ij")
    best = np.zeros_like(tx)
    for a in range(q):
        for b in range(q):
            if a == 0 and b == 0:
                continue
            best += 1.0 / SYMBOL[stencil]((tx + 2 * np.pi * a) / q, (ty + 2 * np.pi * b) / q)
    return float(best.max())


def table(stencil, q, gamma, rhos):
    print(f"\n--- {stencil}, q = {q}, index {gamma} ---")
    print("  rho        TV(t'=t)    TV/rho^2   TV(nearest)  /rho^2     t'/t      sup|E|      /rho^2")
    rows = []
    for rho in rhos:
        n = size_for(rho, q)
        s_hat, s = subsample(stencil, rho, q, n, gamma)
        m_hat, m = coarse(stencil, q * rho, n, gamma)
        d = tv(s, m)
        ratio, best = nearest(stencil, rho, q, n, gamma, s)
        m2_hat, _ = coarse(stencil, q * rho / ratio, n, gamma)
        e = np.abs(s_hat - m2_hat).max()
        rows.append((rho, d, best, e))
        print(f"  {rho:<9.6f}  {d:.3e}   {d / rho**2:7.4f}   {best:.3e}    {best / rho**2:7.4f}"
              f"   {ratio:.5f}   {e:.3e}   {e / rho**2:7.4f}")
    return rows


def fit_log(rows, tail=4):
    """The slope of TV/rho^2 against log(1/rho) over the last rows."""
    x = np.array([np.log(1 / r[0]) for r in rows[-tail:]])
    y = np.array([r[2] / r[0] ** 2 for r in rows[-tail:]])
    return np.polyfit(x, y, 1)


def bounds_table():
    print("\n=== the constants of the sup bound and the limit of E/rho^2 at large s")
    for q in (2, 3, 4):
        for stencil in ("five", "nine"):
            c2 = C2[stencil]
            ys = y_sup(stencil, q)
            y = y0(stencil, q)
            limit_low = y - (q * q - 1) / 12.0
            limit_high = y - (q * q - 1) * (0.5 if stencil == "five" else 1.0) / 12.0
            print(f"  q = {q} {stencil}: Y_0 = {y:.6f}, sup Y = {ys:.6f}, q^2/(12 c^2) = {q * q / (12 * c2 * c2):.6f},"
                  f" bound constant {ys + q * q / (12 * c2 * c2):.4f};"
                  f" limit of E/rho^2 between {limit_low:.4f} and {limit_high:.4f}")


def limits():
    print("\n=== the limits of E/rho^2 as rho -> 0, t' = t")
    print("(a) at fixed Theta: G = (sum over all r of 1/Dt((Theta + 2 pi r)/q)) - q^2/Dt(Theta), sup over the square")
    t = np.linspace(-np.pi, np.pi, 801)
    tx, ty = np.meshgrid(t, t, indexing="ij")
    keep = tx**2 + ty**2 > 1e-3
    for q in (2, 3):
        for stencil in ("five", "nine", "star"):
            d = SYMBOL[stencil]
            total = sum(1.0 / d((tx[keep] + 2 * np.pi * a) / q, (ty[keep] + 2 * np.pi * b) / q)
                        for a in range(q) for b in range(q))
            g = total - q * q / d(tx[keep], ty[keep])
            print(f"  q = {q} {stencil}: sup |G| = {np.abs(g).max():.4f}")
    print("(b) at fixed s = |Theta|/(q rho): Y_0 u - (q^2 - 1) a u^2 / 12, u = s^2/(1+s^2), a = cos^4 + sin^4")
    rho = 1e-3
    q = 2
    for stencil in ("five", "nine"):
        y = y0(stencil, q)
        for s, angle in ((1.0, 0.0), (2.0, 0.0), (2.0, np.pi / 4), (8.0, np.pi / 4)):
            x, z = q * rho * s * np.cos(angle), q * rho * s * np.sin(angle)
            total = sum(transfer(stencil, rho, np.array((x + 2 * np.pi * a) / q), np.array((z + 2 * np.pi * b) / q))
                        for a in range(q) for b in range(q))
            norm = sum(transfer(stencil, rho, np.array(2 * np.pi * a / q), np.array(2 * np.pi * b / q))
                       for a in range(q) for b in range(q))
            e = total / norm - transfer(stencil, q * rho, np.array(x), np.array(z))
            u = s * s / (1 + s * s)
            aa = 1.0 if stencil == "nine" else np.cos(angle) ** 4 + np.sin(angle) ** 4
            print(f"  {stencil} s = {s} angle {angle:.3f}: E/rho^2 = {e / rho**2:.5f},"
                  f" formula {y * u - (q * q - 1) * aa * u * u / 12:.5f}")


def check_bound(rhos):
    print("\n=== the sup bound against the actual sup, t' = t, all rho")
    for q in (2, 3):
        for stencil in ("five", "nine"):
            c2 = C2[stencil]
            const = y_sup(stencil, q) + q * q / (12 * c2 * c2)
            worst = 0.0
            for rho in rhos:
                n = 256
                s_hat, _ = subsample(stencil, rho, q, n, 1)
                m_hat, _ = coarse(stencil, q * rho, n, 1)
                worst = max(worst, np.abs(s_hat - m_hat).max() / rho**2)
            assert worst <= const, f"sup bound violated: q = {q} {stencil}: {worst:.4f} > {const:.4f}"
            print(f"  q = {q} {stencil}: max over rho of sup|E|/rho^2 = {worst:.4f} <= {const:.4f}")


def index_far():
    print("\n=== a member of index >= 2 is at a fixed distance from S (index 1): s = 1, 2, in the transfer")
    print("  (1 + eta)^-g = v <= 0.52 forces (1 + 4 eta)^-g below its value at v = 0.52:")
    values = []
    for g in (2, 3, 5, 10, 100):
        eta = (1.0 / 0.52) ** (1.0 / g) - 1.0
        values.append((1 + 4 * eta) ** (-g))
        print(f"   g = {g:<4} {values[-1]:.4f}  (S has 1/5 = 0.2)")
    assert all(a > b for a, b in zip(values, values[1:])), "decreasing in g"
    assert values[0] < 0.1542 and 0.2 - values[0] > 0.02, "the gap at g = 2"


def index_limit():
    print("\n=== the limit in Prop. 3(4): rho^-2 (S - member) at index gamma against F(eta, s), rho = 1e-3, q = 2, angle 0")
    rho, q = 1e-3, 2
    big_a = (q * q - 1) / 12.0
    for stencil in ("five", "nine"):
        for gamma in (2, 3):
            for eta in (-4 * big_a, -big_a, 0.0, 1.0):
                for s in (1.0, 2.0):
                    x = q * rho * s
                    total = sum(transfer(stencil, rho, np.array((x + 2 * np.pi * a) / q), np.array(2 * np.pi * b / q), gamma)
                                for a in range(q) for b in range(q))
                    norm = sum(transfer(stencil, rho, np.array(2 * np.pi * a / q), np.array(2 * np.pi * b / q), gamma)
                               for a in range(q) for b in range(q))
                    member = transfer(stencil, q * rho * np.sqrt(1 + eta * rho * rho), np.array(x), np.array(0.0), gamma)
                    got = (total / norm - member) / rho**2
                    want = -gamma * (1 + s * s) ** (-gamma - 1) * s * s * (big_a * s * s + eta)
                    assert abs(got - want) < 1e-3, f"{stencil} gamma {gamma} eta {eta} s {s}: {got} against {want}"
            print(f"  {stencil} gamma = {gamma}: agrees within 1e-3 at eta = -4A, -A, 0, 1 and s = 1, 2")


if __name__ == "__main__":
    rhos = [1.0, 0.5, 0.25, 0.125, 1 / 16, 1 / 32, 1 / 64, 1 / 128]
    results = {}
    for q in (2, 3):
        for stencil in ("five", "nine", "star"):
            results[(stencil, q)] = table(stencil, q, 1, rhos)
    for stencil in ("five", "nine", "star"):
        table(stencil, 2, 2, rhos[:7])
    print("\n=== the logarithm: slope of TV(nearest)/rho^2 against log(1/rho), last four rows")
    for key, rows in results.items():
        slope, icpt = fit_log(rows)
        q = key[1]
        print(f"  {key[0]} q = {q}: slope {slope:.5f}, intercept {icpt:.5f};"
              f" predicted slope for five (q^2-1)/(12 pi) = {(q * q - 1) / (12 * np.pi):.5f}")
    bounds_table()
    limits()
    check_bound([2.0, 1.0, 0.5, 0.25, 0.125, 1 / 16])
    index_far()
    index_limit()
