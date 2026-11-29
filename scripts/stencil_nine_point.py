"""Items 1 and 2 of records/pyramids/STENCIL.md: the nine-point operator and its maximum principle.

Every number of sections 1, 2 and 5 of the note is printed here. Numerics are checks, not proofs.
The grid ratio t^2/h^2 is written nu, as in the note.

Run: uv run --no-project --with numpy --with mpmath python scripts/stencil_nine_point.py
"""

from fractions import Fraction

import mpmath as mp
import numpy as np

from stencil_lib import axes, dt_five, dt_nine, dt_star, kernel, mesh, transfer


def header(s):
    print("\n=== " + s)


def weights_and_mmatrix():
    header("1.1 the M-matrix: 1 - t^2 Delta_9, in units nu = t^2/h^2")
    axis, diag, centre = 4.0 / 6.0, 1.0 / 6.0, 20.0 / 6.0
    print(f"rates: axis {axis:.6f}, diagonal {diag:.6f}, total R = {4 * axis + 4 * diag:.6f}"
          f" (centre {centre:.6f})")
    print(f"step sigma: axis {axis / centre:.6f}, diagonal {diag / centre:.6f},"
          f" mass {4 * axis / centre + 4 * diag / centre:.6f}")
    print(f"second moment per axis of sigma: {(2 * axis + 4 * diag) / centre:.6f} (3/5),"
          f" R times half of it: {centre * 0.5 * (2 * axis + 4 * diag) / centre:.6f} (1)")
    for stencil in ("five", "nine"):
        for c in (0.01, 0.1, 1.0, 10.0, 100.0):
            n = max(256, int(40 * np.sqrt(c)))
            k = kernel(stencil, 1.0 / np.sqrt(c), n)
            print(f"  {stencil} nu = {c:<6} mass {k.sum():.12f}  min {k.min():.3e}  k(0) = {k[0, 0]:.6f}")


def geometric_series():
    header("1.2 the kernel as a subordinated walk: geometric series and exponential time")
    n, c = 128, 1.0
    p = (10.0 / 3.0) * c / (1.0 + (10.0 / 3.0) * c)
    tx, ty = mesh(n)
    phi = (2.0 / 5.0) * (np.cos(tx) + np.cos(ty)) + (1.0 / 5.0) * np.cos(tx) * np.cos(ty)
    series, power = np.zeros_like(tx), np.ones_like(tx)
    for _ in range(1500):
        series += power
        power = power * p * phi
    series *= 1.0 - p
    direct = transfer("nine", 1.0, tx, ty)
    print(f"nu = 1, p = {p:.6f}: sup |geometric series - transfer| = {np.abs(series - direct).max():.2e}")
    d = dt_nine(tx, ty)
    print(f"phi against 1 - D/R: sup = {np.abs(phi - (1.0 - d * 3.0 / 10.0)).max():.2e}")
    tau = np.linspace(0.0, 60.0, 60001)
    point = 1.7
    dd = dt_nine(np.array(point), np.array(0.4))
    print(f"exponential time at one frequency: quadrature {np.trapezoid(np.exp(-tau * (1 + dd)), tau):.8f}"
          f", transfer {1.0 / (1.0 + dd):.8f}")
    levy = np.fft.ifft2(-np.log(direct)).real
    levy_off = levy.copy()
    levy_off[0, 0] = 0.0
    atoms = -levy_off
    grid = np.fft.fftfreq(n, 1.0 / n).round().astype(int)
    on_axis = (grid[:, None] == 0) | (grid[None, :] == 0)
    print(f"Levy atoms of the kernel, nu = 1: min {atoms.min():.2e}, total {atoms.sum():.6f},"
          f" off the axes {atoms[~on_axis].sum():.6f}")
    five = -np.fft.ifft2(-np.log(transfer("five", 1.0, tx, ty))).real
    five[0, 0] = 0.0
    print(f"the five-point contrast: min {five.min():.2e}, total {five.sum():.6f},"
          f" off the axes {five[~on_axis].sum():.6f}")


def cascade():
    header("1.3 the exact positive cascade, index gamma")
    n = 256
    tx, ty = mesh(n)
    r, s, t = 1.0, 1.7, 3.2
    for stencil in ("five", "nine"):
        d = dt_five(tx, ty) if stencil == "five" else dt_nine(tx, ty)
        for gamma in (1, 2):
            inc = lambda a, b: ((1 + a * a * d) / (1 + b * b * d)) ** gamma
            mix = (s * s / t / t + (1 - s * s / t / t) / (1 + t * t * d)) ** gamma
            print(f"  {stencil} gamma {gamma}: min increment "
                  f"{np.fft.ifft2(inc(s, t)).real.min():.3e}, sup |mixture^gamma - increment| "
                  f"{np.abs(mix - inc(s, t)).max():.2e}, sup |composition| "
                  f"{np.abs(inc(s, t) * inc(r, s) - inc(r, t)).max():.2e}")


def taylor():
    header("1.4 the Taylor bounds, h = 1, over sampled (x, y)")
    rng = np.random.default_rng(632)
    x, y = rng.uniform(-6.0, 6.0, (2, 2000000))
    small = rng.uniform(-1.0, 1.0, (2, 200000))
    x, y = np.concatenate([x, small[0]]), np.concatenate([y, small[1]])
    keep = x * x + y * y > 0.25  # below this the remainders are rounding
    x, y = x[keep], y[keep]
    r2 = x * x + y * y
    p6 = x**6 + 5 * x**4 * y**2 + 5 * x**2 * y**4 + y**6
    e = dt_nine(x, y) - r2 + r2 * r2 / 12.0
    print(f"nine: min E = {e.min():.3e}, max E/(P6/360) = {(e / (p6 / 360.0)).max():.6f}")
    rem = np.abs(e - p6 / 360.0) / r2**4
    print(f"nine: max |E - P6/360| / r^8 = {rem.max():.3e} (bound 1/6048 = {1 / 6048:.3e})")
    assert e.min() > -1e-9 and (e / (p6 / 360.0)).max() <= 1 + 1e-9, "nine: Taylor bound on E violated"
    assert rem.max() <= 1 / 6048, "nine: remainder bound 1/6048 violated"
    print(f"P6/r^6: min {(p6 / r2**3).min():.6f}, max {(p6 / r2**3).max():.6f}")
    e5 = dt_five(x, y) - r2 + (x**4 + y**4) / 12.0
    print(f"five: min E = {e5.min():.3e}, max E/((x^6+y^6)/360) = {(e5 / ((x**6 + y**6) / 360.0)).max():.6f}")
    assert e5.min() > -1e-9 and (e5 / ((x**6 + y**6) / 360.0)).max() <= 1 + 1e-9, "five: Taylor bound on E violated"
    tt = np.linspace(-np.pi, np.pi, 1201)
    gx, gy = np.meshgrid(tt, tt, indexing="ij")
    ratio = lambda f: (f(gx, gy) / np.where(gx**2 + gy**2 > 1e-6, gx**2 + gy**2, np.nan))
    print(f"min D/r^2 on the square: five {np.nanmin(ratio(dt_five)):.6f} (4/pi^2 = {4 / np.pi**2:.6f}),"
          f" nine {np.nanmin(ratio(dt_nine)):.6f} (8/(3 pi^2) = {8 / (3 * np.pi**2):.6f})")
    print(f"max D on the square: five {dt_five(gx, gy).max():.6f}, nine {dt_nine(gx, gy).max():.6f}")
    print("the beta family (1-beta) D_5 + beta D_x, x^2 y^2 coefficient over -h^2/12: 6 beta; isotropic at 2:")
    for beta in (0.0, 1.0 / 3.0, 0.5, 1.0):
        d = lambda a, b: (1 - beta) * dt_five(a, b) + beta * (2 - 2 * np.cos(a) * np.cos(b))
        rho = 0.02
        rng_angle = np.linspace(0, np.pi / 4, 91)
        v = d(rho * np.cos(rng_angle), rho * np.sin(rng_angle)) - rho**2 + rho**4 / 12
        print(f"  beta = {beta:.4f}: range of (D - r^2 + r^4/12)/r^4 on a circle r = {rho}:"
              f" {(v.max() - v.min()) / rho**4:.6f}")


def rotation_transfer():
    header("1.5 rotation covariance of the transfer: the range over a circle")
    angles = np.linspace(0.0, np.pi / 2.0, 181)
    print("(a) at fixed s = t|omega|: range of the transfer on the circle, and its ratio on halving rho")
    for stencil in ("five", "nine"):
        for s in (1.0, 3.0):
            prev = None
            row = []
            for rho in (0.4, 0.2, 0.1, 0.05, 0.025):
                x = rho * s
                m = transfer(stencil, rho, x * np.cos(angles), x * np.sin(angles))
                rng_m = m.max() - m.min()
                row.append(f"{rng_m:.3e}" + (f" ({prev / rng_m:.2f})" if prev else ""))
                prev = rng_m
            print(f"  {stencil} s = {s}: " + "  ".join(row))
    print("leading coefficients at s = 1: five rho^2 s^4/(24 (1+s^2)^2) ="
          f" {1 / (24 * 4):.6f} rho^2; nine rho^4 s^6/(720 (1+s^2)^2) = {1 / (720 * 4):.3e} rho^4")
    print("(b) sup over the Nyquist disc |theta| <= pi, index gamma: range/rho^2 for gamma = 1, /rho^k")
    radii = np.linspace(1e-3, np.pi, 1500)
    for stencil in ("five", "nine"):
        for gamma in (1, 2):
            row = []
            for rho in (0.4, 0.2, 0.1, 0.05, 0.025):
                best, where = 0.0, 0.0
                for x in radii:
                    m = transfer(stencil, rho, x * np.cos(angles), x * np.sin(angles), gamma)
                    v = m.max() - m.min()
                    if v > best:
                        best, where = v, x
                row.append(f"rho={rho}: {best:.3e}, /rho^2 {best / rho**2:.4f}, /rho^4 {best / rho**4:.4f},"
                           f" at |theta|={where:.2f}")
            print(f"  {stencil} gamma {gamma}:")
            for line in row:
                print("     " + line)


def rotation_sites():
    header("1.6 rotation covariance of the kernel: the sites (5k, 0) and (3k, 4k), |x|/t = 2")
    for stencil in ("five", "nine", "star"):
        prev = None
        for k in (1, 2, 4, 8, 16):
            rho = 2.0 / (5 * k)
            n = 2 * int(32 / rho)
            kk = kernel(stencil, rho, n)
            a, b = kk[5 * k, 0], kk[3 * k, 4 * k]
            rel = abs(a - b) / a
            print(f"  {stencil} k = {k:<3} rho = {rho:.4f}: relative difference {rel:.3e}"
                  + (f" (ratio {prev / rel:.2f})" if prev else ""))
            prev = rel


def three_d():
    header("1.7 d = 3: the faces, edges and corners")
    rng = np.random.default_rng(3)
    v = rng.normal(size=(3, 400000))
    v /= np.linalg.norm(v, axis=0)
    g = lambda a: 2 - 2 * np.cos(a)

    def d3(x, y, z, gam):
        beta, alpha = 2.0 / 3.0 - 2.0 * gam, 1.0 / 3.0 + gam
        f = g(x) + g(y) + g(z)
        e = 0.25 * (g(x + y) + g(x - y) + g(x + z) + g(x - z) + g(y + z) + g(y - z))
        k = 0.25 * (g(x + y + z) + g(x + y - z) + g(x - y + z) + g(x - y - z))
        return alpha * f + beta * e + gam * k

    print("isotropy check: with s6 = x^6+y^6+z^6, m42 = sum x_i^4 x_j^2 (i != j), m222 = x^2 y^2 z^2,"
          " D = r^2 - r^4/12 + (s6 + 5 m42 + 90 gam m222)/360 + ...")
    for gam in (0.0, 1.0 / 6.0, 1.0 / 3.0):
        r = 0.05
        x, y, z = r * v
        d = d3(x, y, z, gam)
        lhs = (d - r * r + r**4 / 12.0) / r**6
        ux, uy, uz = v
        s6 = ux**6 + uy**6 + uz**6
        m42 = (ux**4 * (uy**2 + uz**2) + uy**4 * (ux**2 + uz**2) + uz**4 * (ux**2 + uy**2))
        m222 = (ux * uy * uz) ** 2
        form = (s6 + 5 * m42 + 90 * gam * m222) / 360.0
        print(f"  gamma = {gam:.4f}: sup |h^4 coefficient - form| = {np.abs(lhs - form).max():.2e},"
              f" angular range of the form = {form.max() - form.min():.3e} (of r^6)")
    print("19-point (gamma = 0) weights over 1/(6 h^2): faces 2, edges 1, centre 24;"
          f" 6*2 + 12*1 = {6 * 2 + 12}; step sigma faces 1/12, edges 1/24, R = 4")
    n = 64
    t = axes(n)
    tx, ty, tz = np.meshgrid(t, t, t, indexing="ij")
    d = d3(tx, ty, tz, 0.0)
    for c in (0.1, 1.0, 5.0):
        k = np.fft.ifftn(1 / (1 + c * d)).real
        print(f"  19-point nu = {c}: mass {k.sum():.10f}, min {k.min():.3e}")


def principle():
    header("2. the implicit-Euler principle on a torus, random inputs")
    rng = np.random.default_rng(632)
    n = 128
    tx, ty = mesh(n)
    n4 = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    n8 = n4 + [(1, 1), (1, -1), (-1, 1), (-1, -1)]

    def is_max(u, nb):
        out = np.ones_like(u, dtype=bool)
        for a, b in nb:
            out &= u >= np.roll(u, (a, b), axis=(0, 1))
        return out

    for stencil in ("five", "nine", "star"):
        for rho2 in (0.2, 1.0, 5.0):
            rho = np.sqrt(rho2)
            m = transfer(stencil, rho, tx, ty)
            tot4, bad4, tot8, bad8, worst8, worst4 = 0, 0, 0, 0, 0.0, 0.0
            for _ in range(20):
                f = rng.normal(size=(n, n))
                u = np.fft.ifft2(np.fft.fft2(f) * m).real
                for nb, name in ((n4, 4), (n8, 8)):
                    mask = is_max(u, nb)
                    excess = (u - f)[mask]
                    if name == 4:
                        tot4 += mask.sum()
                        bad4 += (excess > 1e-11).sum()
                        worst4 = max(worst4, excess.max())
                    else:
                        tot8 += mask.sum()
                        bad8 += (excess > 1e-11).sum()
                        worst8 = max(worst8, excess.max())
            if stencil != "star":
                assert bad8 == 0, f"{stencil} nu = {1 / rho2}: {bad8} violations at 8-neighbour maxima"
            print(f"  {stencil} nu = {1 / rho2:<5.2f}: axis maxima {tot4} violations {bad4}"
                  f" (worst {worst4:.3f});  8-neighbour maxima {tot8} violations {bad8} (worst {worst8:.3f})")
    print("the explicit input: u(0) = 0, u(axis) = -eps, u(diagonal) = 1, eps = 0.1, otherwise 0")
    eps = 0.1
    for c in (0.1, 1.0, 10.0):
        lap = (4 * 4 * (-eps) + 4 * 1) / 6.0
        assert -c * lap < 0, f"nu = {c}: f(0) is not below u(0) = 0"
        print(f"  nu = {c}: Delta_9 u(0) h^2 ={lap:.6f}, f(0) = {-c * lap:.6f} < u(0) = 0")
    n = 64
    tx, ty = mesh(n)
    phi = np.fft.ifft2(dt_star(tx, ty)).real
    print("Fourier coefficients of Dt_star (off-diagonal part of 1 + nu Dt_star over nu):")
    for site in [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (4, 0)]:
        print(f"  Phi{site} = {phi[site]: .8f}")
    print("the explicit input for star: u(0) = 0, u(N8) = -eps, u(+-2,0), u(0,+-2) = -1, eps = 1e-3")
    for c in (0.125, 1.0, 10.0):
        eps = 1e-3
        u = np.zeros((n, n))
        for a, b in n8:
            u[a, b] = -eps
        for a, b in [(2, 0), (-2, 0), (0, 2), (0, -2)]:
            u[a, b] = -1.0
        f = np.fft.ifft2(np.fft.fft2(u) * (1 + c * dt_star(tx, ty))).real
        assert f[0, 0] < 0, f"nu = {c}: f(0) = {f[0, 0]} is not below u(0) = 0"
        print(f"  nu = {c}: f(0) = {f[0, 0]:.6f} < u(0) = 0")


def star_parts(nu, w):
    """alpha, beta, root and G z of the reduction of the note's Proposition 5, at w = cos y.

    G z is written without the quotient by beta, so that it is regular where beta vanishes.
    """
    a0, a1 = mp.mpf(2) / 3 + 10 * nu / 3, mp.mpf(1) / 6 - 4 * nu / 3
    alpha, beta = a0 + a1 * w, a1 - 2 * nu * w / 3
    root = mp.sqrt(alpha * alpha - beta * beta)
    b0 = mp.mpf(2) / 3 + w / 6
    return alpha, beta, root, -(b0 * beta - alpha / 6) / (root * (alpha + root))


def star_axis(nu, n_max, points):
    """kappa(n, 0), n = 1, ..., n_max: the trapezoid rule in y on the one-dimensional reduction."""
    total = [mp.mpf(0)] * n_max
    for j in range(points // 2 + 1):  # points is even, and the integrand is even in y
        alpha, beta, root, term = star_parts(nu, mp.cos(2 * mp.pi * j / points))
        term *= 1 if j in (0, points // 2) else 2
        z = -beta / (alpha + root)
        for i in range(n_max):
            total[i] += term
            term *= z
    return [v / points for v in total]


def star_site_2d(nu, site, points):
    """kappa(site, 0) by the two-dimensional trapezoid rule on the symbol, without the reduction."""
    cosines = [mp.cos(2 * mp.pi * j / points) for j in range(points)]
    total = mp.mpf(0)
    for i, cx in enumerate(cosines):
        phase = mp.cos(2 * mp.pi * i * site / points)
        for cy in cosines:
            num = mp.mpf(2) / 3 + (cx + cy) / 6
            den = num + nu * (mp.mpf(10) / 3 - 4 * (cx + cy) / 3 - 2 * cx * cy / 3)
            total += phase * num / den
    return total / points**2


def positivity_threshold():
    """Proposition 5 of the note: the kernel is a probability if and only if nu >= 1/8."""
    header("5.1 the positivity threshold, in high precision")
    rng = np.random.default_rng(657)
    x, y = rng.uniform(-np.pi, np.pi, (2, 2000))
    for nu in (0.05, 0.125, 1.0):
        den = (2 / 3 + 10 * nu / 3) + (1 / 6 - 4 * nu / 3) * (np.cos(x) + np.cos(y)) - 2 * nu / 3 * np.cos(x) * np.cos(y)
        num = 2 / 3 + (np.cos(x) + np.cos(y)) / 6
        assert np.abs(num / den - 1 / (1 + nu * dt_star(x, y))).max() < 1e-12, "the form of the symbol"
    print("the symbol is (2/3 + (cos x + cos y)/6) / (a0 + a1 (cos x + cos y) - (2 nu/3) cos x cos y): checked")

    mp.mp.dps = 600
    print("first negative axis site, at 600 digits (scan of 1 <= n <= 200; the value is unchanged on doubling the points):")
    cases = (("0.1249", 170, "-7.37e-246"), ("0.1245", 34, "-2.70e-52"), ("0.124", 18, "-2.46e-28"),
             ("0.123", 10, "-1.94e-16"), ("0.12", None, None), ("0.1", None, None), ("0.05", None, None))
    for text, site, referee in cases:
        nu = mp.mpf(text)
        low, high = star_axis(nu, 200, 512), star_axis(nu, 200, 1024)
        first = next(n for n, v in enumerate(high, 1) if v < 0)
        change = abs((low[first - 1] - high[first - 1]) / high[first - 1])
        assert change < mp.mpf(10) ** (-50), f"nu = {text}: the quadrature has not converged"
        assert high[199] < 0, f"nu = {text}: the even site (200, 0) is not negative"
        value = high[first - 1]
        if referee is not None:
            assert first == site, f"nu = {text}: first negative site {first}, the referee has {site}"
            assert abs(value / mp.mpf(referee) - 1) < 5e-3, f"nu = {text}: {mp.nstr(value, 4)} against {referee}"
        print(f"  nu = {text:<7} (1/8 - nu = {float(mp.mpf(1) / 8 - nu):.4f}): first negative at ({first}, 0),"
              f" kappa = {mp.nstr(value, 4)}; change on doubling {mp.nstr(change, 2)}")
    for text in ("0.125", "0.126", "0.2", "1"):
        nu = mp.mpf(text)
        values = star_axis(nu, 200, 1024)
        assert all(v > 0 for v in values), f"nu = {text}: a negative axis value"
        print(f"  nu = {text:<7}: all axis sites 1 <= n <= 200 positive; smallest {mp.nstr(min(values), 4)}")

    mp.mp.dps = 80
    print("the same values without the reduction, two-dimensional quadrature at 80 digits, 64 points per axis:")
    for text, site in (("0.124", 18), ("0.123", 10), ("0.125", 18), ("0.126", 18)):
        nu = mp.mpf(text)
        direct = star_site_2d(nu, site, 64)
        reduced = star_axis(nu, site, 256)[site - 1]
        assert abs(direct / reduced - 1) < mp.mpf(10) ** (-15), f"nu = {text}: 2-d against the reduction"
        assert (direct < 0) == (nu < mp.mpf(1) / 8), f"nu = {text}: the sign"
        print(f"  nu = {text:<6} kappa({site}, 0) = {mp.nstr(direct, 4)} (reduction {mp.nstr(reduced, 4)})")

    mp.mp.dps = 60
    print("the steps of the proof, on 2001 values of y for each nu < 1/8:")
    for text in ("0.01", "0.05", "0.0833", "0.1", "0.12", "0.1249", "0.12499"):
        nu = mp.mpf(text)
        a0, a1 = mp.mpf(2) / 3 + 10 * nu / 3, mp.mpf(1) / 6 - 4 * nu / 3
        moduli = []
        for j in range(2001):
            alpha, beta, root, _ = star_parts(nu, mp.cos(mp.pi * j / 2000))
            moduli.append(abs(beta) / (alpha + root))
        assert moduli.index(max(moduli)) == 2000, f"nu = {text}: the largest |z| is not at y = pi"
        alpha, beta, root, gz = star_parts(nu, mp.mpf(-1))
        z = -beta / (alpha + root)
        assert beta > 0 and z < 0 and gz / z < 0, f"nu = {text}: the signs at y = pi"
        assert 4 * a1 + 2 * nu < a0
        print(f"  nu = {text:<8} z(pi) = {mp.nstr(z, 6)}, the largest |z|, against |z(0)| = {mp.nstr(moduli[0], 6)},"
              f" G(pi) = {mp.nstr(gz / z, 6)}")
    print("Laplace's method: kappa(n, 0) over G(pi) z(pi)^n (2 pi n psi)^(-1/2), nu = 0.1, tending to 1:")
    mp.mp.dps = 1000
    nu = mp.mpf("0.1")
    a0, a1 = mp.mpf(2) / 3 + 10 * nu / 3, mp.mpf(1) / 6 - 4 * nu / 3
    alpha, beta, root, gz = star_parts(nu, mp.mpf(-1))
    z = -beta / (alpha + root)
    psi = (a1 * a1 + 2 * nu * a0 / 3) / (beta * root)
    values = star_axis(nu, 400, 1024)
    ratios = []
    for n in (50, 100, 200, 400):
        lead = (gz / z) * z**n / mp.sqrt(2 * mp.pi * n * psi)
        ratios.append(float(values[n - 1] / lead))
        print(f"  n = {n}: {ratios[-1]:.5f}")
    assert all(abs(b - 1) < abs(a - 1) for a, b in zip(ratios, ratios[1:])) and abs(ratios[-1] - 1) < 0.02
    mp.mp.dps = 15


def laurent_times(poly, factor):
    out = {}
    for (a, b), u in poly.items():
        for (i, j), v in factor.items():
            out[(a + i, b + j)] = out.get((a + i, b + j), 0) + u * v
    return out


def star_coefficients(terms=26):
    """The Fourier coefficients of Dt_star at (1, 1) and (2, 0), in exact rationals, with the tail's bound.

    Dt_star = (3/2) Dt_nine sum_k (-(cos x + cos y)/4)^k, and |cos x + cos y|/4 <= 1/2, Dt_nine <= 16/3.
    """
    header("5.2 the Fourier coefficients of Dt_star, exactly: the partial sum through k = 26")
    step = {(i, j): Fraction(-1, 8) for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1))}
    nine = {(0, 0): Fraction(10, 3)}
    for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        nine[(i, j)] = Fraction(-2, 3)
    for i, j in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
        nine[(i, j)] = Fraction(-1, 6)
    power, partial = {(0, 0): Fraction(1)}, {}
    for _ in range(terms + 1):
        for key, v in power.items():
            partial[key] = partial.get(key, 0) + v
        power = laurent_times(power, step)
    series = laurent_times(partial, {key: v * Fraction(3, 2) for key, v in nine.items()})
    tail = 8.0 * 2.0 ** (-terms)
    n = 64
    tx, ty = mesh(n)
    phi = np.fft.ifft2(dt_star(tx, ty)).real
    for site in ((1, 1), (2, 0)):
        value = series[site]
        assert abs(float(value) - phi[site]) <= tail, f"{site}: exact against the transform"
        assert value - Fraction(tail) > 0, f"{site}: the coefficient is not certified positive"
        print(f"  coefficient at {site}: {float(value):.7f}, tail at most {tail:.1e} in sup norm;"
              f" the transform gives {phi[site]:.7f}")


def fourth_order():
    header("5. the full Mehrstellen scheme")
    print(f"weights of B - nu Delta_9 (h = 1): axis 1/12 - 2 nu/3 <= 0 iff nu >= 1/8; diagonal -nu/6")
    n = 128
    lo, hi = 1e-3, 0.125
    print("min of the kernel against nu:")
    for c in (0.005, 0.01, 0.02, 0.05, 0.08, 0.1, 0.125, 0.2, 1.0):
        k = kernel("star", 1.0 / np.sqrt(c), n)
        print(f"  nu = {c:<6} min {k.min(): .3e} mass {k.sum():.10f}")
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        if kernel("star", 1.0 / np.sqrt(mid), n).min() < -1e-14:
            lo = mid
        else:
            hi = mid
    print(f"where the double-precision minimum on the {n}-point torus crosses -1e-14, a tolerance and no threshold:"
          f" nu = {hi:.5f}, t/h = {np.sqrt(hi):.5f}, rho = {1 / np.sqrt(hi):.4f}")
    positivity_threshold()
    star_coefficients()
    angles = np.linspace(0, np.pi / 2, 181)
    for r in (0.05, 0.1):
        x, y = r * np.cos(angles), r * np.sin(angles)
        e = (dt_star(x, y) - r * r) / r**6
        print(f"  r = {r}: (D* - r^2)/r^6 on the circle: axis {e[0]:.6f} (-1/240 = {-1 / 240:.6f}),"
              f" diagonal {e[90]:.6f} (-1/240 + 7/1440 = {-1 / 240 + 7 / 1440:.6f})")


if __name__ == "__main__":
    weights_and_mmatrix()
    geometric_series()
    cascade()
    taylor()
    rotation_transfer()
    rotation_sites()
    three_d()
    principle()
    fourth_order()
