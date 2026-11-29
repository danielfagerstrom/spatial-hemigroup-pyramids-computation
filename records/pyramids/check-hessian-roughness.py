"""Check the roughness of the index-1 Matérn Hessian claimed after Corollary 7.3.

Two checks, on a periodic square of side L with t = 1, by FFT:

1. White noise of unit intensity. The variance of d^alpha(G_t * W) is the
   Riemann sum of omega^(2 alpha) / (1 + |omega|^2)^2 over the grid's
   frequencies, divided by L^2. In the plane it should converge for the value,
   grow like log N for a first derivative, and like N^2 for a mixed second
   derivative. A cascade of two steps (ranges 1/2 and 1) should make the
   Hessian's variance converge.
2. The indicator of the square [-1, 1]^2. The mixed derivative d1 d2 u,
   u = G_t * f, sampled one grid step diagonally inside the corner (1, 1),
   should grow like log N with slope (2 pi t^2)^-1, checked at t = 1 and t = 2;
   the Laplacian there stays bounded.

Run: uv run --with numpy python records/pyramids/check-hessian-roughness.py
"""

import numpy as np

L = 8.0


def freqs(n):
    w = 2 * np.pi * np.fft.fftfreq(n, d=L / n)
    return np.meshgrid(w, w, indexing="ij")


def noise_variances(n):
    w1, w2 = freqs(n)
    r2 = w1**2 + w2**2
    one = 1.0 / (1 + r2) ** 2
    two = one * (1 + r2) ** 2 / ((1 + 0.25 * r2) * (1 + r2)) ** 2  # cascade, ranges 1/2 then 1
    return {
        "value": one.sum() / L**2,
        "d1": (w1**2 * one).sum() / L**2,
        "d1d2": (w1**2 * w2**2 * one).sum() / L**2,
        "d1d2 cascade": (w1**2 * w2**2 * two).sum() / L**2,
    }


def corner(n, t=1.0):
    h = L / n
    x = (np.arange(n) - n // 2) * h
    X1, X2 = np.meshgrid(x, x, indexing="ij")
    f = ((np.abs(X1) <= 1) & (np.abs(X2) <= 1)).astype(float)
    w1, w2 = freqs(n)
    g = 1.0 / (1 + t**2 * (w1**2 + w2**2))
    F = np.fft.fft2(f)
    mixed = np.real(np.fft.ifft2(-w1 * w2 * g * F))
    lap = np.real(np.fft.ifft2(-(w1**2 + w2**2) * g * F))
    i = n // 2 + int(round(1 / h)) - 1  # one step inside the corner (1, 1)
    return mixed[i, i], lap[i, i]


print("white noise, t = 1, side", L)
for n in (128, 256, 512, 1024, 2048):
    v = noise_variances(n)
    print(f"  N={n:5d}  " + "  ".join(f"{k}={val:12.5g}" for k, val in v.items()))

for t in (1.0, 2.0):
    print(f"indicator of [-1,1]^2 at t = {t}, one step inside the corner (1,1)")
    prev = None
    for n in (256, 512, 1024, 2048, 4096):
        m, lap = corner(n, t)
        step = "" if prev is None else f"  increment per doubling {m - prev:+.4f}"
        print(f"  N={n:5d}  d1d2 u = {m:+.4f}  Laplacian u = {lap:+.4f}{step}")
        prev = m
    print(f"  (log growth: the increment per doubling tends to (log 2)/(2 pi t^2) = {np.log(2) / (2 * np.pi * t**2):.4f})")
