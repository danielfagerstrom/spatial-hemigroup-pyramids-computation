"""The share of the half-sample mixed entry that the Nyquist convention sets to zero (review round 2
of the computation paper, J7).

On an even grid the half-sample mixed multiplier -4 sin(theta1/2) sin(theta2/2) has opposite
one-sided values on the Nyquist lines |theta_i| = pi, and `scripts/image_experiments.py` (`jet`)
sets it to zero there, the mean of the two and the real projection of the product. This script
measures, for the levels of Figure 10 (the facade, five-point pyramid, rho = 0.5), the fraction of
the L^2 energy of that mixed entry which lies on the Nyquist lines, before it is zeroed.

    uv run --with numpy --with scipy --with pillow python records/pyramids/check-nyquist-mixed.py
"""
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "scripts"))
import image_experiments as ie  # noqa: E402


def main(rho=0.5):
    x = ie.facade()
    s = 1.0 / rho
    for n, (f, _) in enumerate(ie.jet_levels(x, s)):
        u = ie.smooth(f, "five", s)
        t1, t2 = ie.phases(f.shape[0])
        nyq = (np.abs(t1) == np.pi) | (np.abs(t2) == np.pi)
        spec = -4 * np.sin(t1 / 2) * np.sin(t2 / 2) * np.fft.fft2(u)
        e = np.abs(spec) ** 2
        print(f"level {n}: grid {f.shape[0]}, Nyquist-line share of the mixed entry's energy "
              f"{e[nyq].sum() / e.sum():.2e}")


if __name__ == "__main__":
    main()
