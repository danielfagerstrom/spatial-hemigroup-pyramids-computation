"""Operation counts and timings of one pyramid level, as markdown tables.

Counts come from the ``Ops`` counters of planepyr.families (multiply-adds the passes perform,
FFT by the model 5/2 n log2 n per real transform) and do not depend on the machine. Timings
are the best of several runs of one level on an N x N array, one thread, on the machine named
by ``machine()``. The range is s = 2 (eps = h/(ct) = 1/2); only the Gaussian's tap count and
the sparse factorization's fill depend on it.
"""

import os
import platform
import time

import numpy as np
import scipy
import scipy.sparse.linalg as sla

from planepyr import families as fam
from stencil_lib import STENCILS

S = 2.0
GAMMAS = (1, 2, 3)
SIZES = (128, 256, 512, 1024)
SPARSE_MAX = 512


def machine():
    name = platform.processor() or platform.machine()
    try:
        import winreg

        key = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DESCRIPTION\System\CentralProcessor\0")
        name = winreg.QueryValueEx(key, "ProcessorNameString")[0].strip()
    except (ImportError, OSError):
        pass
    return (f"{name}, {os.cpu_count()} logical cores, {platform.system()} {platform.release()}, "
            f"Python {platform.python_version()}, NumPy {np.__version__}, SciPy {scipy.__version__}")


def level_steps(gamma):
    """{name: step(x, ops=None)} for one level at range S and index gamma."""
    sigma = np.sqrt(2 * gamma) * S  # the Gaussian whose transfer matches the Matérn step at low frequency
    steps = {
        "Gaussian pyramid (4σ taps)": lambda x, ops=None: fam.gaussian_step(x, sigma, ops=ops),
        "binomial [1,4,6,4,1]": lambda x, ops=None: fam.binomial_step(x, ops=ops),
        "frame Matérn, recursive": lambda x, ops=None: fam.frame_step(x, S, gamma, ops=ops),
        "Helmholtz, FFT": lambda x, ops=None: fam.helmholtz_step(x, S, gamma, solver="fft", ops=ops),
        "Helmholtz, sparse LU": lambda x, ops=None: fam.helmholtz_step(x, S, gamma, solver="sparse", ops=ops),
    }
    return steps, 2 * int(np.ceil(4 * sigma)) + 1


def best_time(fn, repeats):
    best = np.inf
    for _ in range(repeats):
        t = time.perf_counter()
        fn()
        best = min(best, time.perf_counter() - t)
    return best


def counts_table(n=256):
    """Multiply-adds per input sample of one level, counted on an n x n array."""
    x = np.random.default_rng(0).standard_normal((n, n))
    rows = ["| Family | γ | taps L | counted per input sample | formula | per output sample (q = 2) |",
            "|---|---|---|---|---|---|"]
    formulas = {
        "Gaussian pyramid (4σ taps)": "0.75 L",
        "binomial [1,4,6,4,1]": "3.75",
        "frame Matérn, recursive": "9γ (6γ without the wrap-around)",
        "Helmholtz, FFT": "5 log₂ N² (γ enters the symbol only)",
        "Helmholtz, sparse LU": "γ · nnz(L+U)/N²",
    }
    for g in GAMMAS:
        steps, taps = level_steps(g)
        for name, step in steps.items():
            if g > 1 and name in ("binomial [1,4,6,4,1]",):
                continue
            ops = fam.Ops()
            step(x, ops)
            per = ops.total() / x.size
            L = taps if name.startswith("Gaussian") else (5 if name.startswith("binomial") else "")
            rows.append(f"| {name} | {g if 'binomial' not in name else '–'} | {L} | {per:.1f} | "
                        f"{formulas[name]} | {4 * per:.1f} |")
    return "\n".join(rows)


def fill_table(sizes=(64, 128, 256)):
    """Fill of the sparse LU of I + s² (−Δ_h) on the periodic grid: nnz(L+U) per unknown."""
    rows = ["| N | unknowns | nnz(L+U) per unknown |", "|---|---|---|"]
    for n in sizes:
        import scipy.sparse as sp
        import scipy.sparse.linalg as sla

        a = (sp.identity(n * n, format="csc") + S * S * fam.periodic_laplacian(n)).tocsc()
        lu = sla.splu(a)
        rows.append(f"| {n} | {n * n} | {(lu.L.nnz + lu.U.nnz) / (n * n):.0f} |")
    return "\n".join(rows)


def timing_table():
    """Milliseconds for one level, then nanoseconds per input sample, by family, γ and N."""
    head = "| Family | γ | " + " | ".join(f"N={n}" for n in SIZES) + " |"
    sep = "|---|---|" + "---|" * len(SIZES)
    ms, ns = [head, sep], [head, sep]
    rng = np.random.default_rng(0)
    xs = {n: rng.standard_normal((n, n)) for n in SIZES}
    for g in GAMMAS:
        steps, _ = level_steps(g)
        for name, step in steps.items():
            if g > 1 and name == "binomial [1,4,6,4,1]":
                continue
            cells_ms, cells_ns = [], []
            for n in SIZES:
                if "sparse" in name and n > SPARSE_MAX:
                    cells_ms.append("–")
                    cells_ns.append("–")
                    continue
                t = best_time(lambda: step(xs[n]), 5 if n <= 256 else 3)
                cells_ms.append(f"{1e3 * t:.1f}")
                cells_ns.append(f"{1e9 * t / n ** 2:.0f}")
            label = "–" if "binomial" in name else g
            ms.append(f"| {name} | {label} | " + " | ".join(cells_ms) + " |")
            ns.append(f"| {name} | {label} | " + " | ".join(cells_ns) + " |")
    return "\n".join(ms), "\n".join(ns)


def sparse_split_table(sizes=(128, 256, 512)):
    """The sparse LU row of the timing table split: assembly with factorization, and one solve,
    in nanoseconds per input sample, five-point stencil, s = 2. A level of index γ costs one
    factorization and γ solves."""
    rows = ["| part | " + " | ".join(f"N={n}" for n in sizes) + " |", "|---|" + "---|" * len(sizes)]
    rng = np.random.default_rng(0)
    level1, level2, fact, solve = [], [], [], []
    for n in sizes:
        x = rng.standard_normal((n, n))
        m0, m1, _ = fam.periodic_operators(n, "five")
        repeats = 5 if n <= 256 else 3
        level1.append(best_time(lambda: fam.helmholtz_step(x, S, 1, solver="sparse"), repeats))
        level2.append(best_time(lambda: fam.helmholtz_step(x, S, 2, solver="sparse"), repeats))
        fact.append(best_time(lambda: sla.splu((m0 + S * S * m1).tocsc()), repeats))
        lu = sla.splu((m0 + S * S * m1).tocsc())
        solve.append(best_time(lambda: lu.solve(x.ravel()), repeats))
    for label, ts in (("one level, γ = 1", level1), ("one level, γ = 2", level2),
                      ("assembly and factorization", fact), ("one solve", solve)):
        rows.append(f"| {label} | " + " | ".join(f"{1e9 * t / n ** 2:.0f}" for t, n in zip(ts, sizes)) + " |")
    return "\n".join(rows)


def cascade_table(levels=4):
    """Four levels of the cascade on one grid: FFT against level-by-level sparse solves, γ = 1."""
    head = "| Method | " + " | ".join(f"N={n}" for n in SIZES) + " |"
    rows = [head, "|---|" + "---|" * len(SIZES)]
    rng = np.random.default_rng(0)
    for name, run in (("Helmholtz cascade, FFT", lambda x: fam.helmholtz_cascade_fft(x, S, 2, levels)),
                      ("Helmholtz cascade, sparse LU", lambda x: fam.helmholtz_cascade_sparse(x, S, 2, levels)),
                      ("frame cascade, recursive", lambda x: fam.frame_cascade(x, S, 2, levels))):
        cells = []
        for n in SIZES:
            if "sparse" in name and n > SPARSE_MAX:
                cells.append("–")
                continue
            x = rng.standard_normal((n, n))
            cells.append(f"{1e3 * best_time(lambda: run(x), 3):.0f}")
        rows.append(f"| {name} | " + " | ".join(cells) + " |")
    return "\n".join(rows)


def pyramid_table(levels=4):
    """Four levels of the decimated pyramid, q = 2, γ = 1: the same step of range S on each level's
    own grid, every second sample kept along each axis. The counterpart of ``cascade_table``."""
    head = "| Method | " + " | ".join(f"N={n}" for n in SIZES) + " |"
    rows = [head, "|---|" + "---|" * len(SIZES)]
    rng = np.random.default_rng(0)
    steps = (("Helmholtz pyramid, FFT", lambda x: fam.helmholtz_step(x, S, 1, solver="fft")),
             ("Helmholtz pyramid, sparse LU", lambda x: fam.helmholtz_step(x, S, 1, solver="sparse")),
             ("frame pyramid, recursive", lambda x: fam.frame_step(x, S, 1)))
    for name, step in steps:
        cells = []
        for n in SIZES:
            if "sparse" in name and n > SPARSE_MAX:
                cells.append("–")
                continue
            x = rng.standard_normal((n, n))
            cells.append(f"{1e3 * best_time(lambda: fam.pyramid(x, step, levels), 3):.1f}")
        rows.append(f"| {name} | " + " | ".join(cells) + " |")
    return "\n".join(rows)


STENCIL_NAMES = {"five": "five-point", "nine": "nine-point", "star": "full Mehrstellen"}
STENCIL_POINTS = {"five": "5", "nine": "9", "star": "9, and 5 on the right side"}
STENCIL_SPARSE_MAX = 256


def stencil_cost_table(n=256, sizes=(64, 128, 256)):
    """Counted cost of one level at s = 2, γ = 1 for the three stencils, and the fill of the sparse LU."""
    x = np.random.default_rng(0).standard_normal((n, n))
    rows = ["| Stencil | points per solve | FFT, counted per input sample | sparse LU, counted per input sample | "
            "right side, counted | " + " | ".join(f"fill, N={m}" for m in sizes) + " |",
            "|---|---|---|---|---|" + "---|" * len(sizes)]
    for st in STENCILS:
        f_ops, s_ops = fam.Ops(), fam.Ops()
        fam.helmholtz_step(x, S, 1, solver="fft", ops=f_ops, stencil=st)
        fam.helmholtz_step(x, S, 1, solver="sparse", ops=s_ops, stencil=st)
        fills = []
        for m in sizes:
            m0, m1, _ = fam.periodic_operators(m, st)
            lu = sla.splu((m0 + S * S * m1).tocsc())
            fills.append(f"{(lu.L.nnz + lu.U.nnz) / (m * m):.0f}")
        rows.append(f"| {STENCIL_NAMES[st]} | {STENCIL_POINTS[st]} | {f_ops.total() / x.size:.1f} | "
                    f"{s_ops.counts['sparse solve'] / x.size:.1f} | "
                    f"{s_ops.counts.get('right side', 0) / x.size:.1f} | " + " | ".join(fills) + " |")
    return "\n".join(rows)


def stencil_timing_table(sizes=(64, 128, 256)):
    """Milliseconds for one level at s = 2, γ = 1 by stencil and solver; the sparse time includes the factorization."""
    rows = ["| Stencil | solver | " + " | ".join(f"N={n}" for n in sizes) + " |", "|---|---|" + "---|" * len(sizes)]
    rng = np.random.default_rng(0)
    xs = {n: rng.standard_normal((n, n)) for n in sizes}
    for st in STENCILS:
        for solver, label in (("fft", "FFT"), ("sparse", "sparse LU")):
            cells = []
            for n in sizes:
                if solver == "sparse" and n > STENCIL_SPARSE_MAX:
                    cells.append("–")
                    continue
                t = best_time(lambda: fam.helmholtz_step(xs[n], S, 1, solver=solver, stencil=st), 5)
                cells.append(f"{1e3 * t:.1f}")
            rows.append(f"| {STENCIL_NAMES[st]} | {label} | " + " | ".join(cells) + " |")
    return "\n".join(rows)
