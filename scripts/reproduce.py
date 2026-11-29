# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "matplotlib", "pillow"]
# ///
"""One command: the figure and every table of records/pyramids/MEASURED.md.

    uv run scripts/reproduce.py

writes figures/price-of-the-plane.png and replaces what lies between the
``<!-- table:NAME -->`` and ``<!-- /table:NAME -->`` markers of MEASURED.md. The prose around the
tables is the author's and is left alone. ``--only a,b`` rewrites just the tables named (by marker),
for a rerun that must not move the timing cells of the others. The counts and the measures are deterministic;
the timings are of the machine that runs this, which the record names. The four ``images-*`` tables
of Section 5 are image_experiments.py's, rebuilt here too; that script also draws their figures.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import image_experiments  # noqa: E402
import image_run  # noqa: E402
import make_figure  # noqa: E402
import measure_costs  # noqa: E402
from planepyr.measures import aliasing, anisotropy, circle_spread  # noqa: E402

RECORD = HERE.parent / "records" / "pyramids" / "MEASURED.md"
EPS_TABLE = (0.1, 0.25, 0.5, 1.0, 2.0)


def fraction(v):
    """Four decimals, or two significant digits when four decimals would print 0.0000 (review
    round 2 of the computation paper, N1)."""
    return f"{v:.4f}" if v >= 5e-5 else f"{v:.2e}"


def measures_tables():
    rows = ["| ε = h/(ct) | γ | anisotropy, frame | anisotropy, Helmholtz | "
            "aliasing α₁, frame | α₁, Helmholtz |", "|---|---|---|---|---|---|"]
    for g in (1, 2):
        for e in EPS_TABLE:
            rows.append(f"| {e} | {g} | {anisotropy('frame', e, g):.2e} | {anisotropy('helmholtz', e, g):.2e} | "
                        f"{fraction(aliasing('frame', e, g))} | {fraction(aliasing('helmholtz', e, g))} |")
    aniso = "\n".join(rows)
    rows = ["| ε = h/(ct) | family | α₁ | α₂ | α₃ | α₄ | α₅ |", "|---|---|---|---|---|---|---|"]
    for e in EPS_TABLE:
        for fam in ("frame", "helmholtz"):
            rows.append(f"| {e} | {fam} | " + " | ".join(fraction(aliasing(fam, e, 1, level=n)) for n in range(1, 6)) + " |")
    return aniso, "\n".join(rows)


def stencil_measures_table():
    """Anisotropy and aliasing α₁ of the three stencils' resolvent masks (the five-point is ``helmholtz``)."""
    fams = ("helmholtz", "nine", "star")
    rows = ["| ε = h/(ct) | γ | anisotropy, five-point | nine-point | full Mehrstellen | "
            "α₁, five-point | nine-point | full Mehrstellen |", "|---|---|---|---|---|---|---|---|"]
    for g in (1, 2):
        for e in EPS_TABLE:
            rows.append(f"| {e} | {g} | " + " | ".join(f"{anisotropy(f, e, g):.2e}" for f in fams) + " | "
                        + " | ".join(f"{aliasing(f, e, g):.4f}" for f in fams) + " |")
    return "\n".join(rows)


CUTS = (1.0, 1.5, 2.0, 3.0, 5.0)
EPS_CUT = (0.05, 0.25, 0.5, 1.0)


def spread_table(gamma=1):
    """Spread on the circle |omega|ct = b: relative / absolute / largest F, both families."""
    rows = ["| \\|ω\\|ct | ε = h/(ct) | frame: relative | absolute | max F | "
            "Helmholtz: relative | absolute | max F |", "|---|---|---|---|---|---|---|---|"]
    for b in CUTS:
        for e in EPS_CUT:
            cells = []
            for fam in ("frame", "helmholtz"):
                v = circle_spread(fam, e, gamma, b)
                cells += ["–"] * 3 if v is None else [f"{v[0]:.4f}", f"{v[1]:.4f}", f"{v[2]:.3f}"]
            rows.append(f"| {b:g} | {e} | " + " | ".join(cells) + " |")
    return "\n".join(rows)


def fill(text, name, body):
    pat = re.compile(rf"(<!-- table:{name} -->\n).*?(\n<!-- /table:{name} -->)", re.S)
    if not pat.search(text):
        raise SystemExit(f"MEASURED.md has no markers for table {name!r}")
    return pat.sub(lambda m: m.group(1) + body + m.group(2), text)


def main(argv):
    only = None
    if "--only" in argv:
        i = argv.index("--only")
        if i + 1 >= len(argv):
            raise SystemExit("--only needs a comma-separated list of table names")
        only = argv[i + 1].split(",")
    aniso = alias = ms = ns = None
    builders = {
        "machine": measure_costs.machine,
        "measures": lambda: aniso,
        "spread-cut": lambda: spread_table(1),
        "spread-cut-2": lambda: spread_table(2),
        "aliasing-levels": lambda: alias,
        "counts": measure_costs.counts_table,
        "fill": measure_costs.fill_table,
        "timing-ms": lambda: ms,
        "timing-ns": lambda: ns,
        "sparse-split": measure_costs.sparse_split_table,
        "cascade-ms": measure_costs.cascade_table,
        "pyramid-ms": measure_costs.pyramid_table,
        "image-run": image_run.discrepancy_table,
        "gratings": image_run.grating_table,
        "stencil-measures": stencil_measures_table,
        "stencil-counts": measure_costs.stencil_cost_table,
        "stencil-timing": measure_costs.stencil_timing_table,
        "stencil-machine": measure_costs.machine,
        **image_experiments.TABLES,
    }
    unknown = [n for n in only or [] if n not in builders]
    if unknown:
        raise SystemExit(f"unknown table name(s) {', '.join(map(repr, unknown))}; known: {', '.join(builders)}")
    if only is None:
        make_figure.make()
    if only is None or {"measures", "aliasing-levels"} & set(only):
        aniso, alias = measures_tables()
    if only is None or {"timing-ms", "timing-ns"} & set(only):
        ms, ns = measure_costs.timing_table()
    names = only or list(builders)
    text = RECORD.read_text(encoding="utf-8")
    for name in names:
        text = fill(text, name, builders[name]())
    RECORD.write_text(text, encoding="utf-8", newline="\n")
    print("wrote", RECORD, "" if only else "and " + str(make_figure.ROOT / "figures" / "price-of-the-plane.png"))


if __name__ == "__main__":
    main(sys.argv[1:])
