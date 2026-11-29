# Measured: the price of the plane and the cost of the families

The numbers of Paper VI's computation section and its figure (plan item D, `adr/0002`). Everything
between the `<!-- table:… -->` markers is written by one command and nothing in it is typed by hand
(the prose around the tables quotes no timing; where it quotes a count or a measure, that is
deterministic and is reread against the tables on a rerun):

    uv run scripts/reproduce.py

(about seven minutes, of which the sparse direct solver takes most), which also writes
`figures/price-of-the-plane.png`. The code is `scripts/planepyr/`, its tests are
`uv run --with pytest --with numpy --with scipy --with pillow pytest scripts/tests`, and the images
are recorded in `scripts/data/README.md`. The counts and the measures are deterministic. The timings
are those of the machine below, on one run each of best-of-three or best-of-five, on a laptop that was
not otherwise idle: read them to a factor of about two, and the orders of magnitude and the
dependence on N and γ, not the third digit. The paper makes no claim about recognition or the
statistics of natural images. A rerun rewrites the tables and moves only the timing cells.

**Machine.**

<!-- table:machine -->
Intel(R) Core(TM) i7-10510U CPU @ 1.80GHz, 8 logical cores, Windows 11, Python 3.13.14, NumPy 2.5.4, SciPy 1.18.1
<!-- /table:machine -->

## 1. What is computed

All arrays are periodic, N × N, spacing h = 1, decimation q = 2, so every statement below is for the
torus and the boundary does not enter. The range of a step is s = ct in grid units, and
**ε = h/(ct) = 1/s** is the one parameter the axioms leave free. The two families that serve a plane
pyramid, each with the mask transfer that matches the continuum Matérn octave step
(1 + c²t²|ω|²)^(−γ) at low frequency:

| Family | Mask transfer, θ = hω | Computed by | In the draft |
|---|---|---|---|
| discrete Helmholtz | (1 + s²D(θ))^(−γ), D = 4 − 2cos θ₁ − 2cos θ₂ | transform division, or sparse LU | Remark 3.4; exact as a cascade on one grid, not under subsampling |
| frame Matérn | λₐ(θ₁)^γ λₐ(θ₂)^γ, a = e^(−1/s), λₐ = (1−a)²/(1 − 2a cos θ + a²) | γ forward and γ backward first-order sections per axis | Proposition 4.3(3); exact under subsampling |

with the Gaussian pyramid (taps truncated at 4σ, σ² = 2γs², which matches the Matérn step at low
frequency) and the binomial [1,4,6,4,1]/16 pyramid as the classical comparison. The tests check, to
rounding (≤ 1e-9 for the sparse solver, ≤ 1e-12 otherwise): each transfer against its formula;
the Lévy atoms aⁿ/n of the frame mask (eq. 4.2); the cascade on one grid by transform division,
by level-by-level sparse solves and as one product symbol; the decimated frame pipeline against the
sample of the undecimated kernel ∏ₖ m(qᵏθ) at levels 1 to 3, for γ = 1, 2 (the same holds for the
Gaussian and binomial pyramids); and the level difference as a Laplacian, uₖ − uₖ₊₁ = sₖ²(−Δ_h)uₖ₊₁
(Remark 3.3, index 1). The frame pass is the periodic first-order recursion of the line paper; its
state at the wrap-around is corrected after a pass started at rest, which costs one multiply-add per
sample and section, counted below, and which a non-periodic boundary replaces by one initial state
per row.

## 2. The price of the plane: the figure

**Definitions.** Let m(θ) be a mask transfer and q = 2.

*Anisotropy.* The covariant knot kernel is F(θ) = ∏_{m ≥ 1} m(q^(−m)θ), eq. (4.1) read for the
family: the kernel the pyramid applies from the finest scale up to the knot. Its passband is
|ω|ct ≤ 1, that is |θ| ≤ ε, cut at the Brillouin zone |θ| ≤ π. On a circle |θ| = r of the passband
the spread is (max F − min F)/max F; the **anisotropy** is its maximum over r. Both families have the
symmetries of the square, so angles 0 to π/4 are enough. Zero means isotropic in the passband.

*Aliasing.* The pyramid applies Kₙ(θ) = ∏_{k<n} m(qᵏθ) from the original grid to level n and keeps one
sample in qⁿ along each axis. White noise through Kₙ has power |Kₙ|²; the part outside the coarse
Nyquist cell |θᵢ| ≤ π/qⁿ folds onto it. The **aliasing** αₙ is that part's share of the total power,
αₙ = 1 − ∫_cell|Kₙ|² / ∫_zone|Kₙ|², by midpoint quadrature on 1024² points. α₁ is the share of one
step.

**Result** (figure `figures/price-of-the-plane.png`, panels from `scripts/make_figure.py`; the
table is the same functions at five values of ε).

<!-- table:measures -->
| ε = h/(ct) | γ | anisotropy, frame | anisotropy, Helmholtz | aliasing α₁, frame | α₁, Helmholtz |
|---|---|---|---|---|---|
| 0.1 | 1 | 1.33e-02 | 2.25e-05 | 0.0004 | 0.0053 |
| 0.25 | 1 | 1.33e-02 | 1.40e-04 | 0.0063 | 0.0316 |
| 0.5 | 1 | 1.33e-02 | 5.60e-04 | 0.0444 | 0.1092 |
| 1.0 | 1 | 1.33e-02 | 2.22e-03 | 0.2229 | 0.2954 |
| 2.0 | 1 | 1.34e-02 | 8.63e-03 | 0.5548 | 0.5344 |
| 0.1 | 2 | 2.65e-02 | 4.49e-05 | 8.62e-09 | 1.35e-07 |
| 0.25 | 2 | 2.65e-02 | 2.81e-04 | 4.93e-06 | 3.07e-05 |
| 0.5 | 2 | 2.65e-02 | 1.12e-03 | 0.0005 | 0.0015 |
| 1.0 | 2 | 2.65e-02 | 4.44e-03 | 0.0288 | 0.0424 |
| 2.0 | 2 | 2.67e-02 | 1.72e-02 | 0.3557 | 0.3069 |
<!-- /table:measures -->

- **The exact family's anisotropy is a constant in ε, the isotropic family's is O(ε²); both
  statements are at the cut |ω|ct = 1.** The frame pyramid's anisotropy does not move with ε
  (1.33 % at γ = 1, 2.65 % at γ = 2, to three digits for ε ≤ 1): it is the anisotropy of the
  continuum limit, the product of two one-dimensional Laplace families, which Proposition 4.3(3) puts
  on the axes. The Helmholtz anisotropy at that cut is 2.2·10⁻³ε² at γ = 1 and 4.4·10⁻³ε² at γ = 2,
  and equals the frame's near ε = 2.5 (γ = 1). So at the cut |ω|ct = 1 the price of exactness is
  fixed in size, about 1 % per unit of γ, and cannot be bought down by refining the grid; the price
  of isotropy falls with ε². "About 1 % per unit of γ" is a statement about this cut only: the next
  table moves the cut.
- **The aliasing is the other way round at fine ε.** For ε ≤ 1 the frame pyramid aliases less than
  the Helmholtz one, by a factor of 13 at ε = 0.1 and 5 at ε = 0.25 (γ = 1); why was not
  investigated. The two cross near ε ≈ 1.7 (level 1). Past ε ≈ 1 both alias most of what they pass and a pyramid at that ε is not a
  usable low-pass; the figure is drawn to ε = 3 and the passband is cut at the zone edge beyond ε = π.
- **So at the grid's own resolution the plane's trade is one-sided in the measures.** The frame
  pyramid is exact and aliases less than the isotropic one at ε ≲ 1.7, and pays 1–3 % of
  anisotropy on the circle |ω|ct = 1, rising to 12–23 % at |ω|ct = 2 and more beyond (the table
  above); the Helmholtz pyramid is isotropic to 2·10⁻³ or better at ε ≲ 1 and pays
  in aliasing and in exactness (Remark 3.4). This is a statement about these two measures, which
  were chosen here and are defined above, not about any task.

**Anisotropy past the passband.** The same kernel F on the one circle |ω|ct = b, for cuts b beyond
the passband, in the relative form (max F − min F)/max F of the definition and the absolute form
max F − min F, with the largest F on the circle; "–" where bε > π, outside the zone. γ = 1:

<!-- table:spread-cut -->
| \|ω\|ct | ε = h/(ct) | frame: relative | absolute | max F | Helmholtz: relative | absolute | max F |
|---|---|---|---|---|---|---|---|
| 1 | 0.05 | 0.0133 | 0.0098 | 0.738 | 0.0000 | 0.0000 | 0.738 |
| 1 | 0.25 | 0.0133 | 0.0098 | 0.739 | 0.0001 | 0.0001 | 0.738 |
| 1 | 0.5 | 0.0133 | 0.0099 | 0.743 | 0.0006 | 0.0004 | 0.738 |
| 1 | 1.0 | 0.0133 | 0.0101 | 0.757 | 0.0022 | 0.0016 | 0.741 |
| 1.5 | 0.05 | 0.0526 | 0.0282 | 0.536 | 0.0000 | 0.0000 | 0.536 |
| 1.5 | 0.25 | 0.0526 | 0.0283 | 0.538 | 0.0006 | 0.0003 | 0.536 |
| 1.5 | 0.5 | 0.0526 | 0.0286 | 0.544 | 0.0023 | 0.0012 | 0.538 |
| 1.5 | 1.0 | 0.0527 | 0.0300 | 0.569 | 0.0090 | 0.0049 | 0.546 |
| 2 | 0.05 | 0.1229 | 0.0454 | 0.369 | 0.0001 | 0.0000 | 0.369 |
| 2 | 0.25 | 0.1229 | 0.0457 | 0.371 | 0.0014 | 0.0005 | 0.370 |
| 2 | 0.5 | 0.1230 | 0.0466 | 0.379 | 0.0057 | 0.0021 | 0.373 |
| 2 | 1.0 | 0.1232 | 0.0505 | 0.410 | 0.0224 | 0.0086 | 0.386 |
| 3 | 0.05 | 0.3181 | 0.0525 | 0.165 | 0.0002 | 0.0000 | 0.165 |
| 3 | 0.25 | 0.3181 | 0.0533 | 0.167 | 0.0046 | 0.0008 | 0.166 |
| 3 | 0.5 | 0.3182 | 0.0558 | 0.175 | 0.0183 | 0.0031 | 0.171 |
| 3 | 1.0 | 0.3192 | 0.0669 | 0.210 | 0.0703 | 0.0134 | 0.191 |
| 5 | 0.05 | 0.6658 | 0.0228 | 0.034 | 0.0007 | 0.0000 | 0.034 |
| 5 | 0.25 | 0.6659 | 0.0237 | 0.036 | 0.0167 | 0.0006 | 0.035 |
| 5 | 0.5 | 0.6661 | 0.0270 | 0.041 | 0.0653 | 0.0026 | 0.039 |
| 5 | 1.0 | – | – | – | – | – | – |
<!-- /table:spread-cut -->

and γ = 2:

<!-- table:spread-cut-2 -->
| \|ω\|ct | ε = h/(ct) | frame: relative | absolute | max F | Helmholtz: relative | absolute | max F |
|---|---|---|---|---|---|---|---|
| 1 | 0.05 | 0.0265 | 0.0144 | 0.544 | 0.0000 | 0.0000 | 0.544 |
| 1 | 0.25 | 0.0265 | 0.0144 | 0.546 | 0.0003 | 0.0002 | 0.544 |
| 1 | 0.5 | 0.0265 | 0.0146 | 0.551 | 0.0011 | 0.0006 | 0.545 |
| 1 | 1.0 | 0.0265 | 0.0152 | 0.574 | 0.0044 | 0.0024 | 0.549 |
| 1.5 | 0.05 | 0.1024 | 0.0294 | 0.287 | 0.0000 | 0.0000 | 0.287 |
| 1.5 | 0.25 | 0.1024 | 0.0296 | 0.289 | 0.0011 | 0.0003 | 0.288 |
| 1.5 | 0.5 | 0.1024 | 0.0303 | 0.296 | 0.0046 | 0.0013 | 0.290 |
| 1.5 | 1.0 | 0.1026 | 0.0332 | 0.323 | 0.0180 | 0.0054 | 0.298 |
| 2 | 0.05 | 0.2308 | 0.0314 | 0.136 | 0.0001 | 0.0000 | 0.136 |
| 2 | 0.25 | 0.2308 | 0.0318 | 0.138 | 0.0029 | 0.0004 | 0.137 |
| 2 | 0.5 | 0.2308 | 0.0332 | 0.144 | 0.0114 | 0.0016 | 0.139 |
| 2 | 1.0 | 0.2312 | 0.0389 | 0.168 | 0.0443 | 0.0066 | 0.149 |
| 3 | 0.05 | 0.5351 | 0.0146 | 0.027 | 0.0004 | 0.0000 | 0.027 |
| 3 | 0.25 | 0.5351 | 0.0150 | 0.028 | 0.0092 | 0.0003 | 0.028 |
| 3 | 0.5 | 0.5352 | 0.0165 | 0.031 | 0.0362 | 0.0011 | 0.029 |
| 3 | 1.0 | 0.5365 | 0.0236 | 0.044 | 0.1356 | 0.0049 | 0.036 |
| 5 | 0.05 | 0.8883 | 0.0010 | 0.001 | 0.0013 | 0.0000 | 0.001 |
| 5 | 0.25 | 0.8884 | 0.0011 | 0.001 | 0.0331 | 0.0000 | 0.001 |
| 5 | 0.5 | 0.8885 | 0.0015 | 0.002 | 0.1264 | 0.0002 | 0.002 |
| 5 | 1.0 | – | – | – | – | – | – |
<!-- /table:spread-cut-2 -->

- **The frame pyramid's spread is still independent of ε, and grows with the cut.** At γ = 1 the
  relative spread is 1.3 % at b = 1, 5.3 % at 1.5, 12 % at 2, 32 % at 3 and 67 % at 5 (the ε = 0.05
  rows, the continuum limit); at γ = 2 it is 2.7, 10, 23, 54 and 89 %. So "constant in ε" holds at
  every cut, and "about 1 % per unit of γ" at b = 1 alone. The price of exactness is a function of
  how far past the passband the kernel is read.
- **The relative form overstates it beyond the passband, because F is small there.** The absolute
  spread peaks and falls: at γ = 1, 0.0098, 0.028, 0.045, 0.052 and 0.023 at b = 1 to 5, while the
  largest F falls from 0.74 to 0.034. At b = 5 the 67 % is 0.023 in absolute terms, of a kernel whose
  peak is 0.034 on that circle. Which form measures the price depends on what is done with the
  frequencies past the cut; no choice between them follows from the measures.
- **The Helmholtz pyramid's spread also grows with the cut, and with ε.** At ε = 0.25 it is
  0.01 % at b = 1 and 1.7 % at b = 5 (γ = 1); at ε = 0.5, 0.06 % and 6.5 %. At every ε and cut
  tabulated (ε ≤ 1) it stays below the frame's (at ε = 1, b = 3: 7.0 % against 32 %), so the
  ordering there is the one at b = 1 and only the sizes move. The crossing near ε = 2.5 at b = 1
  is not tabulated at the other cuts.

**Per-level aliasing.** By covariance each step is the same filter at the same ε on a coarser grid,
so the step does not change from level to level. The accumulated αₙ, which is a property of the
equivalent kernel from the original grid, is not a constant from level 1 on, and the numbers confirm
a constant only in part:

<!-- table:aliasing-levels -->
| ε = h/(ct) | family | α₁ | α₂ | α₃ | α₄ | α₅ |
|---|---|---|---|---|---|---|
| 0.1 | frame | 0.0004 | 1.54e-05 | 1.30e-05 | 1.26e-05 | 1.25e-05 |
| 0.1 | helmholtz | 0.0053 | 2.51e-05 | 1.55e-05 | 1.43e-05 | 1.41e-05 |
| 0.25 | frame | 0.0063 | 0.0006 | 0.0005 | 0.0005 | 0.0005 |
| 0.25 | helmholtz | 0.0316 | 0.0011 | 0.0006 | 0.0005 | 0.0005 |
| 0.5 | frame | 0.0444 | 0.0118 | 0.0085 | 0.0080 | 0.0079 |
| 0.5 | helmholtz | 0.1092 | 0.0207 | 0.0107 | 0.0093 | 0.0090 |
| 1.0 | frame | 0.2229 | 0.1868 | 0.1693 | 0.1669 | 0.1700 |
| 1.0 | helmholtz | 0.2954 | 0.2351 | 0.1935 | 0.1807 | 0.1793 |
| 2.0 | frame | 0.5548 | 0.7409 | 0.8381 | 0.8971 | 0.9343 |
| 2.0 | helmholtz | 0.5344 | 0.6988 | 0.7874 | 0.8469 | 0.8892 |
<!-- /table:aliasing-levels -->

For ε ≤ 0.5 the αₙ are nearly constant from level 2 or 3 on (frame, ε = 0.5: 0.0118, 0.0085, 0.0080,
0.0079); for the frame, level 1 is 13 times above the level-5 value at ε = 0.25 and 5.6 times at ε = 0.5. At
ε = 1 they stay within 2 % of each other only from level 3 on in the frame row (0.1693, 0.1669,
0.1700) and in the Helmholtz row from level 3 on within 8 % (0.1935, 0.1807, 0.1793). At ε = 2 they do not settle by level 5 (frame
0.55 → 0.93). Whether the sequence has a limit, and what it is, was not computed; level 5 is the
last level tabulated. So "the per-level aliasing is a constant by covariance" is true of the step.
It holds for the accumulated αₙ approximately, only for ε ≲ 1 and from level 2 or 3, which is why the
levels are tabulated here, and the paper should state the constant with that restriction and give α₁
separately.

## 3. The cost of a level

**Counts**, multiply-adds per input sample of one level, counted by the passes of
`planepyr/families.py` on a 256 × 256 array at s = 2. An FFT is counted by the model (5/2)n log₂n
flops per real transform of n points, two transforms plus the symbol; the sparse solver is counted
as nnz(L+U) per back-substitution, so its factorization, the larger cost, is not in the count and is
in the timings.

<!-- table:counts -->
| Family | γ | taps L | counted per input sample | formula | per output sample (q = 2) |
|---|---|---|---|---|---|
| Gaussian pyramid (4σ taps) | 1 | 25 | 18.8 | 0.75 L | 75.0 |
| binomial [1,4,6,4,1] | – | 5 | 3.8 | 3.75 | 15.0 |
| frame Matérn, recursive | 1 |  | 9.0 | 9γ (6γ without the wrap-around) | 36.0 |
| Helmholtz, FFT | 1 |  | 81.5 | 5 log₂ N² (γ enters the symbol only) | 326.0 |
| Helmholtz, sparse LU | 1 |  | 175.3 | γ · nnz(L+U)/N² | 701.2 |
| Gaussian pyramid (4σ taps) | 2 | 33 | 24.8 | 0.75 L | 99.0 |
| frame Matérn, recursive | 2 |  | 18.0 | 9γ (6γ without the wrap-around) | 72.0 |
| Helmholtz, FFT | 2 |  | 81.5 | 5 log₂ N² (γ enters the symbol only) | 326.0 |
| Helmholtz, sparse LU | 2 |  | 350.6 | γ · nnz(L+U)/N² | 1402.5 |
| Gaussian pyramid (4σ taps) | 3 | 41 | 30.8 | 0.75 L | 123.0 |
| frame Matérn, recursive | 3 |  | 27.0 | 9γ (6γ without the wrap-around) | 108.0 |
| Helmholtz, FFT | 3 |  | 81.5 | 5 log₂ N² (γ enters the symbol only) | 326.0 |
| Helmholtz, sparse LU | 3 |  | 525.9 | γ · nnz(L+U)/N² | 2103.7 |
<!-- /table:counts -->

The counts match their formulas: 0.75 L for the Gaussian (L = 25, 33, 41 taps at γ = 1, 2, 3), 3.75 for
the binomial, 9γ for the frame pyramid (three multiply-adds per section: two for the recursion and one
for the periodic wrap-around correction; 2γ sections per axis, the second axis on half the samples).
Without the correction, which a non-periodic boundary replaces by one initial state per row, it is
6γ. The transform pays nothing for γ, which sits in the symbol.

**Fill of the sparse direct solver**, nnz(L+U) per unknown for I + s²(−Δ_h) on the periodic grid
(SuperLU with its default ordering, s = 2):

<!-- table:fill -->
| N | unknowns | nnz(L+U) per unknown |
|---|---|---|
| 64 | 4096 | 98 |
| 128 | 16384 | 149 |
| 256 | 65536 | 175 |
<!-- /table:fill -->

The fill per unknown grows with N, the logarithm that nested dissection predicts, and the
factorization is paid once per level whatever γ is.

**Timings of one level** in milliseconds, on an N × N array at s = 2, with the first level taking the
whole array (the later levels take a quarter, a sixteenth, … of it). The sparse column includes the
factorization and is left out above N = 512.

<!-- table:timing-ms -->
| Family | γ | N=128 | N=256 | N=512 | N=1024 |
|---|---|---|---|---|---|
| Gaussian pyramid (4σ taps) | 1 | 0.3 | 1.2 | 6.0 | 25.5 |
| binomial [1,4,6,4,1] | – | 0.1 | 0.5 | 2.8 | 13.7 |
| frame Matérn, recursive | 1 | 0.6 | 1.8 | 11.7 | 50.6 |
| Helmholtz, FFT | 1 | 0.3 | 1.0 | 8.2 | 37.0 |
| Helmholtz, sparse LU | 1 | 152.4 | 1039.5 | 11110.5 | – |
| Gaussian pyramid (4σ taps) | 2 | 0.4 | 1.5 | 7.0 | 30.3 |
| frame Matérn, recursive | 2 | 1.2 | 3.4 | 22.1 | 101.9 |
| Helmholtz, FFT | 2 | 0.7 | 2.4 | 13.6 | 58.7 |
| Helmholtz, sparse LU | 2 | 152.5 | 1015.6 | 12898.8 | – |
| Gaussian pyramid (4σ taps) | 3 | 1.1 | 4.2 | 17.5 | 67.7 |
| frame Matérn, recursive | 3 | 3.4 | 11.3 | 76.5 | 260.8 |
| Helmholtz, FFT | 3 | 1.2 | 4.6 | 27.0 | 90.9 |
| Helmholtz, sparse LU | 3 | 232.6 | 1682.8 | 15808.6 | – |
<!-- /table:timing-ms -->

The same in nanoseconds per input sample:

<!-- table:timing-ns -->
| Family | γ | N=128 | N=256 | N=512 | N=1024 |
|---|---|---|---|---|---|
| Gaussian pyramid (4σ taps) | 1 | 20 | 19 | 23 | 24 |
| binomial [1,4,6,4,1] | – | 8 | 7 | 11 | 13 |
| frame Matérn, recursive | 1 | 35 | 28 | 45 | 48 |
| Helmholtz, FFT | 1 | 21 | 15 | 31 | 35 |
| Helmholtz, sparse LU | 1 | 9302 | 15861 | 42383 | – |
| Gaussian pyramid (4σ taps) | 2 | 24 | 23 | 27 | 29 |
| frame Matérn, recursive | 2 | 71 | 53 | 84 | 97 |
| Helmholtz, FFT | 2 | 42 | 37 | 52 | 56 |
| Helmholtz, sparse LU | 2 | 9305 | 15497 | 49205 | – |
| Gaussian pyramid (4σ taps) | 3 | 67 | 64 | 67 | 65 |
| frame Matérn, recursive | 3 | 210 | 173 | 292 | 249 |
| Helmholtz, FFT | 3 | 71 | 71 | 103 | 87 |
| Helmholtz, sparse LU | 3 | 14199 | 25677 | 60305 | – |
<!-- /table:timing-ns -->

**The sparse LU row split** (review round 1 of the computation paper, A S3), five-point stencil,
s = 2, nanoseconds per input sample. The row above times assembly, factorization and γ solves
together; a level of index γ costs one factorization and γ solves. Measured by
`uv run scripts/reproduce.py --only sparse-split`, on the machine of the timing tables above, in a
later run than they were.

<!-- table:sparse-split -->
| part | N=128 | N=256 | N=512 |
|---|---|---|---|
| one level, γ = 1 | 10452 | 18052 | 65430 |
| one level, γ = 2 | 10550 | 26930 | 60756 |
| assembly and factorization | 9286 | 20820 | 61396 |
| one solve | 258 | 367 | 487 |
<!-- /table:sparse-split -->

**Four levels of the cascade on one grid**, no decimation, γ = 1, ranges s, 2s, 4s, 8s, in
milliseconds (the sparse row factors four matrices):

<!-- table:cascade-ms -->
| Method | N=128 | N=256 | N=512 | N=1024 |
|---|---|---|---|---|
| Helmholtz cascade, FFT | 1 | 6 | 28 | 109 |
| Helmholtz cascade, sparse LU | 630 | 4591 | 57367 | – |
| frame cascade, recursive | 3 | 14 | 78 | 423 |
<!-- /table:cascade-ms -->

**Four levels of the decimated pyramid**, q = 2, γ = 1, the step of range s on each level's own
grid and every second sample kept along each axis, in milliseconds (the sparse row factors one
matrix per level, each a quarter of the last):

<!-- table:pyramid-ms -->
| Method | N=128 | N=256 | N=512 | N=1024 |
|---|---|---|---|---|
| Helmholtz pyramid, FFT | 1.3 | 2.3 | 12.1 | 65.3 |
| Helmholtz pyramid, sparse LU | 288.8 | 1727.1 | 20048.5 | – |
| frame pyramid, recursive | 2.0 | 4.1 | 20.7 | 101.7 |
<!-- /table:pyramid-ms -->

### Against the old figures

The old draft's Remark 3.4 (`git show 399a991~1:draft/spatial-hemigroup-affine.md` in the affine
repository, "costs per sample and per knot, d = 2") and the cone paper's `rem:costs` (the line, per
axis), claim by claim:

| Old claim | Verdict | Measured |
|---|---|---|
| separable frame Matérn, 4γ multiply-adds per sample | **holds per axis** for the recursion; in the plane it is 8γ per full-size sample, and 6γ when the first axis is decimated before the second, as the pyramid does. 6γ is the non-periodic count; the periodic pass adds a wrap-around correction and is counted at 9γ | counted 9.0, 18.0, 27.0 at γ = 1, 2, 3 on the torus (the counts table); 6γ without the correction |
| discrete Helmholtz Matérn, γ sparse solves | **holds, and understates**: one factorization serves the γ solves, and the factorization dominates | 175 nonzeros of L+U per unknown at N = 256, against 5 for the stencil; the sparse rows of the timing table at N = 512, the same for every γ, against the transform rows |
| …O(γ) multigrid cycles | **not tested**: no multigrid solver is implemented here | |
| …or O(γ log N) by transform | **holds as an upper bound and γ is not a factor**: the power of the symbol is evaluated once, so the transforms are not repeated | 81.5 counted flops per sample at every γ; timing: see the Helmholtz FFT rows at N = 1024 across γ = 1, 2, 3 in the timing table, noise included |
| Gaussian by separable real-pole recursion, 4γ | **not tested**: the Gaussian here is a truncated sampled FIR kernel, which the cone paper's `rem:costs` also lists, at L taps | 0.75 L multiply-adds per sample, L = 8σ + 1 with σ = √(2γ)·s: 25, 33, 41 at s = 2 |
| isotropic orbits: one transform-domain division per shape | **holds** for a cascade on one grid: levels cost one inverse transform each after one forward | the "Helmholtz cascade, FFT" row of the cascade table |

Two observations the old figures could not make. The counts rank the families at 3.8 (binomial), 9γ
(frame), 0.75L (Gaussian), 81 (transform), 175γ plus the factorization (sparse), but the timings of
this Python implementation rank them differently: at N = 512 and γ = 1 the Gaussian, the transform and the
frame recursion are within a small factor of each other in the timing table, because the
recursion is a call to a first-order filter routine per section and the transform is a compiled
library. The counts say what a compiled implementation of each would be bound by; these timings say
what this code does. Second, the transform is the cheapest exact way to compute the discrete Helmholtz
cascade on one grid by two to three orders of magnitude over the sparse direct solver at these sizes,
and it is also what the experiments here use as the reference for the sparse solver's accuracy (the
tests).

### The three stencils

`adr/0003` has the computation section recommend the five-point stencil and state the cost of the other
two. `planepyr/families.py` computes all three by `stencil="five" | "nine" | "star"`, with the symbols
of `records/pyramids/STENCIL.md` taken from `stencil_lib.py`: the five-point (1 + s²D₅)⁻¹; the
nine-point (1 + s²D₉)⁻¹, D₉ = D₅ − g(θ₁)g(θ₂)/6 (STENCIL (1.1)); and the full Mehrstellen scheme
(B − s²Δ₉)u = Bf with B = 1 + Δ₅/12, the resolvent of D* = D₉/(1 − D₅/12) (STENCIL § 5). The sparse
solver builds the three matrices (and B on the right side of the third); the transform divides by the
three symbols. `scripts/tests/test_stencils.py` checks the symbols against the note's identities and
Taylor expansions, and both solvers against the symbol, to rounding. The scheme meets the definitions of § 2 unchanged: the
mask is the stencil's transfer.

**Counts and fill at s = 2, γ = 1**, counted as above on a 256 × 256 array. The transform count is
the same for all three, as the stencil enters only the symbol; the sparse count is nnz(L+U) per input
sample for one back-substitution, and the factorization is not in it. "Right side" is the multiply-adds
of B x, one nonzero per entry of B (5 per sample), which only the full scheme has.

<!-- table:stencil-counts -->
| Stencil | points per solve | FFT, counted per input sample | sparse LU, counted per input sample | right side, counted | fill, N=64 | fill, N=128 | fill, N=256 |
|---|---|---|---|---|---|---|---|
| five-point | 5 | 81.5 | 175.3 | 0.0 | 98 | 149 | 175 |
| nine-point | 9 | 81.5 | 191.8 | 0.0 | 127 | 158 | 192 |
| full Mehrstellen | 9, and 5 on the right side | 81.5 | 191.8 | 5.0 | 127 | 158 | 192 |
<!-- /table:stencil-counts -->

**Timings of one level** in milliseconds, s = 2, γ = 1, N × N array, best of five; the sparse rows
include the factorization and stop at N = 256 (memory, not a limit of the method). Machine for these
timings, recorded on its own line because a run with `--only` may use another machine than the tables
above; the two sets of timings compare only when the two machine lines agree, which a full run of
`reproduce.py` ensures:

<!-- table:stencil-machine -->
x86_64, 4 logical cores, Linux 7.0.0-1014-gcp, Python 3.13.16, NumPy 2.5.4, SciPy 1.18.1
<!-- /table:stencil-machine -->

<!-- table:stencil-timing -->
| Stencil | solver | N=64 | N=128 | N=256 |
|---|---|---|---|---|
| five-point | FFT | 0.1 | 0.2 | 0.7 |
| five-point | sparse LU | 13.6 | 117.3 | 774.8 |
| nine-point | FFT | 0.1 | 0.2 | 0.8 |
| nine-point | sparse LU | 21.7 | 138.5 | 1024.6 |
| full Mehrstellen | FFT | 0.1 | 0.3 | 0.9 |
| full Mehrstellen | sparse LU | 23.2 | 141.3 | 1058.7 |
<!-- /table:stencil-timing -->

**Anisotropy and aliasing** of the three masks, by the definitions of § 2 (cut |ω|ct = 1, the
passband; q = 2; the five-point columns are the Helmholtz columns of the first table of § 2):

<!-- table:stencil-measures -->
| ε = h/(ct) | γ | anisotropy, five-point | nine-point | full Mehrstellen | α₁, five-point | nine-point | full Mehrstellen |
|---|---|---|---|---|---|---|---|
| 0.1 | 1 | 2.25e-05 | 1.77e-09 | 6.19e-09 | 0.0053 | 0.0067 | 0.0029 |
| 0.25 | 1 | 1.40e-04 | 6.90e-08 | 2.42e-07 | 0.0316 | 0.0391 | 0.0179 |
| 0.5 | 1 | 5.60e-04 | 1.10e-06 | 3.88e-06 | 0.1092 | 0.1311 | 0.0667 |
| 1.0 | 1 | 2.22e-03 | 1.75e-05 | 6.23e-05 | 0.2954 | 0.3343 | 0.2092 |
| 2.0 | 1 | 8.63e-03 | 2.70e-04 | 1.02e-03 | 0.5344 | 0.5671 | 0.4516 |
| 0.1 | 2 | 4.49e-05 | 3.54e-09 | 1.24e-08 | 0.0000 | 0.0000 | 0.0000 |
| 0.25 | 2 | 2.81e-04 | 1.38e-07 | 4.84e-07 | 0.0000 | 0.0000 | 0.0000 |
| 0.5 | 2 | 1.12e-03 | 2.20e-06 | 7.75e-06 | 0.0015 | 0.0021 | 0.0006 |
| 1.0 | 2 | 4.44e-03 | 3.50e-05 | 1.25e-04 | 0.0424 | 0.0549 | 0.0192 |
| 2.0 | 2 | 1.72e-02 | 5.40e-04 | 2.03e-03 | 0.3069 | 0.3549 | 0.1994 |
<!-- /table:stencil-measures -->

**Reading.** The cost of the transform is the same for the three stencils (the stencil is a symbol), and
the sparse solver pays for the wider stencil only in the fill: 192 against 175 nonzeros of L+U per
unknown at N = 256 (nine-point and full scheme alike, which share the matrix; the full scheme adds
5 multiply-adds per sample and solve for B), and in the sparse timings, 1.2 to 1.4 times the
five-point's at N = 128 and 256 (the transform timings agree to the digit shown, to 1.2 times at N = 256). In the passband the nine-point mask
is more isotropic than the five-point's, by a factor of 30 at ε = 2 growing to 10⁴ at ε = 0.1 (γ = 1: the order
h⁴ against h²), and the full scheme's anisotropy is 3.5 to 3.8 times the nine-point's (STENCIL § 5's
constant 3.5) and still far below the five-point's. The aliasing α₁ goes both ways: the nine-point's is 6 to 26 % above the
five-point's at the same ε, the full scheme's 15 to 45 % below it (0.0667 against 0.1092 at ε = 0.5, γ = 1;
all three vanish to the digits shown at γ = 2 and ε ≤ 0.25). These are measures of the masks; nothing here
measures the per-level error of the subsampled pyramid (STENCIL §§ 4–5).

**Regenerate** these four tables, and only these, with

    uv run scripts/reproduce.py --only stencil-measures,stencil-counts,stencil-timing,stencil-machine

(about a minute); the counts, fill and measures are deterministic, the timings are those of the machine
above. The full command at the top rewrites them with everything else.

## 4. The run on inputs

The inputs are a disc (radius 0.3N, edge blurred over one sample), an oriented grating (period 8
samples, 30°), unit white noise, and the three CC0 images of `scripts/data/README.md`, all 512 × 512.
For each pyramid the table gives the relative L2 distance between level k of the decimated pyramid and
level k of the cascade on one grid with the same ranges s, 2s, 4s (γ = 1), sampled on the coarse grid.
At level 1 they are the same computation, which the zeros show; from level 2 the distance is what
decimating between levels costs (for the frame pyramid the error of Proposition 3.1(2); for the
Helmholtz pyramid that and the inexactness of Remark 3.4, not separated here).

<!-- table:image-run -->
| Input | ε = h/(ct) | frame, level 1 | 2 | 3 | Helmholtz, level 1 | 2 | 3 |
|---|---|---|---|---|---|---|---|
| disc | 0.25 | 0.0e+00 | 0.03 % | 0.07 % | 0.0e+00 | 0.02 % | 0.03 % |
| disc | 0.5 | 0.0e+00 | 0.09 % | 0.18 % | 0.0e+00 | 0.05 % | 0.07 % |
| disc | 1.0 | 0.0e+00 | 0.28 % | 0.51 % | 0.0e+00 | 0.16 % | 0.24 % |
| grating | 0.25 | 0.0e+00 | 0.00 % | 0.00 % | 0.0e+00 | 0.02 % | 0.00 % |
| grating | 0.5 | 0.0e+00 | 0.10 % | 0.01 % | 0.0e+00 | 0.18 % | 0.04 % |
| grating | 1.0 | 0.0e+00 | 1.59 % | 0.55 % | 0.0e+00 | 0.93 % | 0.80 % |
| noise | 0.25 | 0.0e+00 | 2.77 % | 2.73 % | 0.0e+00 | 3.35 % | 2.87 % |
| noise | 0.5 | 0.0e+00 | 10.28 % | 10.47 % | 0.0e+00 | 12.21 % | 10.92 % |
| noise | 1.0 | 0.0e+00 | 36.43 % | 43.79 % | 0.0e+00 | 37.75 % | 43.69 % |
| leaves | 0.25 | 0.0e+00 | 0.03 % | 0.05 % | 0.0e+00 | 0.02 % | 0.03 % |
| leaves | 0.5 | 0.0e+00 | 0.12 % | 0.18 % | 0.0e+00 | 0.08 % | 0.09 % |
| leaves | 1.0 | 0.0e+00 | 0.45 % | 0.69 % | 0.0e+00 | 0.32 % | 0.39 % |
| brick | 0.25 | 0.0e+00 | 0.03 % | 0.03 % | 0.0e+00 | 0.02 % | 0.02 % |
| brick | 0.5 | 0.0e+00 | 0.14 % | 0.13 % | 0.0e+00 | 0.12 % | 0.08 % |
| brick | 1.0 | 0.0e+00 | 0.79 % | 0.74 % | 0.0e+00 | 0.69 % | 0.58 % |
| facade | 0.25 | 0.0e+00 | 0.02 % | 0.04 % | 0.0e+00 | 0.02 % | 0.02 % |
| facade | 0.5 | 0.0e+00 | 0.10 % | 0.13 % | 0.0e+00 | 0.07 % | 0.07 % |
| facade | 1.0 | 0.0e+00 | 0.40 % | 0.54 % | 0.0e+00 | 0.29 % | 0.33 % |
<!-- /table:image-run -->

White noise, whose spectrum is flat, is the input that sees the whole transfer and gives the largest
distances (10 % at ε = 0.5); the images, whose power is at low frequency, give 0.1–0.8 %. For the frame
family the distance at level 3 is within about 2 % of level 2 at ε ≤ 0.5 on noise (frame 10.28 and
10.47 %), which is the "roughly constant across levels" of Proposition 3.1(2), and it falls with ε.
The two families are mostly within a factor of 1.5 of each other, and neither is better on every
input (the grating at ε = 1: frame 1.59 and 0.55 %, Helmholtz 0.93 and 0.80 %): no choice between
them follows from this table.

**Anisotropy on a grating.** The gain of one undecimated step on cos(2π(k·x)/64), measured by
applying the implementation, against the transfer formula, at two wave numbers (|k| = 5 and 10 periods
per 64 samples, that is |θ|ε⁻¹ ≈ 1 and 2 at s = 2), along an axis and along the diagonal-like
direction of the same |k|:

<!-- table:gratings -->
| wave vector (periods per N=64) | angle | frame, measured | frame, formula | Helmholtz, measured | Helmholtz, formula |
|---|---|---|---|---|---|
| (5, 0) | 0.0° | 0.51943 | 0.51943 | 0.51424 | 0.51424 |
| (4, 3) | 36.9° | 0.46837 | 0.46837 | 0.51192 | 0.51192 |
| (10, 0) | 0.0° | 0.22310 | 0.22310 | 0.21952 | 0.21952 |
| (8, 6) | 36.9° | 0.13079 | 0.13079 | 0.21316 | 0.21316 |
<!-- /table:gratings -->

The implementation reproduces the formulas to the digits shown. At the edge of the passband the
frame step passes a grating along the axis 11 % more strongly than at 37° (0.519, 0.468), against
0.5 % for the Helmholtz step; at twice that wave number the difference is 71 % against 3 %. This is
the same anisotropy as the figure's, measured on a signal and outside the band the figure uses.

## 5. On images: the examples of the computation paper

The four figures `figures/images-*.png` and the four tables below are written by

    uv run scripts/image_experiments.py

(about a minute and a half; `--no-figures` writes the tables only, and `reproduce.py` rewrites the
tables with everything else). Everything is periodic, h = 1, q = 2, γ = 1, and ρ = h/s with s the
range of a step in the units of the grid it acts on. The input is the CC0 facade of
`scripts/data/README.md` (512 × 512, grey values in [0, 1]) or a synthetic image made by the script.
A **distance** is a root-mean-square difference in units of the input's root-mean-square contrast (its
deviation from its mean), so it compares across levels. The reference called **continuum Matérn** is
the step (1 + s²|ω|²)⁻¹ applied by the transform to the band-limited interpolant of a level: the
isotropic pyramid the grid families approximate, on the same grids. Nothing is random.

**The levels of a photograph.** Level k of each pyramid against level k of the continuum Matérn
pyramid. "Gaussian" is the sampled Gaussian of the Matérn step's variance, 2s² per axis, 4σ taps.

<!-- table:images-levels -->
| ρ | family | level 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| 1.0 | five-point | 0.895 % | 0.887 % | 0.891 % | 0.858 % |
| 1.0 | nine-point | 1.107 % | 1.081 % | 1.085 % | 1.078 % |
| 1.0 | full Mehrstellen | 0.220 % | 0.197 % | 0.183 % | 0.178 % |
| 1.0 | frame Matérn | 1.077 % | 1.258 % | 1.299 % | 1.303 % |
| 1.0 | Gaussian | 3.935 % | 3.948 % | 4.048 % | 4.214 % |
| 0.5 | five-point | 0.388 % | 0.249 % | 0.209 % | 0.217 % |
| 0.5 | nine-point | 0.482 % | 0.305 % | 0.263 % | 0.271 % |
| 0.5 | full Mehrstellen | 0.070 % | 0.033 % | 0.021 % | 0.014 % |
| 0.5 | frame Matérn | 1.400 % | 1.075 % | 1.072 % | 1.023 % |
| 0.5 | Gaussian | 5.663 % | 4.629 % | 4.491 % | 4.849 % |
| 0.25 | five-point | 0.142 % | 0.065 % | 0.057 % | 0.061 % |
| 0.25 | nine-point | 0.176 % | 0.081 % | 0.071 % | 0.075 % |
| 0.25 | full Mehrstellen | 0.019 % | 0.005 % | 0.003 % | 0.001 % |
| 0.25 | frame Matérn | 1.937 % | 1.418 % | 1.242 % | 1.429 % |
| 0.25 | Gaussian | 6.929 % | 5.000 % | 4.991 % | 5.612 % |
<!-- /table:images-levels -->

**Anisotropy on a zone plate.** The pair cos(αr²), sin(αr²) on 2048 × 2048, windowed to the disc
r < 1024, with α chosen so that the local frequency reaches π/8 at the window's edge: the three
decimations to level 3 alias nothing, and on the 256 × 256 grid of level 3 the local frequency Θ
reaches π at the edge. The envelope of level 3, √(cos² + sin²), read on the circle |Θ|s = b by cubic
interpolation at 91 angles in [0, π/4], gives the spread (max − min)/max. It is set beside the same
spread of the transfer of the level-3 kernel, ∏_{j ≤ 3} m(Θ/2^j), and of the knot kernel (40
factors), the relative anisotropy of § 2. ρ = 0.5.

<!-- table:images-zone-plate -->
| family | b = \|Θ\|s | spread on the image | level-3 kernel | knot kernel (40 factors) |
|---|---|---|---|---|
| frame Matérn | 1 | 1.195e-02 | 1.331e-02 | 1.332e-02 |
| frame Matérn | 2 | 1.193e-01 | 1.229e-01 | 1.230e-01 |
| frame Matérn | 3 | 3.156e-01 | 3.180e-01 | 3.182e-01 |
| five-point | 1 | 5.032e-04 | 5.602e-04 | 5.604e-04 |
| five-point | 2 | 5.574e-03 | 5.725e-03 | 5.728e-03 |
| five-point | 3 | 1.815e-02 | 1.828e-02 | 1.829e-02 |
| nine-point | 1 | 1.331e-06 | 1.102e-06 | 1.102e-06 |
| nine-point | 2 | 4.403e-05 | 4.428e-05 | 4.428e-05 |
| nine-point | 3 | 3.116e-04 | 3.133e-04 | 3.133e-04 |
| full Mehrstellen | 1 | 4.654e-06 | 3.876e-06 | 3.876e-06 |
| full Mehrstellen | 2 | 1.560e-04 | 1.569e-04 | 1.569e-04 |
| full Mehrstellen | 3 | 1.110e-03 | 1.117e-03 | 1.117e-03 |
| Gaussian | 1 | 1.068e-05 | – | – |
| Gaussian | 2 | 4.078e-05 | – | – |
| Gaussian | 3 | 7.030e-05 | – | – |
| continuum Matérn | 1 | 3.228e-08 | – | – |
| continuum Matérn | 2 | 2.647e-08 | – | – |
| continuum Matérn | 3 | 1.760e-08 | – | – |
<!-- /table:images-zone-plate -->

**Decimated against continuum.** Level n of the decimated pyramid of each stencil against the
continuum level n, the n Matérn steps of ranges s, 2s, …, 2^{n−1}s applied to the band-limited
interpolant of the input and sampled on the grid of level n: the comparison of
`prop:transfer-uniformly-close`, made on the image rather than on the kernels.

<!-- table:images-decimation -->
| stencil | ρ | level 1 | 2 | 3 | 4 | 5 | (level 1..5) / ρ² |
|---|---|---|---|---|---|---|---|
| five-point | 1.0 | 8.95e-03 | 1.11e-02 | 1.06e-02 | 9.97e-03 | 9.87e-03 | 0.0090, 0.0111, 0.0106, 0.0100, 0.0099 |
| five-point | 0.5 | 3.88e-03 | 2.71e-03 | 2.18e-03 | 2.20e-03 | 2.36e-03 | 0.0155, 0.0109, 0.0087, 0.0088, 0.0095 |
| five-point | 0.25 | 1.42e-03 | 6.69e-04 | 5.81e-04 | 6.09e-04 | 6.70e-04 | 0.0227, 0.0107, 0.0093, 0.0097, 0.0107 |
| five-point | 0.125 | 4.65e-04 | 1.78e-04 | 1.60e-04 | 1.69e-04 | 1.98e-04 | 0.0297, 0.0114, 0.0102, 0.0108, 0.0127 |
| nine-point | 1.0 | 1.11e-02 | 1.28e-02 | 1.23e-02 | 1.20e-02 | 1.18e-02 | 0.0111, 0.0128, 0.0123, 0.0120, 0.0118 |
| nine-point | 0.5 | 4.82e-03 | 3.24e-03 | 2.71e-03 | 2.73e-03 | 2.94e-03 | 0.0193, 0.0130, 0.0108, 0.0109, 0.0117 |
| nine-point | 0.25 | 1.76e-03 | 8.27e-04 | 7.18e-04 | 7.52e-04 | 8.26e-04 | 0.0282, 0.0132, 0.0115, 0.0120, 0.0132 |
| nine-point | 0.125 | 5.78e-04 | 2.22e-04 | 1.97e-04 | 2.08e-04 | 2.07e-04 | 0.0370, 0.0142, 0.0126, 0.0133, 0.0132 |
| full Mehrstellen | 1.0 | 2.20e-03 | 5.23e-03 | 4.49e-03 | 4.03e-03 | 3.81e-03 | 0.0022, 0.0052, 0.0045, 0.0040, 0.0038 |
| full Mehrstellen | 0.5 | 6.96e-04 | 8.64e-04 | 5.04e-04 | 2.99e-04 | 1.76e-04 | 0.0028, 0.0035, 0.0020, 0.0012, 0.0007 |
| full Mehrstellen | 0.25 | 1.87e-04 | 1.34e-04 | 6.78e-05 | 3.22e-05 | 1.31e-05 | 0.0030, 0.0021, 0.0011, 0.0005, 0.0002 |
| full Mehrstellen | 0.125 | 4.76e-05 | 2.00e-05 | 8.34e-06 | 3.02e-06 | 1.11e-06 | 0.0030, 0.0013, 0.0005, 0.0002, 0.0001 |
<!-- /table:images-decimation -->

**The jet and a rotation.** The input is the facade, mean removed, in a disc of radius 0.3N with a
smooth edge on a 512 × 512 zero canvas, band-limited to |θ| ≤ 0.2π with a raised-cosine roll-off, so
that the two decimations to level 2 alias nothing and the rotation by three transform shears folds
nothing past the Nyquist frequency of level 2. The input is rotated by 30°; the pyramid is taken to level 2, the step of range s is
applied there, and its jet is computed (the Laplacian by the identity (u − f)/s² for the three
Helmholtz stencils, by the five-point stencil for the frame family, exactly for the continuum step;
the Hessian by second differences with the mixed entry as named); the jet is rotated back, the
Hessian turned as a tensor, and compared with the jet of the unrotated input on the disc of radius
0.28 of the level's grid, relative to the latter's norm. The continuum Matérn row is the floor of the
procedure.

<!-- table:images-rotation -->
| family | ρ | value u | Laplacian | Hessian, half-sample mixed | Hessian, central mixed |
|---|---|---|---|---|---|
| continuum Matérn | 1.0 | 2.32e-07 | 2.36e-06 | 2.44e-06 | – |
| continuum Matérn | 0.5 | 9.17e-08 | 6.69e-07 | 5.76e-07 | – |
| continuum Matérn | 0.25 | 1.90e-06 | 4.12e-06 | 4.60e-06 | – |
| five-point | 1.0 | 4.12e-03 | 1.15e-02 | 3.50e-02 | 1.04e-01 |
| five-point | 0.5 | 1.55e-03 | 2.99e-03 | 1.35e-02 | 4.53e-02 |
| five-point | 0.25 | 5.23e-04 | 9.29e-04 | 4.07e-03 | 1.49e-02 |
| nine-point | 1.0 | 3.58e-04 | 1.36e-03 | 5.77e-02 | 9.65e-02 |
| nine-point | 0.5 | 5.93e-05 | 1.07e-04 | 2.35e-02 | 3.98e-02 |
| nine-point | 0.25 | 6.03e-06 | 9.96e-06 | 7.26e-03 | 1.24e-02 |
| full Mehrstellen | 1.0 | 1.07e-03 | 3.85e-03 | 4.48e-02 | 8.76e-02 |
| full Mehrstellen | 0.5 | 1.74e-04 | 3.07e-04 | 1.89e-02 | 3.58e-02 |
| full Mehrstellen | 0.25 | 1.84e-05 | 3.29e-05 | 6.56e-03 | 1.18e-02 |
| frame Matérn | 1.0 | 2.04e-02 | 1.29e-01 | 1.32e-01 | 1.95e-01 |
| frame Matérn | 0.5 | 2.62e-02 | 2.00e-01 | 2.02e-01 | 2.18e-01 |
| frame Matérn | 0.25 | 3.32e-02 | 2.36e-01 | 2.41e-01 | 2.45e-01 |

Laplacian identity on the facade, ρ = 0.5, levels 0-3: max |Δ₅u − (u − f)/s²| = 2.5e-15, against max |(u − f)/s²| = 0.100.
<!-- /table:images-rotation -->

## 6. Not measured

- A multigrid solver and a Gaussian by real-pole recursion are not implemented, so the old drafts'
  figures for them are untested. Stable and Student-t corners, and the ring quadrature, are outside
  this item.
- Timings are of NumPy and SciPy on one laptop. No statement is made about an optimized implementation.
- The size of the Helmholtz pyramid's subsampling discrepancy (plan item B) is not isolated: the table
  of § 4 mixes it with the sampling error.
- The nine-point and the full Mehrstellen scheme are measured (the section "The three stencils") for
  cost, anisotropy and α₁, at s = 2, γ = 1 for cost, and on the facade in § 5, but not on the other
  inputs of § 4 or in the cascade table. Their timings compare with the other tables' only when the two machine lines agree.
  The sparse timings stop
  at N = 256.
- Anisotropy and aliasing are defined above for the families' transfers at q = 2 and an integer γ ≤ 2.
  Other q and larger γ run in the same code and are not tabulated.
- No claim about recognition or the statistics of natural images is made or supported.
