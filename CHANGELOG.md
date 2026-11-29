# Changelog

All releases of this module are recorded here, newest first, with what changed and why, and in
particular which statements were renumbered, strengthened, weakened or withdrawn (hub `RELEASES.md`,
rule 2).

## computation-v0.1 — 2026-11-29 — first release of the computation paper: computing image pyramids in the plane

The article *Spatial scale space from hemigroup axioms: computing image pyramids in the plane*: a
paper of 104 pages (Sections 1 to 7 and Appendix A). It is the second of the two papers of
Paper VI and cites the first, the theory paper (`pyramids-v0.1`), by its released statement
numbers, which its Section 2 restates with that paper's proofs cited, not repeated. It also cites
the author's earlier released papers, each by its released version. This is its
first release: no statement is renumbered, strengthened, weakened or withdrawn against an earlier
version, and the statement numbers below are the ones to cite.

What it states. On the continuum, no finite composition of constant-coefficient first-order passes
along fixed directions in the plane has the transfer of the isotropic octave step (Theorem 4.1),
and among the isotropic laws only the Gaussian splits along the axes of a frame (Lemma 4.3,
Proposition 4.4). The step is computed instead by a solve with a grid Laplacian, and Section 3
compares three. The five-point kernel is positive at every range (Proposition 2.14, restated).
Collatz's nine-point stencil is the one consistent nine-point stencil with fixed weights and the
square's symmetries whose h² error is rotation invariant (Proposition 3.4). The full Mehrstellen
kernel is positive only at and above a threshold range (Propositions 3.14 and 3.15). A maximum
principle on a set of neighbours is decided by one test on the weights of the convolution inverse
(Proposition 3.8): on a finite symmetric neighbourhood the five-point kernel has it exactly when
the set contains the four axis neighbours, the nine-point kernel exactly when it contains the eight
neighbours (Propositions 3.9 and 3.10), and the full Mehrstellen kernel on none (Proposition 3.18).
The subsample of a discrete Helmholtz kernel is not, after renormalization, a member of that family
on the coarser grid (Proposition 3.19). Yet for an integer ratio q ≥ 2 and one five- or nine-point
solve per level on a fine grid, every level's renormalized impulse response has transfer within
order (h/range)² of the continuum octave steps it replaces, on the level's Nyquist cell, uniformly
in the level (Proposition 4.11). For the Cin family, a ring of N directions has an error that falls
faster than any geometric rate in N on a band of frequencies (Proposition 4.13, Theorem 4.14), and
no regular ring other than the square of four directions sits on the lattice (Lemma 4.16). For one
step of index 1 on an L² input, the output's Hessian comes from second-order Riesz transforms of
input minus output (Theorem 5.3); no finite filter gives its traceless part (Proposition 5.2), and
on the grid no real square root of a second difference is summable (Proposition 5.4). The measured
part (Sections 3.3, 4.2 to 4.7 and 6) is anisotropy, aliasing, cost and the decimation error, on
synthetic inputs and three CC0 photographs, reproduced by the deposited scripts
(`uv run scripts/reproduce.py` for the figure and the tables).

What is machine-checked. The numbered statements of Sections 3 to 5 have formal counterparts in
Lean 4 (`v4.31.0`, on Mathlib at `v4.31.0`), importing `ScaleSpaceCore` at `v0.5.0` and the
affine paper's development at `v0.1`, except Propositions 4.15 and 5.5, which are proved on paper.
All of them are machine-checked except the bounds in total variation of Proposition 4.9 (its
clause (3) and the upper bound of (4)), which are proved on paper; clause (3) of Proposition 3.14
is computer-assisted (certified enclosures). The checked statements rest on Lean's three logical
axioms only, except Proposition 3.1, which reads two axioms of the Lévy–Khintchine theorem, and
Proposition 3.21, which reads its three axioms and that of Khintchine's theorem on null arrays
(Section 1.1 and Appendix A). The connecting prose and the measurements are not machine-checked,
and the formal statements were compared with the printed ones by AI agents only.

Reviews. Three external rounds, all by AI systems of vendors other than the one whose models wrote
the paper, each against a build frozen at a tag (`computation-review-r1` to `-r3`): Gemini Argon 4
(content at Medium, presentation at High), GPT-6.2 Astra Ultra (content) and Gemini 4 Neon High
(content). The reports and the plans that record what was done with each finding are under
`notes/`, with the citation audit. No human other than the author has reviewed the paper; the
statement on the use of AI says how the work was done.

<!-- The date and the title of the heading below are the author's (2026-11-23). The date is the
deposit's (the export reads it from this heading). -->
