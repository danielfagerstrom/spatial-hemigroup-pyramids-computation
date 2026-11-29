# Prompt for the second external review of the computation paper

Filled from article-kit `docs/templates/external-review-prompt.md`, on the model of
`PROMPT-round1.md`. The procedure is `PROCESS.md` § 9; this directory's `README.md` says what is
kept here.

## For the author

Attach the PDF of the frozen build, tag `computation-review-r2`: `review-build-r2-paper.pdf` in
this directory. It is untracked, and `README.md` gives its commit and page count. Attach nothing
else. In particular, do not attach the theory paper, which the manuscript restates where it uses it,
or round 1's reviews: the reviewer meets the text as a new referee does.

Run the prompt in a system of another vendor than the one that wrote the text. The text was written
with Anthropic's Claude. Set the system to its highest reasoning effort. Round 1 was Gemini Argon 4,
and a different system gives an independent read. Save the output verbatim here as
`review-<part>-r2-<system>-<setting>.md`, with `<part>` `A` (content) or `B` (presentation).

If the system stops before the end, run part A once per block of sections (§§ 1–3, § 4, §§ 5–7
with the appendix), with "Review sections N to M in detail and the rest for consistency with them"
added at its head. Save each output with the block in the name.

---

## Part A, a content review

You are a referee for a mathematical-imaging journal (JMIV class), reviewing the attached
manuscript, *Spatial scale space from hemigroup axioms: computing image pyramids in the plane*.

It belongs to a series on linear scale space built from hemigroup axioms, in which two smoothing
steps compose to one with no additive scale parameter. Its companion paper, *Spatial scale space
from hemigroup axioms: the theory of image pyramids* (version 0.1, DOI 10.5281/zenodo.24480183),
keeps covariance under the powers of one dilation ratio q. It selects there an isotropic family
whose octave step is one implicit heat step, the Matérn pyramid. This manuscript computes that
family in the plane, on grids, with decimation, and asks what each way of computing it keeps.

Section 2 restates, as numbered statements with that paper's numbers, every result it uses of the
companion paper. **Take those results as given, and do not review them.** They are proved and
machine-checked in the companion paper, which is published. Check only that this manuscript uses
each within its stated hypotheses, and say where Section 2 is not enough to read the rest. The
same holds for the author's earlier papers it cites by number. The manuscript is meant to be
readable on its own: say where it is not.

The manuscript has been revised after a referee report. You have not seen that report, and you
should not assume that anything has already been checked. Write a detailed referee report. Be
specific, cite pages of the PDF, and separate what is wrong from what is merely improvable.

1. **Overall assessment and recommendation** (accept, minor revision, major revision, reject),
   with the reasons in a paragraph.
2. **The headline claims against what is proved.** The abstract, the introduction's account of what
   the paper does and "How far the paper goes", and the discussion of Section 7, which opens with a
   recipe for an implementer, make claims. Check each against the statements and proofs that are
   supposed to carry it. Say where a claim is stronger than its result, where a qualification made
   in the body is missing from the headline, and where a scope statement leaves a wrong impression.
   These claims are the most at risk:
   - that no cascade of first-order passes along fixed directions has the Helmholtz resolvent as
     its transfer in d ≥ 2 (Theorem 4.1);
   - that Collatz's weight 1/3 is the only one among the consistent nine-point stencils with the
     square's symmetries whose h² error is rotation invariant (Proposition 3.4), and the orders of
     rotation covariance of its kernels, uniform and at fixed frequency (Propositions 3.5 and 3.6);
   - which stencil keeps the grid maximum principle on which neighbourhood (Propositions 3.8 to
     3.12 and 3.18);
   - the full Mehrstellen scheme's positivity threshold (Propositions 3.15 and 3.16);
   - that for an integer q ≥ 2 and d ≥ 2 no subsample of a discrete Helmholtz member is a multiple
     of a member on the coarser grid (Proposition 3.19(3)), and the subsampling discrepancy
     (Proposition 4.9);
   - that the frame mask of every integer index has an exact grid pyramid (Lemma 3.20 and
     Proposition 3.21);
   - that every renormalized level of the decimated pyramid has its transfer within order ρ² of
     the continuum levels, uniformly in the level (Proposition 4.11), and that the alias sum is of
     order ρ⁴ from level 2 on (Lemma 4.12);
   - that among isotropic laws in the plane only the Gaussian is separable, in any linear frame
     (Lemma 4.3 and Proposition 4.4(3));
   - the error bound of the ring of N directions for the q-Cin cascade (Proposition 4.13 and
     Theorem 4.14);
   - the Hessian of one step's output as second-order Riesz transforms of the level difference
     (Proposition 5.2 and Theorem 5.3), and on the grid the half-sample root and the bound on its
     decay (Proposition 5.4(3)–(5)).

   Check also the abstract's "machine-checked in Lean 4, with listed exceptions, and rest on two
   cited facts, the Lévy–Khintchine representation and Khintchine's theorem on null arrays" against
   Section 1.1 and Appendix A.
3. **Mathematical correctness.** Read the statements and proofs of Sections 3 to 5. Report every
   gap, error or unjustified step, with the page. Pay particular attention to what Section 1.1 says
   is not machine-checked, where the printed argument is all there is:
   - the bounds in total variation of Proposition 4.9 (clause (3) and the upper bound of
     clause (4)), proved on paper only;
   - clause (3) of Proposition 3.14, which is computer-assisted;
   - the three prose arguments of Section 5.2 after Theorem 5.3: applying the theorem to the levels,
     the Sobolev reading of one step, and the white-noise and corner computations;
   - the three prose computations of Section 4.4: the expansion that reads the constant ξ_q, the
     leading term of the error in total variation, with its derivation of the constant
     (q² − 1)/(12π), and the first-order constants of its plateau.

   The steps that deserve a second look:
   - the uniqueness argument of Proposition 3.4 and the sharpness of the order ρ² at index 1
     (Proposition 3.6);
   - the reduction of the grid principle to the signs of the inverse kernel's weights (Proposition
     3.8), and its use for each stencil;
   - the alias sum and the symbol bounds behind Propositions 4.9 and 4.11 and Lemma 4.12
     (Lemmas 4.6 to 4.8), and the constant of Lemma 4.12;
   - the step from a cascade of first-order passes to the polynomial statement of Theorem 4.1 (the
     transfer of a pass as a quotient of polynomials of degree at most one, and the irreducibility
     of 1 + t²|ω|²). The lemma it rests on, Lemma 2.12, is the companion paper's and is given;
   - the Nyquist argument of Proposition 5.4(3) and the lower bound of 5.4(5).

   The two cited facts are read through the companion paper: the Lévy–Khintchine representation in
   Proposition 3.1, and both in Proposition 3.21, through the companion paper's exactness of the
   frame mask at index 1. Check that their hypotheses hold where they are used.
4. **The numerical examples.** The measurements in the manuscript are not proved, and the text
   says so:
   - the anisotropy and aliasing of Section 3.3, with Figures 2 and 3 and Tables 1 and 2;
   - the plateaus, slopes and level-1 comparisons of Section 4.4;
   - the ring numbers and the interpolation bias of Section 4.5;
   - the costs and the numerical run of Sections 4.6 and 4.7, including the sparse solver's
     factorization timed apart from its solve;
   - the examples on photographs and a zone plate of Section 6.

   Are the checks well designed, and do the reported numbers support what the text concludes? Is
   anything concluded that a computation cannot show? Is each computation described well enough to
   be reproduced: grids, windows, truncations, quadrature and sampling, the image and its crop?
   Where a measurement is set beside a predicted constant, is the comparison fair?
5. **The trust base.** Section 1.1 states what the machine-checked development (Lean 4, Mathlib)
   assumes, what is not formalized and what is only measured, and Appendix A gives the versions
   and Lean's report on the headline statements. Is the account clear, complete and honest, as a
   reader would judge it? Is anything claimed as verified that the text elsewhere qualifies?
6. **Novelty and relation to prior work.** Check the positioning against:
   - Burt (1981) and Burt and Adelson (1983) on decimated pyramids;
   - Collatz's Mehrstellen method (1960) and Lindeberg's discrete scale space (1990) on the
     nine-point stencil;
   - implicit and splitting schemes for diffusion: Peaceman and Rachford (1955), the locally
     one-dimensional schemes (Gourlay 1985; Cai 1989), additive operator splitting (Weickert 1998),
     and the recursive implicit step of Alvarez and Mazorra (1994);
   - nonstationary iterated Tikhonov regularization (Hanke and Groetsch 1998) and its reading as
     diffusion (Radmoser, Scherzer and Weickert 2000);
   - multi-scale edge-preserving decompositions and convolution pyramids (Farbman et al. 2008 and
     2011);
   - the SPDE approach to Matérn fields and its solvers (Lindgren, Rue and Lindström 2011;
     Lindgren, Bolin and Rue 2022);
   - multigrid reduction on the rotated grid (Ries, Trottenberg and Winter 1983);
   - the Riesz transform in imaging: the monogenic signal and scale space (Felsberg and Sommer 2001,
     2004), and steerable wavelets and pyramids (Unser and Van De Ville 2010);
   - the local jet (Koenderink and van Doorn 1987).

   Is anything claimed as new that is known, attributed wrongly, or missing? In particular, check the
   claim that decimation between implicit steps, and its distance from the continuum family, were
   not found in that literature.
7. **Exposition and structure.** Where does the argument become hard to follow? Where is a
   definition used before it is given, or a forward reference load-bearing? Where does the paper
   lean on the companion paper beyond what Section 2 restates? What should a journal version of a
   paper of this length lose?
8. **A numbered list of required changes** and a separate **numbered list of suggestions**, each
   item with a page reference and one sentence of reason.

Do not summarize the paper back to the author beyond what the assessment needs. Do not soften
findings; a wrong claim should be called wrong. If you are unsure whether something is an error,
say so and say what would settle it.

---

## Part B, a presentation review (optional, a second run)

You are an experienced editor of a mathematical-imaging journal. Read the attached manuscript,
*Spatial scale space from hemigroup axioms: computing image pyramids in the plane*, as its intended
reader would. That reader is a mathematically mature researcher in scale-space theory and
mathematical imaging who computes pyramids. They are at ease with Fourier analysis, finite
differences, PDEs and linear scale space. They are not assumed to know infinitely divisible laws,
Lévy measures or the companion paper beyond what Section 2 restates. The manuscript has been
revised after an earlier presentation review, which you have not seen. Rank the twenty changes that
would most improve its readability, each with a page reference, what is wrong, and a concrete fix.
Mathematical correctness is out of scope.
