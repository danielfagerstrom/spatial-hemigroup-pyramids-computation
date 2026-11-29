# Response plan: external review round 2 of the computation paper

*The input is round 2 of `PROCESS.md` § 9, against the build frozen at the tag
`computation-review-r2` (commit `26770c5`, 92 pp.). The author ran part A (content, a referee
report) in GPT-6.2 Astra at its Ultra setting on 2026-11-28:
`reviews-computation/review-A-r2-gpt6.2-astra-ultra.md`, with the PDF beside it. Part B has not
been run.*

*Every finding was checked against the text at the tag, the blueprint, the Lean and, for the
numbers, the scripts and `MEASURED.md`, before it was sorted. None of the checkers wrote the text:
three opus agents took the mathematics (§§ 2–3, § 4, § 5), a sonnet agent took the numerical
examples, the trust base and the exposition, and the librarian took the prior work. The session
spot-checked the claims that change a verdict: the Lean definition of `convd` and the statement of
`convd_push_eq_dilFun`. Locations are `file.tex:line` in `paper-b/` at the tag; BP is the
blueprint; pages are the build's.*

## Summary

Part A recommends major revision. It finds Proposition 4.11 the strongest contribution, and it
finds the paper-only bounds in total variation sound. It reproduces every number it recomputed: the
check found no mismatch with the paper or `MEASURED.md`, except a ratio printed as "about 330" that
is 325. Its case for major revision is that several headline sentences claim more than the
statements, and that some prose claims are false.

The check confirms most of the report. No numbered statement is false as mathematics. Two shared
statements are wrongly worded (batch 0), and about fifteen sentences of prose are false as printed.
Two open problems of § 7.2 are settled by arguments the report gives and the check verified. Five
prior-work claims need sources the library does not hold yet.

**Two of the errors were made by round 1's response.**
- **"At every point" in Proposition 4.4(1)** (batch 0 of round 1). The frame identity was stated at
  every point because its Lean, `convd_push_eq_dilFun`, holds at every point. It does so only
  because `convd` is a Bochner integral, which Lean sets to 0 where the integrand is not
  integrable. For $f = r^{-1}1_{r<1} \in L^1(\RR^2)$ and $\mu = L_1 \otimes \delta_0$ the convolution
  diverges at the origin. Neither side of the identity is false, but "at every point" presupposes a
  value where there is none. The axiom report cannot show this, and neither round's checking did.
- **"Applied to the input"** in the headline sentences on Proposition 4.11 (batch 1, R1). The
  proposition bounds the transfer of the level computed from a unit impulse on the retained phase,
  renormalized. It does not bound the operator on a general input: an impulse moved by one fine
  pixel changes the alias phases. Round 1's statement check caught this in the new § 7 recipe, and
  the recipe was fixed; the same phrase was left in the introduction, § 6.1 and § 7.1.

A general lesson, for article-kit's wishlist: a Lean statement "at every point" about an integral
says nothing where the integral diverges, and a printed statement transcribed from it needs the
condition "where it converges absolutely".

## Found while checking

- **Prop. 3.17 (`prop:full-mehrstellen-cascade`) says the members of range $t \ge h/\sqrt8$ "form an
  exact cascade"** (`03-helmholtz.tex:1004–1005`). That is not an instance of Def. 2.10, which needs
  probability laws at every $0 \le s \le t$. The Lean (`full_mehrstellen_cascade`) proves the
  composition and positivity clauses only. The handoff listed this as open; the report raises it,
  and the check confirms it. It is decision D3.
- **The sense-(1) inference at `04-computation.tex:453–455`** ("At $\gamma = 1$ the grid pyramid is
  exact, so the computation is exact in sense (1)") is a non sequitur. The record formula holds for
  every mask, and by Prop. 3.21 the ladder is exact at every index.
- **Table 5's five-point entry** says "$\mathcal N_4$ and $\mathcal N_8$". By Prop. 3.8 the
  five-point kernel passes exactly on the neighbourhoods containing $\mathcal N_4$, as the nine-point
  kernel passes exactly on those containing $\mathcal N_8$.

## The findings

### Headlines and the trust base (report §§ 1–2, 5)

| Id | Finding | Verdict | What was found | Answer |
|---|---|---|---|---|
| H1 | 4.11 is an impulse-response bound; "applied to the input" and "does not make the error grow" overclaim | **confirmed** | Def. 4.10 (`04:1104–1108`): $A_0 = \delta_0$, renormalized at each level. "Applied to the input": `01:115–117`, `06:111–113`, `05b:26–27`. "Does not … grow": `01:111`. The abstract (`00:14–16`) does not name the impulse. | **Accept** (batch 1): name the unit impulse on the retained phase, the renormalization, the small-$\rho$ restriction; "stays bounded uniformly in the level". |
| H2 | "On eight neighbours only" is false | **confirmed** | `00:12`, `01:96`, Table 5 `04:1444`. By Prop. 3.8 the nine-point kernel passes on every finite symmetric $\mathcal N \supseteq \mathcal N_8$. | **Accept** (batch 1): "on a neighbourhood exactly when it contains the eight neighbours", and the five-point entry likewise. |
| H3 | Collatz's uniqueness needs "fixed weights" | partly | Def. 3.3 (`03:212`) has it; the abstract and `01:83–85` drop it. $\beta(h) = 1/3 + h^2$ has an isotropic $h^2$ error. | **Accept** (batch 1). |
| H4 | The Mehrstellen threshold includes equality | **confirmed** | Every formula has $\rho \le 2\sqrt2$; the prose says "above" (`00:13`, `03:990, 995`). | **Accept** (batch 1): "at and above". |
| H5 | The closeness recommendation is for one metric, level and origin convention | partly | § 7 qualifies it; `01:153–155` does not. | **Accept** (batch 1). |
| H6 | "A solve is needed" overstates Theorem 4.1 | **confirmed** | `01:66, 71–72`, `00:8–9`, `06:57–59`. The theorem is about continuum, constant-coefficient first-order passes; a grid pass, a sum (AOS), a block method are outside it. | **Accept** (batch 1): say "continuum first-order passes" at each headline. A grid analogue is option D5. |
| H7 | The abstract invites the reading that every numbered statement reads both cited facts | **confirmed** | `00:26–28` against § 1.1 (`01:251–264`): only Props. 3.1 and 3.21 read them. | **Accept** (batch 1): "the new statements of §§ 3–5 … except two bounds in total variation; two of them read …". |
| T1 | Name the two unproved declarations; print a clause-to-declaration table with the dependencies of 3.1 and 3.21 | **confirmed** | `01:298–300` names neither (`subsampling_discrepancy_3`, `_4`, in `PyramidsSkeleton`). Appendix A prints nine headline lines only. | **Accept** (batch 1): the names in § 1.1, and a table in Appendix A. |
| T2 | p. 90 promises a DOI on p. 1 and a public export that do not exist | **confirmed** | `declarations.tex:19–23`; `main.tex:63` is the draft line; the export repository does not exist yet (`declarations.tex:3–5` says "proposed"). Expected before the release. | **Decision D6** (how a reviewer reaches the code before the release). The declaration's tense: batch 1. |
| T3 | "Neither proved nor checked" for the measurements | partly | `01:226`. | **Accept** (batch 1): "not formally certified; reproduced by the scripts". |

### Stencils, the principle, Mehrstellen and subsampling (report § 3, first half)

| Id | Finding | Verdict | What was found | Answer |
|---|---|---|---|---|
| S1 | p. 4: "for every weight the axis and the diagonal still differ at order $h^4$" | **confirmed** | `01:174–175`. Prop. 3.4 gives $\ge ch^2$ for $\beta \ne 1/3$. At $\beta = 1/5$ the sixth moment is $(x^2+y^2)^3$ (checked). | **Accept** (batch 1). |
| S2 | p. 3: the full scheme's inverse is $B^{-1}(B - t^2\Delta_9)$, not the stencil | **confirmed** | `01:94–95`. | **Accept** (batch 1). |
| S3 | Prop. 3.17 is not an instance of Def. 2.10 | **confirmed** | See "Found while checking". | **Decision D3.** |
| S4 | "Sharp" in Table 5 needs $\gamma = 1$ | **confirmed** | Necessity is proved at $\gamma = 1$ (`03:1007`). | **Accept** (batch 1). |
| S5 | "Exact in sense (2)" used for the refitted-range axis products | **confirmed** | Def. 2.20(2) requires $(D_qw)^{*n}$; the subsample of the frame marginal has ratio $a^q \ne a$. Misused at `03:1295–1297`, `04:447–448`, `06:105–107` (and BP prose `06-helmholtz.tex:1544–1550`). Prop. 3.19(4) itself is right. | **Accept** (batch 1, and the blueprint prose in batch 2): "proportional to a product of line members", a class named locally. |
| S6 | The nine-point family's sense (2) can be settled | **confirmed**; the argument is sound | $\Phi_9 = 2(1-c) + (2+c)g/3$ (checked), the transverse slices, and Step 3 of the proof of 3.19 carry over. Listed as unsettled at `03:1298–1299`, `06:103–107, 149–151`, BP `06-helmholtz.tex:1548–1550`. | **Accept** (batch 2): a clause of `prop:helmholtz-subsampling` with Lean, a strengthening. |
| S7 | The other checks of §§ 3.1–3.4 (3.4–3.6, 3.8–3.12, 3.13–3.16, 3.19, 3.20–3.21) | confirmed sound | The walk sums reproduce exactly ($K = 6$ and $K = 30$). | **No change.** |

### Section 4 (report § 3, second half)

| Id | Finding | Verdict | What was found | Answer |
|---|---|---|---|---|
| C1 | Prop. 4.4(1) "at every point" | partly: ill-posed, not false | See the Summary. The proof says "for every x" (`04:380–381`). `lem:affine-jet` already has the right wording (`05-jet:86–87`). | **Decision D1** (a shared statement worded wrongly). |
| C2 | p. 44 calls the lattice frame the case $A = hI$ of 4.4(1) | **confirmed** | `04:441`. 4.4(1) has absolutely continuous factors; the lattice frame's are atomic. | **Accept** (batch 1): "its lattice analogue". |
| C3 | p. 41: which range a row solve matches | **confirmed** | `04:178–181`; the row solve of range $s$ is $\lambda_t$ with $s = t_h$ (`02:462–466`). | **Accept** (batch 1). |
| C4 | The derivative estimates on p. 52, and the Poisson summation in Def. 4.10 | **confirmed** | `04:1014–1016, 1027–1028` (BP 1198, 1210): "$m^\gamma \le m$" bounds values only. Def. 4.10 (`04:1116`, BP 1414) gives no justification. | **Accept** (batch 2): two sentences in the proof of 4.9 and one in Def. 4.10, in the blueprint. |
| C5 | The TV coefficient's "the prediction applies to the nearest member too" | partly | `04:770–771` needs localization of the minimizing range; the rest is labelled a prediction. | **Accept** (batch 1): mark it as part of the heuristic; report the same-range slope beside the fitted one (`STENCIL.md` has the column). |
| C6 | Lemma 4.12 is an upper bound, not the order | **confirmed** | `04:1268–1270` says "of order $\rho^4$". At $n = 3$ the paths stay away from $2\pi\ZZ^2$, giving $\rho^6$. | **Accept** (batch 1): "at most of order $\rho^4$". |
| C7 | The fixed-tolerance threshold $N = R + o(R)$ is false | **confirmed** | Open problem 2 (`06:164–168`), `04:1656–1658` ("the ratio tends to $e$ …"), BP prose 1994–1996. By 4.13(1) and Landau's bound $\lvert J_n\rvert \le 0.675\,n^{-1/3}$, $N_{\min}(R) = o(R)$ at any fixed tolerance. The measured 16, 34, 92 are right; the asymptotics start near $N \approx \varepsilon^{-3}$. | **Decision D2.** |
| C8 | The ring band is the inscribed Nyquist disc | **confirmed** | `04:1706`; the counts 12–442 and 970 are for the disc. The square needs $R = \sqrt2\pi v/h$. | **Accept** (batch 1): say "inscribed disc". |
| C9 | The other checks of § 4 (Thm. 4.1's proof, Lemmas 4.2–4.3, 4.6–4.8, 4.9, $\xi_q$, 4.11's proof, 4.13–4.15) | confirmed sound | | **No change.** |

### Section 5 and the Hessian of § 6 (report § 3, last part)

| Id | Finding | Verdict | What was found | Answer |
|---|---|---|---|---|
| J1 | p. 77: "the grid has no twin of Prop. 5.2(4) for the input" | **confirmed false** | `05:792`. The half-sample mixed multiplier $-v_iv_j/(h^2+t^2\lvert v\rvert^2)$ has opposite one-sided limits across a Nyquist face, so no summable kernel; the sentence's argument covers finite differences only. | **Accept** (batch 1). |
| J2 | pp. 3, 66: "the mixed differences need a square root" | **confirmed false** | `01:145–147`, `05:50–51`. The central mixed difference has a bounded readout. § 7 and `05:531–533` say it right. | **Accept** (batch 1). |
| J3 | p. 67: Riesz uniqueness under rotations | **confirmed false in $d = 2$** | `05:162–166`. $(-R_2, R_1)$ also turns with the image; reflections are needed. | **Accept** (batch 1). |
| J4 | p. 71: "the gradient needs the finer level itself" | **confirmed false as worded** | `05:437–438`. The difference determines $u_0$, but not by a bounded operator. | **Accept** (batch 1). |
| J5 | Burt and Adelson's band is $g_k - \mathrm{EXPAND}(g_{k+1})$, not the same-grid difference | **confirmed** | pp. 3 and 65 (`01:141–142`, `05:16–20`) call it "already stored" and "the Laplacian pyramid of Burt and Adelson". | **Accept** (batch 1). |
| J6 | The constant of Prop. 5.4(5) is settled: $\limsup \lvert m s_m\rvert \ge 2/(\pi h)$ for every real square-summable root carried by the axis | **confirmed**; the proof sketch checked step by step | "Only the constant is left open" (`05:602–603`, BP `08-jet.tex:1032`); open problem 3 (`06:170–176`). | **Accept** (batch 2): sharpen 5.4(5) to $2/(\pi h)$, a strengthening, with its proof; Lean if within reach (decision D4 if not). |
| J7 | The Nyquist convention for the mixed entry on even arrays | **confirmed**: the code zeroes those lines, the paper does not say so | `scripts/image_experiments.py:276–292`. Tables 11–12 are unaffected (band-limited input). | **Accept** (batch 1): state the convention in § 6 and Figure 10's caption, and report the Nyquist-line energy of $h_{12}$ on the facade (a script). |
| J8 | White noise and the corner: cutoff, spectral sum | partly | The numbers reproduce exactly; the paper says only "frequencies cut off at the grid". | **Accept** (batch 1). |
| J9 | "The Hessian" in Sobolev regularity: one entry can be smoother | optional | `05:451`, `06:122–127`. | **Accept** (batch 1): "the Hessian tensor". |

### The numerical examples (report § 4)

| Id | Finding | Verdict | Answer |
|---|---|---|---|
| N1 | Print the two "0.0000" alias fractions in scientific notation | **confirmed** (`03:1481`) | **Accept** (batch 1, `reproduce.py`). |
| N2 | The TV slope fit: sizes, fit rule, the same-range slope | partly (`04:771–773`) | **Accept** (batch 1). |
| N3 | Define the origin convention of $S_1$ before its first use | partly | **Accept** (batch 1): Table 3's caption. |
| N4 | The line grid of $2^{15}+1$ sites "halved": an odd cyclic group does not halve | **confirmed**: the script uses a centred zero-padded window, not a cycle, against § 7's "every measurement is on periodic arrays" | **Accept** (batch 1). |
| N5 | Table 4's factor "about 330" | **confirmed**: it is 324.7 | **Accept** (batch 1): "about 325". |
| N6 | The plateau integrand is not printed | **confirmed**: `scripts/stencil_pyramid_levels.py:216–239` | **Accept** (batch 1): print $H(x)$, and add one window refinement. |
| N7 | Ring counts as "least $N$ passing the sample test"; one finer grid | partly | **Accept** (batch 1): the wording; the refinement if cheap. |
| N8 | The whole-pyramid factor $q^2/(q^2-1)$ needs its assumptions | **confirmed** (`04:15–17`) | **Accept** (batch 1). |
| N9 | Sparse timing: threads, build, ordering | partly; the split is printed | **Accept** (batch 1): one sentence. |
| N10 | Photograph provenance: hashes and source URLs | **confirmed** missing from the paper; `scripts/data/images.json` has the URLs | **Accept** (batch 1): a short table in Appendix A or the declarations. |
| N11 | "Does not approach … as $\rho$ falls" (`05b:21, 145`) | **confirmed** | **Accept** (batch 1): "did not fall over the ratios measured". |
| N12 | Zone plate: "alias nothing" (`05b:186`) | **confirmed** | **Accept** (batch 1): measure the out-of-band energy, or "negligibly, by the local-frequency argument". |
| N13 | p. 82: "does not give $\rho_0$" | **confirmed false**: the proof gives $\rho_0 \approx 0.049$ at $q = 2$ | **Accept** (batch 1): the conclusion stands, the reason changes. |
| N14 | "No boundary enters": a nonperiodic image wraps | wording | **Accept** (batch 1). |
| N15 | Contrast-normalized photo errors; a range-matched frame comparison | suggestions | **Decline** for this round: optional; noted. |

### Prior work (report § 6)

| Id | Finding | Verdict | Answer |
|---|---|---|---|
| P1 | Resolvent filtering then restriction: Shuman, Faraji and Vandergheynst (2016), Avena et al. (2020) | unverified: not held; queued in "To Acquire" | **Batch 3**, once the copies are held. |
| P2 | Lindeberg's 1991 thesis proves the isotropy of 1/3 | unverified: not held, queued. The 1990 paper (p. 246) calls 1/3 the "most" isotropic choice, without proof, and points to the thesis, so the paper's wording is accurate for 1990 | **Batch 3.** |
| P3 | Patra and Karttunen (2006); Maxwell (1860); Trefethen and Weideman (2014) | not held, queued | **Batch 3.** |
| P4 | Unser, Aldroubi and Eden (1993), the $L^2$ spline pyramid | confirmed by the held copy | **Batch 3**: cite it among the pyramids. |
| P5 | "Weicker" in `radmoser2000scale` | **confirmed** (`references.bib:299`) | **Accept** (batch 1). |
| P6 | AOS and LOD differ from the unsplit resolvent; multigrid's complexity | wording | **Batch 3.** |

### Exposition (report § 7)

| Id | Finding | Verdict | Answer |
|---|---|---|---|
| E1 | [12, Prop. 3.22] (p. 1) and [12, Prop. 6.8] (p. 24) are not in § 2.7's list | **confirmed** | **Accept** (batch 1): add both. |
| E2 | S.40's octave normalization for $q$-Cin first appears on p. 59 | **confirmed** | **Accept** (batch 1): the formula in § 2.7. |
| E3 | The cone on p. 3 needs "of the normalized dilation-covariant exponents" | **confirmed** | **Accept** (batch 1). |
| E4 | Introduce $A_n$, $C_n$, $S_n$ and the four references early | partly | **Accept** (batch 1): a short paragraph in § 4.4's lead or § 2.1. |
| E5 | Move long proofs to a supplement; consolidate road maps | editorial | **Decline**, as round 1 declined the moves (B8), the paper having no page limit. |

## Decisions for the author

- **D1. Proposition 4.4(1).** The proposal: the shared statement and its proof say "at every point
  at which either side converges absolutely, and then both do", as `lem:affine-jet` does, and the
  node's status line notes that the Lean identity is read under the Bochner convention. § 1.1 says
  the same in one sentence. The alternative is "almost everywhere", which is weaker than what is
  true.
- **D2. The ring threshold.** The answer to open problem 2 is no: at a fixed tolerance $N_{\min}(R)
  = o(R)$. The proof needs Landau's bound on $J_n$, which Mathlib does not have. The proposal: a
  numbered proposition after 4.14 with its printed proof, Landau cited from a held copy, not
  formalized, and listed in § 1.1 as proved on paper. Open problem 2 becomes the regime $\varepsilon
  \to 0$ with $R$, and the "tends to $e$" sentence goes. The alternative, Lean with Landau as a new
  axiom, adds a cited fact to the trust base, so it is listed as an alternative only.
- **D3. Proposition 3.17.** The proposal: state the cascade on the index set $\{0\} \cup
  [h/\sqrt8, \infty)$, with identity increments from 0, as a cascade in the sense of Def. 2.10
  restricted to that set, with a Lean declaration; and "at and above" in its title. The alternative
  is to drop "exact cascade" and state composition and positivity apart, which is what the Lean
  proves now.
- **D4. Proposition 5.4(5) sharpened to $2/(\pi h)$.** A strengthening, so it is made. The decision
  is only if its Lean (a bounded-variation argument on the circle) turns out beyond reach: then the
  proposal is to print the sharp constant as a clause proved on paper, listed in § 1.1, and keep the
  checked weaker clause.
- **D5. A grid analogue of Theorem 4.1.** The check sketched one for the five-point stencil (the
  Newton polygon of the symbol is the unit diamond, and its only splitting has no centre monomial).
  The proposal is not to add it this round: H6's wording fix answers the report, and the grid
  theorem would be a new result. The alternative is a new statement in batch 2.
- **D6. How a reviewer reaches the code before the release.** The report could not reach the
  export, which does not exist until the release. The proposal: the declarations say the export
  "will be deposited" at the release, and a later round attaches a source archive of the frozen tag
  (`git archive computation-review-r3`) with the build and axiom-report commands. The alternative is
  a private review link.

**D1–D6 settled (2026-11-28): all as proposed.**

## Batches

- **Batch 0** (shared statements worded wrongly): D1, and D3 as the author decides.
- **Batch 1** (paper prose, captions, scripts for the printed numbers): H1–H7, T1–T3, S1, S2, S4,
  S5 (paper side), C2, C3, C5, C6, C8, J1–J5, J7–J9, N1–N14, P5, E1–E4.
- **Batch 2** (blueprint and Lean): S6 (the nine-point sense-(2) clause), J6 (5.4(5) sharpened),
  C4 (three sentences of proof), C7 with D2 (the ring proposition, and the blueprint prose), S5's
  blueprint prose, D3's Lean.
- **Batch 3** (prior work): P1–P4 and P6, once the librarian holds the copies. Six are queued in
  "To Acquire": `lindeberg1991discrete`, `shuman2016multiscale`, `avena2020intertwining`,
  `patra2006stencils`, `maxwell1860illustrations`, `trefethen2014exponentially`.

**The batches' state (2026-11-28): done**, except where said.
- **Batch 0.**
  - **D1:** `prop:separable-frame`(1) reads "at every point at which either side converges
    absolutely, and then both do". A new Lean declaration, `convd_push_integrable_iff`, gives the
    "both or neither". The status line and § 1.1 say how the Bochner convention enters.
  - **D3:** `prop:full-mehrstellen-cascade` is a cascade on $I = \{0\} \cup [h/\sqrt8, \infty)$, with
    the conditions of Def. 2.10 read on $I$ ("at and above the threshold"), and
    `full_mehrstellen_cascade_on` checks it.
- **Batch 1.** Every accepted row is done.
  - **The cost of the Nyquist convention (J7)** is measured by
    `records/pyramids/check-nyquist-mixed.py`: at most $0.05\%$ of the mixed entry's energy.
  - **Appendix A** gains a statement-to-declaration table, generated by
    `scripts/paper_b_declarations_table.py`, the photographs' sources and hashes, and the
    `#print axioms` lines of Props. 3.1, 3.21 and 3.19(5).
  - **The same-range TV slope** is about $0.083$, from `STENCIL.md`'s rounded table.
  - **Not done:** N15 (a range-matched frame comparison, contrast-normalized errors) was declined;
    N7's finer-grid refinement of the ring counts was not run; and C5's same-range slope is from the
    rounded table, not a rerun.
- **Batch 2.**
  - **S6:** clause (5) of Prop. 3.19, with `subsampling_nine_point_not_exact`: the nine-point family
    is not exact in sense (2) at any index in the plane.
  - **J6 / D4:** a new statement, Prop. 5.5 (`prop:grid-jet-sharp`), gives the constant
    $2/(\pi h)$. It is proved on paper; its Lean was priced at 1,300–1,800 lines.
  - **C7 / D2:** a new statement, Prop. 4.15 (`prop:ring-threshold`), proved on paper with Landau's
    bound. At a fixed tolerance the least sufficient $N$ is $O(R^{3/4})$ and unbounded.
  - **C4:** the derivative estimates of the proof of Prop. 4.9 and the Poisson summation in
    Def. 4.10 are justified.
  - **S5:** the blueprint's prose is fixed.
  - **Found while proving:** a blueprint sentence said the ring's error decays uniformly like
    $N^{-1/3}$. Only its leading term does; at a fixed $N$ the error comes close to 1 at large $z$.
    The sentence is fixed, and the paper already restricted it to the leading term.
  - **Optional item 8** (the principle "exactly when $\mathcal N \supseteq \mathcal N_8$" as a
    clause) was skipped. The paper's prose states it from Prop. 3.8.
- **Batch 3.**
  - **Credited:** Lindeberg's thesis and Patra and Karttunen for Prop. 3.4's uniqueness, with what
    the proposition adds; Shuman, Faraji and Vandergheynst and Avena et al. for resolvent steps
    between resolutions on graphs; Unser, Aldroubi and Eden for the spline pyramid; Maxwell for
    Lemma 4.2; Trefethen and Weideman for the ring's convergence.
  - **The novelty claim** is narrowed to the uniform-in-level comparison with the continuum family.
  - **The held copies of Maxwell and Shuman** are an anthology reprint and the accepted manuscript.
    They are cited without page numbers (Prop. IV; eq. (17)).

After the batches, a new freeze (`computation-review-r3`), with part B run on it.
