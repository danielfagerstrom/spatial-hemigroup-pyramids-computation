# Response plan: external review round 1 of the computation paper

*The input is round 1 of `PROCESS.md` § 9, against the build frozen at the tag
`computation-review-r1` (90 pp.). The author ran both parts in Gemini Argon 4 on 2026-11-28: part A
(content, a referee report) at its Medium setting, `reviews-computation/review-A-r1-gemini-argon4-medium.md`,
and part B (presentation) at High, `reviews-computation/review-B-r1-gemini-argon4-high.md`.*

*Every finding was checked against the text at the tag, the blueprint and the Lean before it was
sorted. Three agents that did not write the text did the checking: opus for part A's mathematics,
sonnet for part A's wording and for part B. The session spot-checked their claims that change a
verdict. Locations are `file.tex:line` in `paper-b/` at the tag, and pages are the build's.*

## Summary

Part A recommends minor revision. It finds no false statement and no gap in a printed proof, and it
finds § 1.1 exemplary. Part B ranks twenty presentation changes. Seven of them repeat decisions the
author took on the theory paper's reviews.

One error was found while checking, and the review did not raise it. **§ 1.1 states the exception of
Proposition 4.4(1) backwards** (batch 0, below).

Two of part A's reasons are wrong although their conclusions hold:
- The exactness of the frame pyramid at every index is not "an immediate corollary of
  Proposition 2.22(2)". A tensor product of two resolvent masks is not a resolvent mask: its
  inverse transform has the cross term $+p^2\widehat\sigma_1\widehat\sigma_2$ off the axes.
- The "caveat" on the alias paragraph after Proposition 4.11 misreads the grids. The alias
  frequencies are in the variable of the grid before decimation, so only a reduction mod $2\pi$ is
  needed.

Two of part B's descriptions are wrong:
- Table 8 and Table 10 do not measure the same distance (B11).
- "Corners" is not used on p. 3 (B13).

## Found while checking

- **§ 1.1 has Proposition 4.4(1) backwards** (`01-introduction.tex:262–263`). It says the frame
  identity is checked almost everywhere and printed at every point. The node's tag includes
  `convd_push_eq_dilFun` (blueprint `07-computation.tex:411–413`, added at the fidelity review,
  R36), which proves the frame identity at every point. What Lean checks only almost everywhere is
  the second part of clause (1), the composition of one-dimensional convolutions
  (`convd_prodLaw_ae`). The print states it without a qualifier (`04-computation.tex:334–335`),
  while its own proof says "almost everywhere" (`:391–394`). § 1.1 owns the trust base, so this
  is fixed first (batch 0). It is also part A's R4.

## Part A: the referee report

| Item | Finding | Verdict | What was found | Answer |
|---|---|---|---|---|
| R1, A§2 | "Continuum level" in the headlines of Prop. 4.11 can be read as the knot kernel from scale 0; $\rho \le \rho_0$ not said | partly | The abstract (`00-abstract.tex:16–18`), the Contributions (`01-introduction.tex:113–116`) and § 7 (`06-discussion.tex:72–76`) already say "the same octave steps applied to the input", and each says "a fine grid" or "small $\rho$". The bare phrase is in three places: `01-introduction.tex:152`, `06-discussion.tex:149–150` (§ 7.1, the one that names Prop. 4.11) and `05b-images.tex:27`. | **Accept** (batch 1): those three say "the same $n$ octave steps applied to the input on the continuum". |
| R2, A§7.A | Props. 6.9(1) and 6.15(2) of the theory paper are used unrestated | partly | Both are used in prose only, in no numbered statement's proof (`03-helmholtz.tex:91, 1331`; `04-computation.tex:453`), and no node of chapters 6–8 `\uses` them. The record formula is already displayed at `04-computation.tex:450–453`. § 2.6 gives 6.9 in prose, in its form on $\nu_w$ only (`02-theory.tex:745–747`), and § 3.3 then argues a moment of $w$. Restating 6.15 as a node would bring in two definitions this paper lacks. | **Accept in part** (batch 1, `02-theory.tmpl`): the moment-of-$w$ form of the criterion in the § 2.6 prose, and the record formula as one displayed line in the § 2.7 item. With R3's lemma the § 3.3 bullet no longer needs 6.9. **Decline**: 6.15 as a restated node. |
| R3, A§3.B.1 | Promote the § 3.3 prose on the frame pyramid's exactness at every $\gamma$ to a numbered statement | **confirmed**; reason wrong | The prose (`03-helmholtz.tex:1327–1335`) is right, through 6.9(1)(c). The referee's corollary of 2.22(2) is false (Summary). The Lévy measure $\nu_1\otimes\delta_0 + \delta_0\otimes\nu_2$ is right, but it makes the product compound Poisson, not a resolvent mask. This item was already open in `notes/HANDOFF.md`. | **Accept** (batch 2): a lemma, "if $(\mu_{s,t})$ carries $(w, q)$, then $(\mu_{s,t}^{*\gamma})$ carries $(w^{*\gamma}, q)$", proved in three lines from Def. 2.18, with the frame pyramid of index $\gamma$ as its corollary from Prop. 2.21(3). It needs a Lean declaration, on the route of `exact_of_symData_moment`. It renumbers § 3 from the lemma on. The blueprint's parallel prose (`06-helmholtz.tex:1563`) follows. |
| R4, A§3.A.2 | Prop. 4.4(1): add "almost everywhere" to the composition clause | **confirmed** | See "Found while checking". | **Accept** (batch 0): "almost everywhere" on the composition, in the blueprint node, re-transcribed. § 1.1 then has no exception to state for 4.4(1), and its sentence goes. Optional: the first conjunct of `separable_frame_matern` stated at every point. |
| R5, A§3.B.2 | Say why the alias sum is $O(\rho^4)$ from level 2 on, or make it a clause of Prop. 4.11 | partly | The claim holds (`04-computation.tex:1255–1261`). Three reasons are missing. Each alias frequency reduced mod $2\pi$ has norm at least $\pi/q$ (as in Lemma 4.7(1), `:619–623`), so $\mathcal C_{n-1} \le q^4\rho^2/\pi^2$ there. The bound needs $\rho \le \rho_0$. It holds from $n = 2$ on, as $a_1$ is only $O(\rho^2)$. A clause would have to be phrased through $A_n$ and needs a Lean extension of `transfer_uniformly_close`. This item was already open in `notes/HANDOFF.md`. | **Accept** (batch 1): the three reasons in the prose paragraph, with the bound $\lvert a_n\rvert \le (q^2-1)\tfrac{3q^2}{8}(q^4/\pi^2 + L)\rho^4$. **Decline**: the clause, for the Lean cost. |
| R6, A§2 | Prop. 5.4(5)'s decay bound is for roots carried by the axis; say so on pp. 71 and 84 | partly | The bullet on p. 71 already says it (`05-jet.tex:540–541`), and so does Open Problem 3. The p. 84 sentence is the end of § 6.4, not § 7. It says "no real root … is much more local" by 5.4(3)–(5) (`05b-images.tex:475–477`), which runs clause (3), on summable roots, into clause (5). | **Accept** (batch 1): that sentence says that no real root is summable, and none that is square-summable and carried by its axis decays faster than $1/\lvert m\rvert$. |
| A§2 | The abstract omits the $O(\rho^2)$ uniform order at $\gamma = 1$ | no | Neither the abstract nor the Contributions state Props. 3.5–3.6. The orders are only in § 7 (`06-discussion.tex:41–44`), where they are exact. | **No change.** |
| A§2 | Prop. 3.18's "signed" principle in the headlines | no | The headlines are accurate. Def. 3.7 makes the signed principle the ordinary one for a probability kernel, so the referee's "which implies" is confused. | **No change.** The word "signed" for $\rho > 2\sqrt2$ in § 7 (`06-discussion.tex:66–67`) is an optional precision, left out. |
| S1, A§7.C.2 | Trim Thm. 2.8 to clause (1) | partly | About 0.8 page, not 1.5. Clause (1) needs two of the four bullets ($\mathcal A_d$ and the polar profile). Clause (3) defines "record", which § 5 uses (`05-jet.tex:18, 21, 389, 421`). Thm. 2.9(2) and (4) read Theorem 2.8 in the gauge. § 2 fills whole nodes verbatim (`02-theory.tmpl:1–21`). | **Decision D3** (with B7). |
| S2, A§3.A.5 | Derive the constant $(q^2-1)/(12\pi)$ of the predicted TV slope | **confirmed** | The constant is right. It comes from the mean-zero $\cos 4\varphi$ part of the five-point quartic error. That angular multiplier has a kernel of order $\lvert x\rvert^{-2}$, and summing it over $1 \ll \lvert k\rvert \ll 1/\rho$ gives the logarithm. The radial parts give $O(\rho^2)$ with no logarithm. | **Accept** (batch 1): the derivation in four or five lines, in the prose after Prop. 4.9 (`04-computation.tex:755–762`), still marked as a computation and not a statement. |
| S3, A§4 | Separate the sparse LU's factorization from its solves in Table 6 | partly; the referee's arithmetic is wrong | `scripts/measure_costs.py:101–126` times assembly, `splu` and $\gamma$ solves together. The "second solve costs 16%" does not follow. At other sizes the step from $\gamma = 1$ to $2$ is $+3$ ns and $-364$ ns (`MEASURED.md:281–289`), within the timing's noise. | **Accept** (batch 1): time the factorization and one solve apart, about six lines of script, with `MEASURED.md` and Table 6 regenerated. |
| S4, A§7.C.1, .3 | Condense § 7's summary, and the textbook steps in the proofs of Props. 3.1, 5.2, 5.4 | partly | § 7's summary (`06-discussion.tex:4–137`, about 2 pp., not 2.5) restates the Contributions (`01-introduction.tex:65–158`) point for point. The three proofs are shared, and they follow the checked route (`WRITING.md` § 4). | § 7: **Decision D2** (with B19). Proofs: **decline**, by the rule on proofs of record and the theory paper's D4. |
| A§4 | Table 12's factors | the referee misreads | The factors are 1.7 to 3.7 (`05b-images.tex:462–465`), not 2 to 3.7. | **No change.** |
| A§7.A.3, A§7.B | Prop. S.40, and the notations $D$ and $t$ | noted only | The referee finds Thm. 4.13 readable and the warnings present. | Answered under B1. |

## Part B: the presentation review

| # | Finding | Verdict | What was found | Answer |
|---|---|---|---|---|
| 1 | One symbol for a step's range ($t$, $ct$, $s$, $r$) | partly | As described, but each switch is announced (`02-theory.tex:250`, `03-helmholtz.tex:1318`, `04-computation.tex:47–50`, `05-jet.tex:391–394`, `05b-images.tex:37`). The symbols run through shared statements ($L_r$, $\kappa_t$, $\Lambda_t$). | **Accept in part** (batch 1): one sentence in § 2.1 naming the roles of $t$, $s$ and $r$ and where each switch is. **Decline**: the renames, as for the theory paper (its round 1, D3). |
| 2 | Move § 1.1 to an appendix | partly | § 1.1 is pp. 4–6. `WRITING.md` § 4 keeps the statement of the trust base in § 1.1 and lets the inventory move: the nine-line `#print axioms` block and the package versions (`01-introduction.tex:281–290`). | **Decision D4.** |
| 3 | Explain where the Lévy measure of a resolvent mask comes from | partly | The review's identity is right: $-\log\widehat w = \sum_k \tfrac{p^k}{k}(1 - \widehat\sigma^k)$. Prop. 2.22(1) states $\nu_w$ without it. The reason a lattice-carried measure is not isotropic is in Prop. 2.21(1)–(2). | **Accept** (batch 1, `02-theory.tmpl`): two or three sentences of prose after Prop. 2.22, with the identity. The 6.9 part is R2. |
| 4 | Bring Table 5 forward | partly | Table 5 closes § 4.4 in the source (`04-computation.tex:1359–1388`), and floats onto p. 57 after the § 4.5 heading. It holds § 4.4's measured plateaus, so it cannot sit in § 3.1. p. 31 already points to it. | **Accept in part** (batch 1): `[t]` placement so it prints in § 4.4, and a pointer from the introduction (`01-introduction.tex:148–152`). |
| 5 | Descriptive names for the senses of exact | already decided | The quotes are accurate, and there are about ten uses. | **Decline**, by the theory paper's D2 (no names, the glosses stay). |
| 6 | Positions $hn$ against indices $n$ | partly | The quotes are accurate. § 2.1 already says that a kernel on $h\mathbb Z^d$ is indexed by $\mathbb Z^d$ (`02-theory.tex:65`). Three restated statements write $K(hn)$ (`02-theory.tex:210, 728, 777`). | **Accept in part** (batch 1): one sentence in § 2.1 that $K(hn)$ and $K(n)$ name the same array. **Decline**: rewriting restated statements, which are the theory paper's text. |
| 7 | Trim Thm. 2.8 | partly | As S1. | **Decision D3.** |
| 8 | Headings for the two readings in § 4.4; proofs of 4.8, 4.9, 4.11 to an appendix | partly | The $\xi_q$ expansion (`04-computation.tex:732–760`) and the paragraph after 4.11 (`:1255–1262`) are unheaded prose. The proofs are about 690 shared lines. | **Accept** (batch 1): run-in headings on the two paragraphs. **Decline**: the move, as the theory paper declined journal-length moves (its round 2) and the paper has no page limit. |
| 9 | State the mixed Hessian multiplier in § 5.3 | partly; the review's formula is off by $h^2$ | `05-jet.tex:528–529` says no statement gives the mixed components. § 6.4 prints $-v_iv_j/(1 + s^2\lvert v\rvert^2)$ at $h = 1$ (`05b-images.tex:466–472`). In general $S_iS_j$ has multiplier $-v_iv_j/h^2$, and with the step $-v_iv_j/(h^2 + t^2\lvert v\rvert^2)$. | **Accept** (batch 1): a remark after Prop. 5.4 with the general multiplier and a pointer to § 6.4. **Decline**: a new clause. |
| 10 | One overview of the four comparators | **confirmed** | Each table names its reference, but Table 3's and Figure 4's captions do not say what $\mathcal S_n$ is, and there is no overview. | **Accept** (batch 1): a four-item list in the § 6 lead (`05b-images.tex:~30`), and $\mathcal S_n$ named in the two captions. |
| 11 | Units across the tables and figures | partly; one pairing is wrong | Figure 4's caption gives no unit, and Figure 9's right axis is $10^{-3}$ times Table 10's numbers without saying so. Table 8 and Table 10 measure different distances. The 0.27% is Table 10's $10.9\rho^2$, not Table 8's 0.249%. | **Accept in part** (batch 1): "fraction" in Figure 4's caption, and the $10^{-3}$ scaling in Figure 9's caption or axis label. |
| 12 | Prune the proofs, the 3.14(3) enclosure and the footers | partly | The footer occurs 15 times, not 14. The proofs are shared and follow the checked route. $\chi_{(2,0)}$ is used by nothing after Prop. 3.14(3): Prop. 3.18 uses $\chi_{(1,1)}$ alone (`03-helmholtz.tex:1048`). | **Decline** the footers (theory D4) and the proofs (`WRITING.md` § 4). **Decision D5**: $\chi_{(2,0)}$ and the 27-digit enclosures. |
| 13 | Gloss "Cin" on p. 3; rename and move § 4.5 | partly | "Cin" is used at `01-introduction.tex:123` with a plain gloss and defined on p. 57. "Corners" first appears at the § 4.5 heading, where it is defined. | **Accept** (batch 1): "the cosine-integral (Cin) family" at its first use. **Decline**: the move and the rename. § 4.5 closes the theory of § 4 before the costs, and the move would renumber floats for little gain. |
| 14 | $\Phi_5$ undefined; $\Phi$ against $\tilde D$ | **confirmed** | $\Phi_5$ is used at `03-helmholtz.tex:801` and never defined. $\tilde D$ is Def. 4.5's generic symbol, and $\tilde D_5$, $\tilde D_9$ appear only in the proof of Lemma 4.7. All shared. | **Accept** (batch 2): define $\Phi_5$ where $\Phi_9$ is listed (`03-helmholtz.tex:715`), and "$\tilde D = \Phi_5$ or $\Phi_9$" in Def. 4.5. |
| 15 | Table 2's $\alpha_5$ against Figure 3's $\alpha_4$; Table 1 at $\rho = 1$; the matching $a = e^{-\rho}$ | partly | The mismatch is real and disclosed in the caption (`03-helmholtz.tex:1430`). Table 1's caption says the $\rho = 1$ values are in the text. The matching is explained at `:1346–1351`; only its effect on Table 2 is not. | **Accept** (batch 1): Figure 3 drawn with $\alpha_5$ (`scripts/make_figure.py:27, 40–41`), and one sentence on the 4% range shift at $\rho = 1$. **Decline**: the extra columns. |
| 16 | Table 6's mixed units and sizes | partly | The caption already states both. | **Accept** (batch 1): the unit and "$n_{\mathrm{px}} = 256$" in the column header, with S3's new rows. |
| 17 | Gloss the theory paper's terms | mostly done | Stratum, the gauge, knots and the ladder are glossed (`02-theory.tex:128–187`), and the two senses of "family" are disclosed on p. 11. "Rungs" is glossed once and used twice more. | **Accept in part** (batch 1): "octave steps" for "rungs" at `02-theory.tex:365, 392` if they are prose, and "(a family covariant under $q$)" after "stratum 2" at `02-theory.tex:356` and `06-discussion.tex:10`. |
| 18 | Citations inside Prop. 4.4; $\mathrm{PD}(d)$ and $D_Af$ | partly | Five citations in the statement, not six. $\mathrm{PD}(d)$ is never defined. $D_A$ on densities is defined at each use but not announced. | **Accept in part** (batch 1): one clause in § 2.1 defining $\mathrm{PD}(d)$ and $D_Af$. **Decline**: moving the citations out of a shared statement, which cites by the rule on borrowed facts. |
| 19 | Open § 7 with a recipe for the implementer | partly; one claim is unsupported | `06-discussion.tex:17–120` is a dense summary. The recommendations exist in it. The review's "typically $\rho \in [0.25, 0.5]$" is not a claim of the paper. | **Decision D2** (with S4). |
| 20 | Shorten the abstract; $\sqrt{-1}$; $\rho(\omega)$ | partly | The abstract is about 297 words, over the template's 250 (`00-abstract.tex:1`). It does not end with Lean details. $\sqrt{-1}$ is unannounced (`05-jet.tex:150` on, and `04-computation.tex:1161–1163`). $\rho(\omega)$ is in the shared proof of Prop. 5.2(4). | **Accept** (batch 1): the abstract cut to 250 words, with "relabelling" and "carried by a lattice" said plainly, and one sentence at the head of § 5 on $\sqrt{-1}$. **Accept** (batch 2): $\rho(\omega)$ renamed $m(\omega)$. |

## Decisions for the author

- **D1. The order of the work.** The proposal:
  - batch 0 first (§ 1.1 and Prop. 4.4(1));
  - batch 1 next, paper-side prose, captions and two scripts, with the summaries (R1, R6) first;
  - batch 2, the blueprint and the Lean, in one session;
  - then a blind register review of the new prose, and the freeze `computation-review-r2`.

  **Settled (2026-11-28): as proposed.** D2–D5 are still the author's; batch 1 went ahead without
  D2 and D4.
- **D2. § 7's summary (A S4, B19).** It runs about 2 pages and restates the Contributions point for
  point. The proposal: replace `06-discussion.tex:17–120` with a short recipe for the implementer,
  three to five bullets checked against their statements, and keep the literature paragraph,
  § 7.1 and § 7.2. That saves about 1.5 pages. The alternative is to leave it.
- **D3. Theorem 2.8 (A S1, B7).** The trim would drop clauses (2), (4) and (5) and the bullets on
  Pólya frequency densities and the dilogarithm. Clause (1), the two bullets it needs, and clause
  (3)'s definition of a record stay. That saves about 0.6 page, and it needs a clause filter in
  `scripts/paper_b_fill_theory.py`, with Thm. 2.9's references to the theorem checked. The
  alternative is to keep the theorem whole, as the lead sentence now says it is restated.
- **D4. § 1.1's inventory (B2).** The proposal: move the nine-line `#print axioms` block and the
  package versions to a short verification appendix, which `WRITING.md` § 4 allows, and keep
  everything else in § 1.1. The theory paper kept its § 1.1 whole, with an appendix for the
  inventory.
- **D5. Prop. 3.14(3) (B12).** $\chi_{(2,0)}$ is proved and used by nothing, and the two
  enclosures print 27-digit rationals. Dropping $\chi_{(2,0)}$ weakens a machine-checked
  statement, so it is the author's call. The proposal is to keep both, as the enclosures are the
  checked computation.

**D2–D5 settled (2026-11-28): all as proposed.** § 7's summary becomes a recipe (D2), Theorem 2.8
is trimmed (D3), § 1.1's inventory moves to an appendix (D4), and Prop. 3.14(3) keeps
$\chi_{(2,0)}$ and its enclosures (D5). D2, D3 and D4 are done with batch 2, as they come after
batch 1.

## Batches

- **Batch 0** (a shared statement and § 1.1): "almost everywhere" on the composition clause of
  `prop:separable-frame`(1), in the blueprint and re-transcribed, and § 1.1's sentence on 4.4(1)
  removed.
- **Batch 1** (paper prose, captions, `02-theory.tmpl`, two scripts):
  - the summaries: R1, R6;
  - part A: R2 (the criterion and the record formula), R5, S2, S3;
  - part B: 1, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20 (abstract, $\sqrt{-1}$);
  - D2 and D4 if the author agrees;
  - then `linkage check`, the 63 script tests and `MEASURED.md` regenerated.

  **Batches 0 and 1's state (2026-11-28): done**, except D2 and D4, which wait for the author.
  - **Batch 0:** clause (1) of `prop:separable-frame` says "at every point" for the frame identity
    and "almost everywhere" for the composition, in the blueprint and the paper, and § 1.1 drops
    the exception, in its list and in its summary sentence.
  - **S3:** `scripts/measure_costs.py` has `sparse_split_table`, run by
    `reproduce.py --only sparse-split` into a new table of `MEASURED.md`, so the other timing
    tables keep their cells. In that run at $n_{\mathrm{px}} = 512$ a whole level of index 1 took
    about 65,000 ns per sample, the assembly and factorization about 61,000 and one solve about
    490. A second solve adds under 1%, and in that run index 2 came out faster than index 1, so
    the reviewer's 16% was the timings' spread.
  - **Checked after drafting** by a blind register review (opus) and a mathematical check of the
    new prose (opus). Their fixes are in: the abstract had dropped "every scale" and "continuous
    in scale"; the alias paragraph reduces $\theta_r$ into $\Pi$ before bounding
    $\mathcal{C}_{n-1}$, which is not periodic; the logarithm identity holds for $|z| \le 1$; the
    record formula's transfer is in $\omega$.
  - **R5 moves to batch 2.** With its reasons written out, the paragraph after Prop. 4.11 reads
    as a proof, and `WRITING.md` § 3 makes such a remark a proposition with a proof. The
    paragraph stays until batch 2 states it as a clause or a lemma, with Lean.
  - **B15:** Figure 3 is redrawn with $\alpha_5$ (`scripts/make_figure.py`). The range-matching
    sentence gives the shift at $\rho = 0.5$, $1$ and $1.7$, and says where it matters.
  - **B4:** Table 5 is placed `[!ht]` and prints before the § 4.5 heading.
  - **B20:** the abstract is 249 words. To fit, it drops the sentence on separability, which the
    introduction keeps.
  - **Found while building:** one overfull box of 5.6 pt in the restated statement
    `prop:recursion-helmholtz` (§ 2), present at the tag too. The reviews README had said the
    build had none, and it is corrected. The box is in blueprint text, so it goes to batch 2.
- **Batch 2** (blueprint and Lean):
  - R3: the power lemma for exact grid pyramids and its frame corollary, with a Lean declaration;
  - B14: $\Phi_5$ and $\tilde D$;
  - B20: $\rho(\omega)$ renamed;
  - D3 and D5 if the author changes them;
  - the overfull box in `prop:recursion-helmholtz`, found while building batch 1;
  - R5: the alias sum $a_n = O(\rho^4)$ from level 2 on as a clause of
    `prop:transfer-uniformly-close` or a lemma, with a Lean extension of `transfer_uniformly_close`;
  - `prop:matern-hessian` writes $e^{i\langle\omega,x\rangle}$ where $i$ indexes an axis, against
    § 5's $\sqrt{-1}$.

  **Batch 2's state (2026-11-28): done**, with D2, D3 and D4, as the author settled them.
  - **R3:** `lem:exact-ladder-powers` (Lemma 3.20) and `prop:frame-pyramid-index` (Prop. 3.21),
    in Lean (`Formalization/Pyramids/Price/PowerLadder.lean`). The lemma prints Lean's three
    axioms, and the proposition prints in addition the four interface axioms of A39 and A41, which
    it reads through the theory paper's Prop. 2.21(3). § 3.3's bullet cites Prop. 3.21. The
    referee's route through Prop. 2.22(2) is not used. § 3 is renumbered from Lemma 3.20 on.
  - **B14:** $\Phi_5$ is defined in Prop. 3.14 beside $\Phi_9$, and Def. 4.5 and the proof of
    Lemma 4.7 write $\Phi_5$, $\Phi_9$ for $\tilde D_5$, $\tilde D_9$.
  - **B20:** $\rho(\omega)$ is $m(\omega)$ in the proof of Prop. 5.2(4), and the paper's pin is
    re-read and moved.
  - **The imaginary unit:** `prop:matern-hessian` writes $e^{\sqrt{-1}\langle\omega,x\rangle}$.
  - **R5:** `lem:alias-sum-levels` (Lemma 4.12), in Lean
    (`Formalization/Pyramids/Computation/TransferAlias.lean`, on Lean's three axioms). For
    $\rho \le \rho_0$, $n \ge 2$ and $\Theta \in \Pi$ it gives
    $|a_n| \le (q^2-1)\tfrac{3q^2}{8}(q^4/\pi^2 + C)\rho^4$, with $C$, $\rho_0$ any constants of the
    first bound of Prop. 4.11. A lower bound $a_1 \ge (q^2-1)\rho^2/(\rho^2+8)$ is new, and it
    backs "$a_1$ is only of order $\rho^2$". The Lean cost turned out small, so R5's "Decline: the
    clause" above is superseded.
  - **The overfull box:** a group with `\emergencystretch` around the node in `02-theory.tmpl`.
    The shared text is unchanged, and the build has no overfull box.
  - **D2:** § 7's summary is a recipe of six items, each checked against the statements it cites.
    The literature paragraph, § 7.1 and § 7.2 stay.
  - **D3:** § 2 restates clause (1) of Theorem 2.8 only, under a pinned marker.
    `scripts/paper_b_fill_theory.py` takes `%%NODE <label>@<sha12> ITEMS 1%%`. The two bullets on
    Pólya frequency densities and the dilogarithm go, and "record" is defined in prose.
  - **D4:** Appendix A (`paper-b/appendix-verification.tex`) holds the versions, the commits and
    the `#print axioms` block, in its own trust-base region. § 1.1 keeps every statement of the
    trust base, and it lists Lemmas 3.20 and 4.12 and Prop. 3.21.
  - **Checked after drafting:**
    - **The method:** a check of every summary sentence against its statement (opus), then a
      blind register review (opus).
    - **The check found:** hypotheses dropped (integer $\gamma$, the class of stencils, $q = 2$
      and index 1, $\ell^2$, even $N$), "applied to the input" for a bound on the transfer,
      "cheapest" without "for the discrete Helmholtz cascade", and three incomplete citations.
    - **The review found:**
      - the selection of § 7's opening missing "isotropic";
      - a question the recipe did not answer;
      - one item that held three topics;
      - a duplicate sentence;
      - § 2's lead, which described the restatement, not the theorem.
    - All of these are fixed.
    - **Left, as older text:** § 2's $a$ against $a_0$ and $k$ against $k_d$, the uncited
      packages and the mixed names for Lean's axioms in § 1.1, and one repeated fact after Theorem
      2.8.
  - **Found while building:** `tectonic` stops at six passes with "TeX rerun seems needed", as
    `main.bbl` keeps changing. `main` does the same, so it predates this batch.

After the batches, a new freeze (`computation-review-r2`), as § 9 requires for any change after a
freeze.
