# Response plan: external review round 3 of the computation paper

*The input is round 3 of `PROCESS.md` § 9, against the build frozen at the tag
`computation-review-r3` (commit `faf63ed`, 102 pp.). The author ran part A in Gemini 4 Neon at its
High setting on 2026-11-28, with the PDF and the slim source archive attached:
`reviews-computation/review-A-r3-gemini4neon-high.md`, pasted in two parts and joined. Part B has
not been run.*

*No finding needs a decision of the author's: the two strengthenings (A1, A13) are made by the
standing rule, and the one suggestion declined (A26) follows rounds 1 and 2.*

*Every finding was checked against the text at the tag and, for the numerical ones, the scripts. The
session checked them itself, as they are few and concrete. Locations are `file.tex:line` in
`paper-b/` at the tag.*

## Summary

Part A recommends minor revision. It checked every proof the paper prints on paper only:
Props. 4.9(3)–(4), 4.15 and 5.5, the certificate of 3.14(3), and the prose derivations of §§ 4.4
and 5.2. It found them correct. Every number it compared with `MEASURED.md` matches.

Its findings are small and all hold. One is mathematics in prose: a factor $r_n^{-2}$ that the
session wrote in round 2 and dropped. One is a measurement that Table 5 cites and that nothing
records. The rest concern the wording, Appendix A and the typesetting.

It also notes a strengthening. Summing Landau's bound in clause (1) of Prop. 4.15, in place of
bounding each term by its first, gives $N_\varepsilon(R) = O(R^{2/3})$ in place of $O(R^{3/4})$.

## The findings

| Id | Finding | Verdict | What was found | Answer |
|---|---|---|---|---|
| A1 | The "exactly when $\mathcal N \supseteq \mathcal N_4$ / $\mathcal N_8$" of the abstract, § 1 and Table 5 is stated by no proposition; "finite symmetric" dropped | **confirmed** | Props. 3.9–3.10 state $\mathcal N_4$ and $\mathcal N_8$ only. Round 2's prose check flagged the same, and the optional clause was skipped then. | **Accept** (batch 2): the equivalence as a clause of Props. 3.9 and 3.10, a strengthening, with Lean if within reach; "finite symmetric" in the abstract and § 1. |
| A2 | Thm. 4.1 in the abstract and the § 7 recipe without "finite" and "constant-coefficient" | **confirmed** | `00-abstract.tex:8–9`; `06-discussion.tex`, the recipe item on passes. | **Accept** (batch 1). |
| A3 | Table 5's "$\rho^2$, measured" for the full Mehrstellen subsample in TV is recorded nowhere | **confirmed** | No script output, `MEASURED.md` table or `STENCIL.md` row has the numbers; the cell came from the stencil comparison of `STENCIL.md` § 5, which states it without data. | **Accept** (batch 1): measure it with `scripts/stencil_subsampling.py` extended to the Mehrstellen kernel and report the numbers in § 4.4, or, if that is not cheap, print "not measured" and correct open problem 1. |
| A4 | The $r_n^{-2}$ factor dropped in § 5.2 | **confirmed** | `05-jet.tex`, the Sobolev paragraph: the multiplier is at most $r_n^{-2}/\lvert\omega\rvert$. Written in round 2. | **Accept** (batch 1). |
| A5 | Appendix A names Prop. 3.1's extra axioms and not Prop. 3.21's | **confirmed** | `appendix-verification.tex`, the paragraph before Table 13. | **Accept** (batch 1). |
| A6 | § 1.1's "reads those three in that sense and in no other" is confusing | partly | The sentences name the ledger entries that the trust-base check maps the two Lévy–Khintchine axioms to; they are right, but they read as if Prop. 3.1 used the classifications. | **Accept** (batch 1): say first that the declarations depend on those axioms only, then that the ledger also maps the axioms to three (five) facts the theory paper proves from them, so they are named here. |
| A7 | Table 13 in blueprint order (4.9 before 4.8), 5.2 twice; § 1.1 lists 4.12 before 4.8 | **confirmed** | `scripts/paper_b_declarations_table.py` walks the blueprint, and `prop:matern-hessian` and `-riesz` share a marker. | **Accept** (batch 1): the script walks the paper's markers in order and merges labels that share one. |
| A8 | Table 14 never referenced | **confirmed** | | **Accept** (batch 1). |
| A9 | The photographs were fetched as 2048-pixel renditions, not the originals | **confirmed** | `scripts/fetch_images.py:43, 66`. | **Accept** (batch 1): Appendix A says so, and that the deposited PNGs are the inputs. |
| A10 | The zone plate's taper width is not given | **confirmed** | `scripts/image_experiments.py:179`: a $\sin^2$ taper of $0.03n$. | **Accept** (batch 1). |
| A11 | Table 3's caption gives 64 points at $\rho = 0.5$; the script uses 96 | **confirmed** | `plane_size(0.5) = max(64, 96) = 96`. | **Accept** (batch 1). |
| A12 | Figure 10 and Tables 13–14 float past the references (pp. 100–102) | **confirmed** | | **Accept** (batch 1): a float barrier before the appendix and before the back matter. |
| A13 | Prop. 4.15: summing the bound gives $O(R^{2/3})$ | **confirmed**: $\sum_{n \le M}n^{-1/3} \le \tfrac32M^{2/3}$ turns the first term into $3b(eR)^{2/3}/N$ | | **Accept** (batch 2): a strengthening, made in the blueprint and transcribed; open problem 2 updated. |
| A14 | Prop. 4.15's proof: say $\delta \in (0, 1/4)$ so that $\cos(2\pi\delta) > \varepsilon$ | optional | | **Accept** (batch 2), with A13. |
| A15 | Prop. 3.15: the sufficiency half is the M-matrix property of $B - t^2\Delta_9$; the necessity for the composite kernel is what is new | partly | No source is held for the "standard" claim, so the paper cannot cite one. | **Accept in part** (batch 1): one sentence after Prop. 3.15 that sufficiency is the M-matrix property and that necessity for $(B - t^2\Delta_9)^{-1}B$, with Prop. 3.16, is what the paper proves. No claim about the literature. |
| A16 | `lindeberg1990scalespace`: author `{T. Lindeberg}` sorts under T; abbreviated journal; no issue or end page | **confirmed** | `references.bib:358–360`. | **Accept** (batch 1), from the library's record. |
| A17 | `stein1970singular`: no publisher | **confirmed** | | **Accept** (batch 1). |
| A18 | `farbman2008edge`: pages `1--10` against "p. 67:4" | **confirmed** | | **Accept** (batch 1): article 67, pages 67:1–67:10. |
| A19 | Collatz cited without a page for the Mehrstellenverfahren | **confirmed**, and a TODO says so (`03-helmholtz.tex:18`) | | **Accept** (batch 3): the librarian reads the page from the held copy. |
| A20 | § 1.1 names five theorems of the theory paper that the proofs here do not use | partly | They are named because the ledger maps the two axioms to them, and the trust-base check requires every entry an axiom reaches to be named. | **Accept** with A6: say so in one plain sentence. |
| A21 | § 4.5 refers to the cone paper for the stable and Student-t transfers without printing them | **confirmed** | | **Accept** (batch 1): one line with the two transfers. |
| A22 | `[[22], (43), p. 208]` in Prop. 4.15; `([35], …)` on pp. 71–72 | **confirmed** | `\sscite` is plain `\cite` in the paper, so the bracketed form doubles. | **Accept** (batch 2 for the statement, batch 1 for the prose): `\cite[…]{…}` form. |
| A23 | Straight quotes on p. 79, in the proof of Prop. 5.4 | **confirmed** | Shared proof. | **Accept** (batch 2). |
| A24 | Tables 3–7 use `\hline`, the others `booktabs` | **confirmed** | | **Accept** (batch 1). |
| A25 | Explain why the level-1 distance rises as $\rho$ falls (§ 6.1) | suggestion | The reading is right: at $h = 1$ a longer range moves the transition band to where the photograph has more energy. | **Accept** (batch 1): one sentence, marked as a reading. |
| A26 | Cut the paper roughly in half for a journal; move Table 13 and § 4.5 to a supplement | suggestion | | **Decline** this round, as rounds 1 and 2 declined the moves: the paper has no page limit, and a journal version is a later decision of the author's. |
| A27 | `version 0.1` for `[8]` and `[10]` | suggestion | | **Accept** (batch 1) if the entries are released versions. |

## Batches

- **Batch 1** (paper prose, captions, scripts, bibliography): A2–A12, A15–A18, A20–A22 (prose), A24,
  A25, A27.
- **Batch 2** (blueprint and Lean): A1's clause, A13–A14, A22 (statement), A23.
- **Batch 3** (sources): A19.

**The batches' state (2026-11-28): done**, except A27.
- **Batch 1:**
  - The Mehrstellen subsample was measured (A3): $\mathrm{TV}/\rho^2$ is $0.400$ to $0.498$ at
    $\rho = 1/4$ to $1/64$. The numbers are in `STENCIL.md` and in Table 5's caption, with a
    sentence on the alias sum.
  - **The declarations table** walks the paper's markers in printed order and merges labels that
    share one (A7).
  - **Floats:** a page break before the appendix and one before the back matter, with `[htbp]` on
    Figure 10 and Tables 13–14 (A12). Figure 10 is now on p. 92, in § 6.
  - **Tables 3–7** use booktabs (A24).
  - **Citations:** `\sscite` is natbib's `\citenum`, as in the theory paper (A22). The
    parenthesized citations of § 5's prose are now `\cite[…]{…}`.
  - **A27** (`version 0.1` on two entries) was left: the released entries already carry their
    versions where they have one.
- **Batch 2:**
  - **A1:** Props. 3.9 and 3.10 gain the "if and only if $\mathcal N \supseteq \mathcal N_4$
    ($\mathcal N_8$)" clause, checked by `grid_implicit_euler_principle_five_iff` and `_nine_iff`.
  - **A13–A14:** Prop. 4.15 gives $O(R^{2/3})$. The old bounds stay in the minima, as they are
    better in $\varepsilon$.
  - **A23:** the quotes in the proof of Prop. 5.4.
- **Batch 3:** Collatz is cited at Ch. V, § 2.5, pp. 384–386 (A19). The stable and Student-t
  transfers are printed from the held copy of the isotropic paper (A21).

After the batches, the author decides whether a further round is wanted or the paper goes to its
release (`RELEASE.md`).
