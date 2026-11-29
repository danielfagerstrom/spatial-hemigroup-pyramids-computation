# Citation audit of the computation paper (pass 7)

`PROCESS.md` § 8, pass 7, on `paper-b/main.tex` (module `computation`), 2026-11-28, on the text as
pass 6 left it (`15c1155`, the merge of PR #109). Every citation was read against the copy the
library holds, by agents that did not write the sentences. The method is the theory paper's
(`REVIEW-citation-audit-theory-paper.md`).

## How it was done

- **Inventory.** A script listed every citation of the paper, comments stripped:
  `[\sscite{key}, locator]`, `\cite[locator]{key}`, `\prog{module}{locator}`, `\progpaper`, and
  `<Kind>~\thnum{label}(clause) of \theorypaper{}`. Each row records its zone: prose, or a shared
  statement or proof of record. There are 145 citations of 34 sources, and 110 carry a locator
  (`citation-audit-computation/inventory.json`).
- **Checks.** Four sonnet agents, one per group of sources, worked from the brief
  `citation-audit-computation/BRIEF.md`. They checked the locator, the support, and the hypotheses of
  every restated statement. The groups were:
  - A, the released theory paper and its supplement (48 rows);
  - B, the author's five earlier modules (37);
  - C, the numerical sources (32);
  - D, the imaging and analysis sources (28).

  Page images were read for the scans and the formulas: Collatz, Hanke–Groetsch, Gourlay, Cai,
  Stein, Burt, Burt–Adelson, the theory paper's Lemma 6.19 to Prop. 6.23, and the affine paper's
  p. 38. Each agent returned its table as text, and the session saved it unchanged as
  `citation-audit-computation/findings-<group>.md`.
- **The session's own checks.** The session read the source itself for every critical row and for
  the one rewording:
  - the cone paper, p. 3, on corners against extreme rays (K008, K104);
  - Theorem S.35 in the released supplement, p. 38 (K088);
  - Burt and Adelson's equivalent weighting functions, pp. 533–534 (K064).

## Result

**Three citations did not support their sentence. Each was wrong about what the source says, and
none changes a result. All three are fixed.** No restated statement claims more than its source.
The 21 restatements of Section 2 match the released theory paper hypothesis by hypothesis.

| verdict | count |
|---|---|
| OK | 126 |
| MINOR (a page that should be a range, a better locator, wording) | 16 |
| LOCATOR | 0 |
| HYPOTHESIS | 0 |
| UNSUPPORTED | 3 |
| UNREAD | 0 |

The three UNSUPPORTED rows:

- **K008** (`01-introduction.tex`): "a cone whose extreme members are … the Gaussian, the stable,
  the Student-t and the Cin families". The cone paper's extreme rays are the Gaussian and the Cin
  rays. The stable, Student-t and Matérn families are named members, which it calls corners (p. 3).
  The sentence now says so, citing p. 3.
- **K104** (`04-computation.tex`, § 4.5): the five named members were "called its corners in" the
  cone paper. The cone paper's corners are three of them. The sentence now gives the cone paper's
  terms and says that this subsection calls all five corners. The Cin paragraph no longer says "it
  is a corner because its exponent spans an extreme ray".
- **K088** (`04-computation.tex`, § 4.2 literature): the uniqueness "up to a relabelling in
  `𝒢_q`, with the principle required of every octave step" was cited on the line to Theorem
  S.35(2). S.35(2) is the uniqueness under full covariance and the phase entropy, with no
  principle. The sentence now cites Theorem 2.9(2) (the theory's Theorem 5.19(2)) alone, which is
  stated in every dimension, the line included.

Of the 16 MINOR rows, 14 were fixed. Two need no change:

- **K039**: `def:exact-cascade`'s title already says the term is named in the theory paper's prose;
- **K097**: a proof of record cites Prop. F.1(2) of the affine paper, whose statement is on the
  page given, and the proof on the next.

Twelve OK rows also got a locator where a reader is helped (K015, K024, K034, K054, K059, K067,
K100, K102, K106, K112, K138, K145).

## What changed

- **Wording**, besides the three rows above. Burt and Adelson's equivalent weighting function is now
  described as theirs is: in the level's units, continued to all finer scales, their limit `h_∞`
  (K064). Lindgren et al.'s ordering is "by recursive partitioning of the graph", where the paper
  had said "nested dissection", words that source does not use (K071).
- **Locators**:
  - Niven, Cor. 3.12, p. 41;
  - Lindeberg 1990, p. 246;
  - Karlin, Ch. 7 § 1, p. 332;
  - DLMF § 10.30(i), (10.30.3);
  - Koenderink–van Doorn, pp. 369–370;
  - Felsberg–Sommer, § IV-B, pp. 3139–3140;
  - Burt, § 4, p. 29 (twice, as in § 1);
  - Peaceman–Rachford, pp. 28, 33–35;
  - Lindgren et al. 2011, pp. 424, 434 (twice);
  - Lindgren et al. 2022, by section (§ 8, § 4.1; see below);
  - the cone paper, Prop. 7.3 and Rem. 7.4, pp. 61–64; Prop. 7.8(5), p. 69; Rem. 7.10, p. 72;
    Rem. 7.11, pp. 72–73;
  - the line paper, Lem. 7.6, p. 39;
  - the selection paper, Def. 5.1(2), p. 54, and App. B, p. 74;
  - the theory paper's Props. 4.7(1) and 6.9(1) (twice), and S.40's clause (2).
- **No statement or proof of record changed**: every edit is in paper-side prose, and `linkage
  check` reports every shared statement verbatim.
- **The bibliography style** is `plainurl`, as in the theory paper, so the references print their
  DOIs.

## The library

- The librarian found `niven1956irrational` held (Carus Monograph 11; Cor. 3.12 on p. 41). The
  handoff's "not held" was stale.
- `dlmf2026` § 10.30 is held as a section extract of release 1.2.7, the bib's release. Group D did
  not find it and read § 10.30 on dlmf.nist.gov; both give (10.30.3), `K_0(z) ∼ −ln z`.
- `cai1989small` had no page offset. It is now 1584, and `--printed 1586` resolves.
- **Queued for acquisition**: `lindgren2022spde`, the version of record (Spatial Statistics 50,
  100599, open access at the publisher, but the fetch was refused). The library holds the arXiv
  version 2111.01084. Until the journal copy is held, the paper cites that source by section,
  read in the arXiv version, and not by page. When it is held, check that §§ 4.1 and 8 keep their
  numbers.

## Left open

- The `linkage paper` advisory lists ten cited entries with no DOI across both papers. In this
  paper they are `cai1989small`, `dlmf2026`, `karlin1968total`, `sato1999levy`, `stein1970singular`
  and `weickert1998anisotropic`. These are older books and proceedings, which may have none.
