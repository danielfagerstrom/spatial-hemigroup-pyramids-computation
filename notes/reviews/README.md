# External reviews of the computation paper

This directory holds referee-style reviews of *Spatial scale space from hemigroup axioms: computing
image pyramids in the plane* (module `computation`, `paper-b/main.tex`).

- **Who reviews.** The author asks AI systems from vendors other than the one that wrote the text,
  and each reviews a frozen build (`PROCESS.md` § 9).
- **What is kept.** The outputs are saved here verbatim, as provenance. The theory paper's reviews
  are in `../reviews/`. The module shares the records directory `records/pyramids` with it, so the
  computation paper's reviews have this directory of their own.
- **How the author runs a review.** The author runs `PROMPT-round<N>.md` in each system's own
  interface, with the PDF attached. The output is saved here unedited, with the system and its
  reasoning setting in the filename.
- **What happens next.** The article session checks every finding against the text, the blueprint
  and the sources before anything changes. It sorts the findings in
  `../PLAN-review-response-computation.md` (`-round<N>` for later rounds). A review is an input,
  not a statement by the author. No finding is acted on only because a reviewer asked for it.

## What the reviewer takes as given

The manuscript builds on the released theory paper:

- `pyramids-v0.1`, DOI 10.5281/zenodo.24480183 (concept DOI 10.5281/zenodo.24480182);
- its verification export, `danielfagerstrom/spatial-hemigroup-pyramids-theory`, tag `v0.1`.

Section 2 restates every result it uses, with that paper's numbers, and it also cites the author's
earlier released modules. The prompt tells the reviewer to take those results as given. The
reviewer checks only that the manuscript uses them within their hypotheses, and does not review
them. The theory paper had three rounds of its own (`../reviews/`).

## Round 1

**The reviewed build** is the tag `computation-review-r1`, on the merge into `main` of the pull
request that prepares it. That pull request adds this directory and makes the fixes from the
theory review's lessons:

- the grids, windows and samplings behind the measured numbers are printed;
- the figures are redrawn with labels of about 7 pt as printed;
- the 0.0265 of Section 3.3 is said where it is measured.

It is the paper after passes 1–3 and 5–7 of `PROCESS.md` § 8 (pass 4 is skipped: there is no page
limit). The build command is `tectonic paper-b/main.tex`. The PDF is
`review-build-r1-paper.pdf` in this directory. It is ignored by git and can be rebuilt from the
tag. Page references in the reviews are to that build.

The tag is annotated and was made on 2026-11-28 at commit `6f0802a`, the merge of pull request
#112. The build has 90 pages and no undefined reference. It has one overfull box, of 5.6 pt, in
the restated statement `prop:recursion-helmholtz` of Section 2; an earlier version of this README
said there was none.

- `PROMPT-round1.md`: the prompt, with part A (content) and part B (presentation).
- `review-A-r1-<system>-<setting>.md` and `review-B-r1-<system>-<setting>.md`: the outputs. If the
  system stops early and part A is run in blocks, there is one file per block, with the block in
  the name: `s1-3`, `s4` or `s5-7`.
- `review-A-r1-gemini-argon4-medium.md` and `review-B-r1-gemini-argon4-high.md`: round 1, run by
  the author in Gemini Argon 4 on 2026-11-28, part A at its Medium setting and part B at High.
  They are sorted in `../PLAN-review-response-computation.md`.

## Round 2

**The reviewed build** is the tag `computation-review-r2`, on the merge into `main` of the pull
request that freezes it. It is the paper after round 1's response: batches 0, 1 and 2 and the
author's decisions D1–D5 of `../PLAN-review-response-computation.md` (pull requests #114 and
#115). The freeze pull request adds round 2's prompt and this section. It also corrects one
headline sentence that batch 2 had made false. Prop. 3.21 reads Khintchine's theorem on null arrays
as well as the Lévy–Khintchine representation, so the abstract and § 1.1 now say two cited facts.
The build command is the same as round 1's. The PDF is `review-build-r2-paper.pdf` in this
directory, ignored by git and reproducible from the tag. Page references in the reviews are to that
build. The tag is annotated and was made on 2026-11-28 at commit `26770c5`, the merge of pull
request #116. The build has 92 pages, no undefined reference and no overfull box.

**Statement numbers changed from round 1.**
- **Section 3:** Lemma 3.20 and Proposition 3.21 are new, after Proposition 3.19.
- **Section 4:** Lemma 4.12 is new, so round 1's Proposition 4.12, Theorem 4.13 and Lemma 4.14
  are 4.13, 4.14 and 4.15.
- **Other changes:** § 2 restates clause (1) of Theorem 2.8 only. § 7 opens with a recipe for an
  implementer. Appendix A is new.
- **Matching:** a round-1 finding is matched to round 2 by its label, through the response plan.

- `PROMPT-round2.md`: the prompt. It is round 1's with the new numbers, the new statements and a
  sentence telling the reviewer that the manuscript has been revised.
- `review-A-r2-gpt6.2-astra-ultra.md`: part A, GPT-6.2 Astra at its Ultra setting, saved
  2026-11-28. The system returned a PDF.
  - The PDF is kept beside the text as `review-A-r2-gpt6.2-astra-ultra.pdf`, and it holds the
    links that the text loses.
  - The `.md` is its text, extracted by `pdftotext` without the running heads and page numbers,
    with the headings marked.
  - `pdftotext` scrambled the displayed formulas on the report's pp. 2–4 and 6–11, so those pages
    are transcribed from the PDF as rendered.
  - The review is verified and sorted in `../PLAN-review-response-computation-round2.md`.
- `review-B-r2-<system>-<setting>.md`: part B, when the author has run it.

## Round 3

**The reviewed build** is the tag `computation-review-r3`, on the merge into `main` of the pull
request that freezes it. It is the paper after round 2's response: batches 0–3 and the author's
decisions D1–D6 of `../PLAN-review-response-computation-round2.md` (pull request #118). The build
command is the same as round 1's. The PDF is `review-build-r3-paper.pdf` in this directory, ignored
by git and reproducible from the tag. Page references in the reviews are to that build. The tag is
annotated and was made on 2026-11-28 at commit `faf63ed`, the merge of pull request #119. The build
has 102 pages, no undefined reference and no overfull box. The source archive below is 6.7 MB, 382
files.

**The source archive** (decision D6 of round 2). `review-build-r3-source.zip`, also ignored by git,
is the part of the repository at the tag that a referee needs, made by

    git archive --format=zip -o review-build-r3-source.zip computation-review-r3 -- \
      paper-b paper blueprint/src Formalization scripts figures LICENSES linkage.toml \
      records/pyramids/MEASURED.md 'records/pyramids/check-*.py'

It holds the two papers' sources, the blueprint, the Lean development, the scripts behind every
table and figure, the measured tables and the two check scripts the paper names. That is about 3
million tokens, more than Gemini 4 Neon accepts (it refused 2,985,736 input tokens). So there is a
slim archive too, `review-build-r3-source-slim.zip` (54 files, about 200,000 tokens), the default:

    git archive --format=zip -o review-build-r3-source-slim.zip computation-review-r3 -- \
      ':(glob)paper-b/*.tex' ':(glob)paper-b/*.bib' ':(glob)scripts/**/*.py' \
      ':(glob)scripts/**/*.md' ':(glob)scripts/**/*.json' records/pyramids/MEASURED.md \
      'records/pyramids/check-*.py'

It leaves out the Lean, the blueprint, the theory paper's sources and every image. The reviewer meets
the text as a new referee does, so the review record, the response plans, the handoff, the
changelog and the internal reviews of `records/` are left out. The blueprint's `% CHANGED`
comments, which name the round that changed a node, stay in.

**Statement numbers changed from round 2.** Proposition 4.15 (`prop:ring-threshold`) and
Proposition 5.5 (`prop:grid-jet-sharp`) are new, so round 2's Lemma 4.15 is 4.16. Proposition 3.19
has a clause (5). A finding is matched to round 2 by its label, through the response plan.

- `PROMPT-round3.md`: the prompt, parts A and B. It is round 2's with the new numbers, the new
  statements, the source archive, and the prior work the revision credits.
- `review-A-r3-gemini4neon-high.md`: part A, run by the author in Gemini 4 Neon at its High setting
  on 2026-11-28, with the PDF and the slim archive. It was pasted in two parts, joined at the break.
  It is verified and sorted in `../PLAN-review-response-computation-round3.md`.
- `review-B-r3-<system>-<setting>.md`: part B, when the author has run it.
