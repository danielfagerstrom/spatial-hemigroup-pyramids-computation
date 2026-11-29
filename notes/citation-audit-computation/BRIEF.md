# Brief for the citation checkers (pass 7, computation paper)

The computation paper of Paper VI (`paper-b/main.tex`, module `computation`) cites its sources as
`[\sscite{key}, locator]`, `\cite[locator]{key}`, `\prog{<module> v0.1}{locator}` (the author's
released earlier modules: `V-line v0.1` = `fagerstrom2026spatial`, `V-cone v0.1` =
`fagerstrom2026cone`, `V-selection v0.1` = `fagerstrom2026selection`, `iso v0.1` =
`fagerstrom2026isotropic`, `affine v0.1` = `fagerstrom2026affine`), and the released theory paper
as `<Kind>~\thnum{<label>}(<clause>) of \theorypaper{}` (`fagerstrom2026pyramids`, version 0.1;
`\thnum{label}` prints that version's number, listed in `paper-b/theory-numbers.tex`, and a number
`S.n` is in its supplement). Your input file lists the citations of your group, each with an id,
the file and line, the zone (`prose`, or `statement:`/`proof:` for text shared verbatim with the
blueprint), the citekey, the locator as the inventory parsed it (it may be cut short: read the
context), and the paragraph around it (comments stripped).

You did not write these sentences. Read each against the copy the library holds, never from memory,
and never from this repository's earlier records (`READING-*`, `VERBATIM-*`, `CITATION-CHECK-*`,
`REVIEW-citation-audit-theory-paper.md`): this pass exists to check them independently.

## How to read a source

- `library resolve <key> --json` (artifacts, page offset), `library toc <key>`,
  `library search <key> "<query>"` (hits come with printed pages), `library page <key> --printed N`
  (text), `library get <key> --format md` (the markdown, where stored), `library get <key> --pages a-b`.
- **For a scanned page, or any page where the statement has inequalities, Greek letters, signs or
  indices, read the page image**: `library page <key> --printed N --format image --out-dir
  <scratch folder given in your task>`, then open the PNG with the Read tool. OCR misreads `≤`, `<`,
  Greek letters and subscripts.
- Printed page = the number printed on the page, not the PDF page. If the `Page Offset` is wrong,
  say so and give the right mapping.
- For an author's module, check that the held PDF is the released v0.1 (its title page or version
  line) and say what you found.

## What to check, per citation

1. **Locator.** The numbered item (Theorem, Lemma, Def., Eq., §, clause) exists with that number,
   and is on the printed page(s) given. A page range must cover the item; a single page must be where
   the item is stated (or where the cited part of it is). For the theory paper, check that the
   printed number is that statement's in v0.1 and that the clause cited is the one that says it.
2. **Support.** The source, at that place, says what the sentence uses it for. Read the sentence
   closely: the claim attributed, its scope, the dimension, the class of objects, the conditions.
3. **Hypotheses.** Where the paper restates a cited result (Section 2 restates the theory paper's
   statements; other statements restate cited facts), compare hypothesis by hypothesis and
   conclusion by conclusion. A dropped hypothesis, a stronger conclusion, a changed constant, sign,
   exponent or range is a finding. Notation that differs but means the same is not.
4. A citation with no locator is an attribution: check only that the source is the right one for
   what is attributed, and propose a locator where one would help a reader (say where it is).

## Verdicts

- `OK`: locator right, claim supported, hypotheses match.
- `LOCATOR`: the item or page is wrong; give the right one.
- `UNSUPPORTED`: the source does not say what the sentence uses it for. **Critical**: say exactly
  what the source says instead.
- `HYPOTHESIS`: the restatement differs from the source in a hypothesis or conclusion. Critical if
  the paper claims more than the source gives; minor if it claims less.
- `MINOR`: wording, a page that should be a range, a better locator, notation.
- `UNREAD`: you could not read the place (say why: not held, page missing, unreadable).

## Output

Do not edit or write any file in the repository. Return, as your final reply, the findings in this
format (the session saves it unchanged as `findings-<group>.md`):

```
# Citation check, group <group>

Held copies: <key>: <what the held PDF is, version, page offset found>.

| id | where | key | locator | verdict | evidence (what the source says there, with printed page) | fix |
|----|-------|-----|---------|---------|-----------------------------------------------------------|-----|
```

One row per input id, in order. Evidence: the item's number, its printed page, and a short
paraphrase of what it states (a quotation of at most a dozen words where wording matters). Fix:
the exact replacement locator or sentence, or "none". After the table, a section `## Critical`
listing every `UNSUPPORTED` and critical `HYPOTHESIS` row with a paragraph each, or "none".
