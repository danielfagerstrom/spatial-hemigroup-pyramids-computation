# How Paper VI was made: the process account

The account behind the two papers' statements on the use of AI (`paper/ai-statement.tex`,
`paper-b/ai-statement.tex`), written for pass 5 of `PROCESS.md` § 8 (article-kit). It is exported
with each release as `notes/PROCESS.md`. It holds the origin of the main ideas, the division of
labour in numbers, the reviews, and the caveats the numbers travel with. It does not repeat the trust
base, which each paper's Section 1.1 owns.

*Status: drafted 2026-11-16; the numbers re-derived for the theory paper's first release at its
freeze, 2026-11-23, and again for the computation paper's first release at its freeze, 2026-11-29,
to the session archive's sync of 2026-11-28 (20:12 UTC; its last turn is 19:51 UTC). A later
version re-derives them again.*

## One history, then two papers

Paper VI was one article until 2026-11-16, when it was split into the theory paper (`paper/`) and the
computation paper (`paper-b/`), the author's decision (`adr/0007`). Both papers' statements of record
are blueprint chapters written before the split, so their production is one campaign up to that day.
The numbers below are the module's, and both statements cite them. Of the archived sessions after the
split, the theory paper's two hold 2.2 active hours and the computation paper's two hold 2.7; the
queue runs of that day are not separable by paper.

## Where the main ideas came from

From the session archive and the hub's record, not from memory:

- **Covariance under one ratio, and the strata.** An AI assistant, in a conversation with the author
  of 2026-08-10 about hemigroup scale spaces in the plane, named the discrete stratum as the theory of
  image pyramids; the discrete stratum itself goes back to Paper I. The decision that the pyramid paper
  is about `d ≥ 2`, with the line as its first step, is the author's (hub `queue/Q-0190.md`).
- **The Matérn pyramid.** Named by an AI assistant in the same conversation. Its reading as one
  implicit heat step per octave first appears in a proposal of the hub's research office, an agent
  (`proposals/P-0016.md`, 2026-09-30). `adr/0003` says that this reading is not claimed as new.
- **The selection by the implicit-Euler maximum principle.** The research office's proposal P-0016
  (2026-09-30), accepted that day and proved as the stage lemma on 2026-10-01.
- **No exact grid pyramid on a lattice is isotropic.** The research office's proposal P-0003
  (2026-09-07), accepted 2026-09-08, proved in the draft on 2026-09-28 (commit `5098607`).

The programme, the questions, the decisions of scope (one paper became two; what each claims and
declines to claim) and the organization of the material are the author's.

## By the numbers

Computed 2026-11-29 by the archivist for the freeze of `computation-v0.1`, to the archive's sync of
2026-11-28, 20:12 UTC, whose last turn is 19:51 UTC, from `ai-archive/canonical/sessions.jsonl`. The
method is that of the affine module's derivation (`spatial-hemigroup-affine`,
`records/affine/ai-figures-2026-10-13.md`), extended, and it is set out below so that it can be
rerun. **Core** is every session tagged to this repository, with the worktree sessions named for
Paper VI. **Ceiling** adds the hub's coordinating session and its shift sessions, which also served
other modules.

| | core | ceiling |
|---|---|---|
| sessions | 146 | 151 |
| unattended runs | 129 (67 queue, 31 pull-request review, 31 prover, mathematician, smoke or headless) | same |
| archived days | 28 | 43 |
| active hours | 129.2 | 228.0 |
| the author's typed words, pasted text out | 2,931 | 11,290 |
| the author's typed words, pasted text kept | 18,763 | 28,957 |
| agents' words, subagents included | 221,468 | 373,056 |
| ratio, pasted text out | 75.6 | 33.0 |
| ratio, pasted text kept | 11.8 | 12.9 |

The range to quote is **13 to 76 to 1**: the low end is the ceiling with the pasted text kept (12.9),
the high end the core with it out (75.6). The computation paper's statement prints it so. The Lean
formalization sessions hold about 65 of the 129.2 core active hours, and that part has not grown
since 2026-11-23.

**Earlier derivations.** For the freeze of `pyramids-v0.1`, to the sync of 2026-11-23 (last turn
19:51 UTC): core 144 sessions, 114.4 hours, typed words 2,501 and 7,490, agents' words 202,524;
ceiling 149 sessions, 209.7 hours; range **20 to 81 to 1**, which the theory paper prints. Before
that: 27 to 109 (2026-11-16) and 26 to 85 (to the sync of 2026-11-22). A provisional derivation of
2026-11-28 (14.5 to 90.4) did not follow the method and is withdrawn. Its typed words were too low,
and its ceiling took a hub session of another paper in place of the coordinating session.

**What the new cut adds over 2026-11-23.** Two sessions: the postdoc round on `pyramids-v0.1` (0.3
hours) and a review run of round 2 that ran on the VM and reached the archive later. Most of the 14.8
new core hours are one worktree session of the computation paper: its external review and this
release's preparation. The two round-1 reviews pasted into it on 2026-11-28 (10,766 words) are why
the low end fell. No pull-request, queue or prover run of 2026-11-24 to 11-28 is archived.

**What is excluded from the author's words, and why.** Text the harness inserts into a session as if
typed is not the author's. These are the notices of side sessions and of CI (5,416 words in the
core) and the task briefs an agent writes for the sessions it starts (9,644). Kept, they would put
the core ratio at 12. Pasted blocks are also out (15,832 words in the core, among them the external
reviews and the terminal output of the DOI's reservation). One duplicated session, contained wholly
in another, is counted once.

**The method**, as rerun on 2026-11-29:

- **Typed words** start from the archive's `typed_words` per session, which already leaves out tool
  results. A typed turn that opens with `<side-sessions-event>` or `<ci-monitor-event>` is a notice,
  and one that opens with "Background (from the session" is a brief; both are out. From what is left,
  each `<pasted_content>` block, its wrapper tags included, is the pasted text.
- **Core**: the sessions whose repository starts `spatial-hemigroup-pyramids` (the unattended runs);
  the worktree sessions of this repository, less one article-kit CI session and the duplicate; and
  the two hub worktree sessions named for Paper VI (its § 5 and § 6). A Paper VI run on the VM whose
  repository tag lacks that prefix is counted: without it the range is 12.8 to 75.2.
- **Ceiling**: the core plus five hub sessions, counted whole: the coordinating session ("Spatial
  theory implementation status", from 2026-11-05) and the four shift sessions of the affine module's
  derivation.
- **Active hours** are the archive's `active_s`.

**How it was checked.** Rerun on the archive as of its sync of 2026-11-23, the method gives that
day's figures to the word: the sessions, the active hours, both typed counts, the agents' words, the
excluded words and the ceiling's hours. Only the ceiling's typed words with the pasted text out are
27 words (0.25 per cent) above the record. No script was saved at the first derivation, so the
method is written out above instead.

## Reviews

Every internal review of this module was by AI agents (Claude models), blind, with no part in the
writing: of the blueprint (two rounds, by part), of the statement skeleton, of each section of both
papers' drafts, and referee reads of the new results (`records/pyramids/REVIEW-*`, `REFEREE-*`).
The theory paper then had three external review rounds (`PROCESS.md` § 9), all by AI systems, each
against a build frozen at a tag (`reviews/`): round 1 by Gemini Argon 4 High (`pyramids-review-r1`),
round 2 by GPT-6.2 Astra Ultra (`pyramids-review-r2`), round 3 by four blind Claude Fable 5.2 agents
(`pyramids-review-r3`), a same-vendor read and a weaker test of independence. Every finding was
checked against the text, the blueprint and the Lean before it was answered; the answers are the
three response plans (`PLAN-review-response-theory*.md`). The computation paper had three external
rounds of its own, each against a build frozen at a tag (`reviews-computation/`): round 1 by Gemini
Argon 4 (`computation-review-r1`), round 2 by GPT-6.2 Astra Ultra (`computation-review-r2`), round 3
by Gemini 4 Neon High (`computation-review-r3`), all systems of vendors other than the one whose
models wrote the paper. Its findings were checked the same way, and the answers are its three
response plans (`PLAN-review-response-computation*.md`). No human beyond the author has reviewed
either paper.

## Caveats

- Every figure is a lower bound on the agents' share.
- Paper VI's production from 2026-09-07 to 2026-09-23 sits in hub and line-paper sessions not
  attributable to this module, and is not counted.
- The Lean was developed in the affine module's repository until it moved here on 2026-11-12;
  sessions there are not counted, and this repository's git history of the Lean starts that day.
- Sessions run in the cloud or on the VM, and anything after the sync's last turn (2026-11-28,
  19:51 UTC), are missing: most of the sessions behind the review rounds' pull requests among them.
- Active time caps each gap at 15 minutes and includes subagents' time.

## Before a release

Re-derive the range through the archivist after the archive's sync that follows the last change to
the paper (`WRITING.md` § 6, rule 2), and update the table, the statement's sentence and its date.
