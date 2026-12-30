# TAIL CENSUS — 2026-12-29

Under **RULE TAIL-FORM (c) — CENSUS FIRST** (David's ruling,
2026-12-29 14:18 PST; banked as Update 90 in
`dev/DECSTAGE2-STATUS.md`). FIND, NOT PROOF: an inventory and
classification of every tail occurrence / tail obligation from
EncC-2 onward in the lane, plus the banked decode chain it
descends from. No statement was amended, no form assumed, no
code built. Classifications that rest on a judgment say so, with
the basis in one line; the census records the judgment as a
judgment.

## The form being counted

The unbounded tail: a hypothesis or conclusion of the shape

```
∀ s, StrPkg <tape> (H + (24 + s) * (3 * ℓ + 3)) ℓ 0 0
```

(or the same family at the shifted base `(44 + s)`), i.e. a
zero-package family over ALL streams past a base, no bound on
`s`. For ℓ ≥ 1 it is unsatisfiable on a finite `List Bool`
tape (`StrPkg`'s first component demands `true` ruler cells at
its base; cells past the tape's end read `false`). Two repair
forms are before the ruling, neither adopted:

- **(a) bounded tail** — the family restated as `∀ s < N, …`
  with N a bound named in the statement.
- **(b) finite-tape form** — the tail replaced by a statement
  about the tape itself (its length / packages only below a
  tape-length bound).

Classification vocabulary (exactly one per site):
**BOUNDED-ALREADY** (a bounded form already holds as written) ·
**NEEDS-HYPOTHESIS** (the site must change to a bounded form;
the bound is expressible, possibly with a named new parameter
or an upstream obligation) · **FAILS-FINITE-TAPE** (the bounded
form is not expressible / not sufficient at this site; the
site needs form (b)) · **NO-TAIL** (checked; no tail
obligation).

Cost vocabulary (per form, per site): **VERBATIM-REUSE**
(nothing owed beyond the site itself) ·
**NEW-HYPOTHESIS-UPSTREAM** (a named item owed, by a named
party) · **NEW-MACHINERY** (a named machine/capability that
does not exist yet).

Contract-change flags: **H0E** · **REGION-STEP-EXIT** ·
**ENCB-TABLE** · **WINDOW-ARITHMETIC** · **BOUNDS** — flagged
where the (a)-vs-(b) choice would change that contract at
that site.

## Method and reconciliation (counts two ways)

Occurrence measure (lines containing `∀ s, StrPkg`), module
`worlds/WorldsEvaluator.lean` (SHA-256 `77e1f485…`):

- grep count: **133**. Block-sum count (occurrences grouped by
  containing declaration): **133**. Agree.
- The full `∀ s,` population of the module is 239 lines =
  133 StrPkg tails + 98 `∀ s, (runDet …)` time-stability +
  8 `∀ s, stepCode/stepCL^[t + s]` iteration-stability.
  The two non-StrPkg families quantify over TIME, not streams;
  they are not tails. No `∀ <var>, PairInv` / `∀ <var>,
  SqrtInv` family exists (0 lines); no wrapped or
  type-ascribed variants exist (checked).
- Statement-level parse (declaration blocks split at column 0;
  statement = text before the proof): of the 133 occurrence
  lines, **30 sit in theorem statements** and **103 are
  proof-internal** (`have`s inside the same 12 theorems'
  proofs, + 1 in a definition body — see the abbrev row).
  30 + 103 = 133 ✓.
- Statement-carrying declarations in the module: **12 theorems
  + 1 abbrev**, all in the decHost4 frame-iteration chain.
  Claude's scan said 12 banked theorems; the counted record
  agrees, and adds the abbrev.
- Hypothesis-side statement occurrences: **19**, matching the
  19 tail binders (`hz`/`hz10`/`hz0`) counted independently by
  grep. Conclusion-side statement occurrences: **11**.
  19 + 11 = 30 ✓.
- Parser theorem count for the module: 6,413 = the audited
  6,412 + 1 known block-comment artifact. EncB segment counts
  by the same parser: 692 + 338 + 170 + 172 = **1,372**,
  matching Update 90's gated census ✓.

In-flight state at census time: the Update 86 re-gate is
COMPLETE (Update 90); the **EncC-2 build is IN FLIGHT**
(Update 91) in a parallel session. EncB–EncB4 were read as
they stand on disk (SHA-256 prefixes: EncB `c7b901f9…`,
EncB2 `e8c66008…`, EncB3 `4c87554d…`, EncB4 `3540be3d…` —
EncB's prefix differs from Update 90's gated record because
the in-flight session regenerates; findings for EncB are
confined to statement shapes, which the generator's statement
fence holds fixed except at glue facts, and no glue fact is a
tape-package family). EncC2.lean is a snapshot (SHA-256
`ca13941a…`, mtime 2026-12-29 21:38, 46 theorems written so
far); its final form is the parallel session's to bank.

## Summary counts (sites)

| Classification | Sites |
|---|---|
| NEEDS-HYPOTHESIS | 18 |
| FAILS-FINITE-TAPE | 2 |
| BOUNDED-ALREADY | 2 |
| NO-TAIL | 10 |
| **Total rows** | **32** |

(Counted from the table below; recounted by classification
mark after writing — the two counts are reconciled in the
banking Update.)

ENCB-TABLE flag total: **0 sites.** The (a)/(b) choice does
not change the EncB control table anywhere; every tail is at
statement/contract level, none is in the table data.

---

## Table A — the banked module (`worlds/WorldsEvaluator.lean`, DecStage4 chain)

All shapes below are quoted from the statements. "Hyp (24+s)"
= `∀ s, StrPkg <tape> (H + (24 + s) * (3 * ℓ + 3)) ℓ 0 0` as a
hypothesis; "Concl (44+s)" = the same family at base
`(44 + s)` in the conclusion (the post-frame base: 44 = 24 +
20, one frame group of 20 streams consumed). Reach basis for
every row in this table (judgment, stated once): a frame step
touches only its own frame group and the stage working
streams; the iteration's own head formula
(`Hb + 20 * cj * (3 * ℓ + 3) + …` in `decHost4_frames`)
bounds the total reach at 20 streams per remaining frame, so
at every site in this table the bound N is a function of
parameters already in the statement (remaining-frame count
cj / frame code / the code n). No site in this table needs
new machinery for form (a).

| # | Site (stage · name · line) | Tail shape | Class | Flags | Cost (a) | Cost (b) | (a)≡(b)? |
|---|---|---|---|---|---|---|---|
| A1 | DecStage4 frame · `decHost4_frame_scan_ok` · module:581684 | Hyp (24+s) ×2 (entry tape, c10 tape); Concl (44+s) ×1 | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE — bound filled from the frame context; proof re-verification that all uses stay under it | NEW-HYPOTHESIS-UPSTREAM — a tape-length hypothesis threaded into a statement carrying none, owed by every caller in the chain | yes |
| A2 | DecStage4 frame · `decHost4_frame_scan_fail` · module:581925 | Hyp (24+s) ×2; Concl (44+s) ×1 | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A3 | DecStage4 frame · `decHost4_frame_to_scan_pre` · module:592458 | Hyp (24+s) ×1; Concl (24+s) ×1 (exit tail at the SAME base — pre-scan stage) | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A4 | DecStage4 frame · `decHost4_frame_to_scan` · module:592558 | Hyp (24+s) ×1; Concl (24+s) ×1 (on c10 tape) | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A5 | DecStage4 frame · `decHost4_frame_scan_sub_q00` · module:592904 | Hyp (24+s) ×2; Concl (44+s) ×1 | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A6 | DecStage4 frame · `decHost4_frame_scan_sub_q01` · module:593179 | Hyp (24+s) ×2; Concl (44+s) ×1 | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A7 | DecStage4 frame · `decHost4_frame_scan_sub_q10` · module:593454 | Hyp (24+s) ×2; Concl (44+s) ×1 | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A8 | DecStage4 frame · `decHost4_frame_scan_sub_q11` · module:593729 | Hyp (24+s) ×2; Concl (44+s) ×1 | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A9 | DecStage4 frame · `decHost4_frame_scan_sub` · module:594009 | Hyp (24+s) ×2; Concl (44+s) ×1 | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A10 | DecStage4 frame · `decHost4_frame` · module:594172 | Hyp (24+s) ×1; Concl (44+s) ×2 (two exit branches) | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE (as A1) | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A11 | DecStage4 iteration · `decHost4_frames` · module:594607 | Hyp (24+s) ×1 — binder `hz`, last component of the ∀-tuple (side verified by direct read; the parser's side heuristic initially read it as conclusion-side) | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE — bound `s < 20 * cj` from the statement's own ∀-bound parameter cj | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A12 | DecStage4 apex · `decHost4_run` · module:594801 | Hyp (24+s) ×1 — binder `hz0`, the statement's last hypothesis | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | VERBATIM-REUSE — bound `s < 20 * (decCfgL n).stack.length` from the statement's own code n | NEW-HYPOTHESIS-UPSTREAM (as A1) | yes |
| A13 | DecStage4 package abbrev · `decHost4_frameFail` · module:594531 | Definition conjunct: `∧ (∀ s, StrPkg c.tape (Hb + (44 + s) * (3 * ℓ + 3)) ℓ 0 0)` closing the fail-package form | FAILS-FINITE-TAPE | BOUNDS | NEW-HYPOTHESIS-UPSTREAM — (a)'s bound needs the remaining-frame count, which is NOT among the abbrev's parameters (Hb ℓ B c0 c); the abbrev must be re-parameterized and every use site (A10, B2, B3) re-stated | VERBATIM-REUSE — (b)'s form is a length fact about `c.tape.length`, a function of the existing parameter c; no new parameter, nothing owed upstream | **NO — see NE-1** |

Proof-internal occurrences (103 in the module) sit inside
A1–A12's proofs as `have`s restating the same families at
intermediate tapes (c1…c12); they carry no independent
obligation — they stand or fall with their theorems'
statements, and are counted in the occurrence measure, not
as sites.

No other module theorem carries a tail: the statement parse
covered all 6,412 audited theorems (6,413 parsed incl. the
known comment artifact); the decHost3 / DecStage2 / earlier
chains have none.

## Table B — the decode capstone (`dev/DecCap.lean`, SHA-256 `babecbec…`, 11 theorems)

| # | Site | Tail shape | Class | Flags | Cost (a) | Cost (b) | (a)≡(b)? |
|---|---|---|---|---|---|---|---|
| B1 | `decHost4_run_some` · DecCap:209 (hz0 at :237) | Hyp (24+s) ×1 — `(hz0 : ∀ s, StrPkg c.tape (H + (24 + s) * (3 * ℓ + 3)) ℓ 0 0)` | NEEDS-HYPOTHESIS | BOUNDS | NEW-HYPOTHESIS-UPSTREAM — statement-local bound `s < 20 * cfg.stack.length` (cfg is in the statement via `hcfg : decCfgL n = some cfg`); at the cycle level the instantiating producer owes a formatted bounded zero tail on a real tape — the region-formatting capability, NEW-MACHINERY there (no banked machine formats fresh ruler lines at a width; Claude's second finding) | NEW-HYPOTHESIS-UPSTREAM — the producer owes entry tape length ≥ the reached extent; length alone, no content formatting owed at unreached streams | yes |
| B2 | `decHost4_run_none` · DecCap:309 (hz0 at :337) | Hyp (24+s) ×1; plus its conclusion's frame form is stated through `decHost4_frameFail` (DecCap:354), inheriting A13 by reference | NEEDS-HYPOTHESIS (own hz0; the frameFail part follows A13) | BOUNDS | as B1 | as B1 | yes for its own hz0; the inherited part follows NE-1 |
| B3 | `decHost4_frameFail_tag_ge` · DecCap:181 | No tail text of its own; its hypothesis is `(h : decHost4_frameFail Hb ℓ B c0 c)` — the obligation enters by reference to A13, and the theorem is vacuous for ℓ ≥ 1 for exactly A13's reason | FAILS-FINITE-TAPE (by reference to A13) | BOUNDS | follows A13 | follows A13 | **NO — by reference to NE-1** |
| B4 | `decHost4_frameContract_tag_le` · DecCap:187 | None — `decHost4_frameContract`'s definition contains no ∀ s family (0 occurrences in its block) | NO-TAIL | — | — | — | — |
| B5 | The 7 bridge lemmas · DecCap:43–180 (`decFrameL_none_iff_tag`, `decModeL_eq_some_tag`, `decModeL_eq_none_tag`, `decCfgL_eq_some_proj`, `decStackBody_length_of_some`, `decStackBody_frame_ne_none_of_some`, `decStackBody_none_exists`) | None — pure Option/Nat facts, no tape content | NO-TAIL | — | — | — | — |

DecCap statement parse: 11 theorems, 2 with tail text
(B1, B2), 2 tail occurrence lines, both in statements,
0 proof-internal. Agrees with grep both ways.

## Table C — the encode chain as it stands (dev files)

Every file below was statement-parsed (same parser) and
grep-checked. The chain's contracts are window-local
(`StrPkg`/`PairInv` over a single window at fixed offsets);
no statement in the chain quantifies a package family over
streams. The `∀ s` lines that do occur are: time-stability
(`∀ s, (runDet O <machine> c (t + s)).state = …`),
finite list membership (`∀ s ∈ [a, b, cN, bF, cF], …`), and
explicitly bounded forms (`∀ s < 3 * W + 1, …`,
`∀ i < ℓ, …`) — none is a tail.

| # | Site | Finding | Class |
|---|---|---|---|
| C1 | `dev/EncA.lean` (EncCtx; 13 theorems, SHA per Update 64) | 0 StrPkg lines, 0 tail occurrences | NO-TAIL |
| C2 | `dev/EncC0.lean` (pairCore run; 3 theorems) | 0 tails; its one `∀ s` is pairCore time-stability (EncC0:104) | NO-TAIL |
| C3 | `dev/EncC.lean` (EncC-1; 37 theorems) | 0 StrPkg lines, 0 tails | NO-TAIL |
| C4 | `dev/EncMove0.lean` (moveCore; 101 theorems, snapshot SHA `ccf0dada…`) | 0 tails in statements; its `∀ s` lines are time-stability, list membership, and `s < 3 * W + 1` bounded | NO-TAIL |
| C5 | `dev/EncMove.lean` (moveCore site trio; 8 theorems, snapshot SHA `01742c48…`) | 0 tails | NO-TAIL |
| C6 | `dev/EncB.lean` + `EncB2` + `EncB3` + `EncB4` (1,372 theorems, parser count = Update 90's gated census) | 0 StrPkg lines in all four segments; the only `∀ s` lines are finite list-membership region hypotheses (EncB:5550–5729). Read as they stand during the in-flight EncC-2 session; statement shapes only | NO-TAIL |
| C7 | `dev/EncC2.lean` (EncC-2, IN FLIGHT — snapshot SHA `ca13941a…`, 46 theorems written at snapshot) | 0 tails in the statements written so far; the piece's spec (Update 72/82) is window-local subroutine lemmas. Final form is the parallel session's to bank; if its closing adds a host-level assembly statement, that statement is a new site for the ruling's repair, not counted here | NO-TAIL (as written at snapshot) |

## Table D — the contracts (design-level obligations, not yet code)

| # | Site | Tail shape | Class | Flags | Cost (a) | Cost (b) | (a)≡(b)? |
|---|---|---|---|---|---|---|---|
| D1 | Encode H0E, Zone I components — amended design note (`dev/ENCODE-HOST-DESIGN-2026-12-28.md`, amendment at note:560–640): 21 named zero packages + `hcnt`/`hmode`/`henv` + `hframes` (`∀ j < cfg.stack.length`) + `hgz` (`∀ j < k, ∀ s < 20, s ∉ {6,7,8,9,10}`) + `htz` (`∀ s < 24`) | Every ∀-clause already bounded | BOUNDED-ALREADY | — (the (a)/(b) choice does not change these components under either form) | VERBATIM-REUSE | VERBATIM-REUSE | yes |
| D2 | Encode Zone II zeros `hzW` — design note draft `encHost_run` (note:489) | `∀ s, s < 4 * (6 * cfg.stack.length + 5) → StrPkg …` — bounded as drafted | BOUNDED-ALREADY | BOUNDS (already discharged in the draft) | VERBATIM-REUSE | VERBATIM-REUSE | yes |
| D3 | Encode output tail `hzΛ` — design note §6 (note:329–330) and draft `encHost_run` hypothesis (note:493), carried unchanged by the Update 66 amendment | Hyp, UNBOUNDED: `∀ s, StrPkg c.tape (F_out + s * (3 * Λ + 3)) Λ 0 0` at base F_out = Zone I end + frame groups + Zone II extent | NEEDS-HYPOTHESIS | H0E, REGION-STEP-EXIT, BOUNDS | NEW-HYPOTHESIS-UPSTREAM — the producer of encode's entry tape (the region-step block) owes the tail bounded at the DOWNSTREAM-driven bound `s < 24 + 20 * cfg.stack.length` (the next decode's reach, not encode's own — encode itself reads only the 24-stream output window there); on a real tape this is again the formatting obligation (NEW-MACHINERY at the producer) | NEW-HYPOTHESIS-UPSTREAM — the producer owes entry tape length ≥ F_out + (24 + 20 * cfg.stack.length) * (3Λ+3); length then propagates through encode's run unchanged (judgment — basis: writes in this model are `List.set?`-based and length-preserving, per the banked write lemmas) | **NO — see NE-2** |
| D4 | `encHost_exitPkg`, last conjunct — design note (note:459) | Concl, UNBOUNDED: `∧ ∀ s, StrPkg c.tape (Hb + (24 + s) * (3 * Λ + 3)) Λ 0 0` — decode's hz0 form re-based at (F_out, Λ); an ESTABLISH obligation on the future EncStage4 build (Claude's `exitTail_unsat`) | NEEDS-HYPOTHESIS | BOUNDS, WINDOW-ARITHMETIC | NEW-HYPOTHESIS-UPSTREAM — establishment rides on hzΛ inheritance: hzΛ's bound must be ≥ this conjunct's bound, a cross-statement bound inequality no current draft states; EncStage4 owes the discharge, and the pair (D3, D4) must be bounded together or D4 is unestablishable | VERBATIM-REUSE — as a length fact about the exit tape it is inherited from D3's entry length (length is write-preserved); nothing further owed | **NO — see NE-2** |
| D5 | Decode design note contract — `dev/DECODE-HOST-DESIGN-2026-12-16.md` | No formal tail in the note: the contract is prose ("enough consecutive clean windows (5 + 5k for a k-frame stack)") — a bounded reach in prose. The implemented H0 (24 named packages + `hz0`) entered with the DecStage4 build and is counted at A11/A12/B1/B2, not here | NO-TAIL (as written) | — | — | — | — |
| D6 | Region-step order, contract 1 (entry) — `p-vs-np/papers/REGION-STEP-DESIGN-ORDER-FOR-CLAUDE-2026-12-29.md` §1 | Obligation by reference: the block is entered on the capstone's exit forms (B1/B2), so the contract inherits B1/B2's tail status; the design pass is held at Claude's stop until the corrected contracts exist | NEEDS-HYPOTHESIS (by reference to B1/B2) | BOUNDS | follows B1 | follows B1 | yes (follows B1/B2) |
| D7 | Region-step order, contract 2 (exit) — same order, §2 | Obligation: the block's exit must present the strengthened H0E (D1's components, bounded) at the new width Λ, AND, as producer of encode's entry tape, D3's `hzΛ` tail | NEEDS-HYPOTHESIS | H0E, REGION-STEP-EXIT, BOUNDS | NEW-HYPOTHESIS-UPSTREAM — under (a) the exit bound is a function of the block's OUTPUTS (the stepped configuration's stack length and the new width Λ), quantities the entry contract (D6) does not carry; the contract must be drafted to name the bound function of the output | NEW-HYPOTHESIS-UPSTREAM — under (b) the exit owes a tape-length invariant at the new width Λ; the contract must be drafted to carry length across the width change | **NO — see NE-3** |

## Non-equivalence list — sites where (a) and (b) are NOT equivalent

**NE-1 — `decHost4_frameFail` (site A13; inherited by B2's
conclusion and by B3).** Under (a), the tail conjunct's bound
must be a function of the remaining-frame count at the use
site; that quantity is not among the abbrev's parameters
`(Hb ℓ B c0 c)`, so (a) is not expressible at this site
without re-parameterizing the definition and re-stating every
use. Under (b), the replacement is a length fact about
`c.tape.length` — a function of the parameter `c` the abbrev
already has. The two forms differ in kind here, not just in
price: (b) is expressible from the site's own parameters,
(a) is not.

**NE-2 — the F_out tail pair: `hzΛ` (D3, hypothesis side)
and `encHost_exitPkg`'s last conjunct (D4, conclusion side).**
Under (a), the pair carries two bounds and an obligation no
draft states: hzΛ's bound must be at least exitPkg's bound
(24 + 20·k, set by the NEXT decode's reach), or the exit
conjunct cannot be established from the entry hypothesis.
Under (b), a single tape-length invariant discharges both
duties — length is preserved by every write, so what the
producer supplies once at entry is still true at exit, with
no bound inequality to discharge. The obligation structures
differ; the sites are not equivalent under the two forms.

**NE-3 — region-step contract 2 (D7, the step block's
exit).** Under (a), the bound the exit owes is a function of
the block's outputs — the stepped configuration's stack
length and the new cycle width Λ — which the entry contract
(D6) does not name; the contract must be drafted around an
output-dependent bound. Under (b), the exit owes a
tape-length invariant at the new width, a single quantity
carried across the step. The two forms draft this contract
differently; they are not equivalent as contracts.

Every other tail site (A1–A12, B1, B2, D6) is
equivalent-capable: at each, the bound under (a) is a
function of parameters the statement already carries, and
(b) is available at the price of threading a length
hypothesis the statements currently do not carry.

## What the ruling will decide (map, no recommendation)

- **The banked decode chain (A1–A12, B1, B2)** is repairable
  under either form. (a) prices as statement-local edits with
  bounds filled from existing parameters (12 module theorems
  + the capstone pair, plus proof re-verification that the
  103 proof-internal uses stay under the filled bounds);
  (b) prices as a new length hypothesis threaded through the
  same 14 statements and owed by every caller. The chain's
  WINDOW-ARITHMETIC (the 24/44 bases, the 20-per-frame
  stride) is restated under either form.
- **A13 / NE-1 is the only banked site where the forms
  differ in kind.** A ruling for (a) house-wide must still
  carve out frameFail (re-parameterize it, or give it the
  finite-tape conjunct); a ruling for (b) house-wide takes
  frameFail verbatim-shaped.
- **The encode contracts split.** Zone I and Zone II are
  already bounded (D1, D2) and stand under either form. The
  whole encode-side decision is the F_out pair (D3, D4 /
  NE-2): two bounds plus an unstated inequality under (a),
  one length invariant under (b) — with the producer-side
  obligation (the region-step block's formatting/length owe)
  priced differently in the two forms.
- **The region-step contracts (D6, D7)** cannot be drafted
  until the form is chosen: D7 is output-dependent under
  (a) and length-carrying under (b) (NE-3). Claude's design
  pass resumes against whichever contracts the ruling
  produces.
- **Nothing downstream of EncC-2 is blocked by the count
  itself:** the encode chain's built files (Table C) carry
  no tails, and the EncB control table is untouched by the
  choice at every site (ENCB-TABLE flag total: 0). What the
  ruling gates is EncStage4's assembly statement (D3/D4),
  the decode repair, and the region-step drafting — in that
  order of urgency, since EncStage4 is the next build past
  EncC-2.

## Unclassified / limits

No site was left unclassified. Two recorded limits: (1)
EncC2.lean (C7) is a snapshot of an in-flight file — its
classification covers the statements written at snapshot
time; (2) the reach judgments behind the Table A bounds
(a frame step touches only its group and working streams)
are design-record judgments, stated as judgments, not
proved here — the repair campaign that follows the ruling
is where they are verified, proof by proof.
