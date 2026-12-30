# ADDENDUM — Region-step contracts 1 and 2 in LENGTH FORM (2026-12-29)

Addendum to `papers/REGION-STEP-DESIGN-ORDER-FOR-CLAUDE-2026-12-29.md`
(the region-step design commission; repo copy at
`p-vs-np/papers/`, commit `d3d8d07` as redacted at
`e4bcbb1`). Written by Talitha, 2026-12-29, under **RULE
TAIL-FORM (b) — FINITE-TAPE FORM HOUSE-WIDE** (David's
ruling, 2026-12-29 14:52 PST; banked as Update 95 in
`DECSTAGE2-STATUS.md`; repair item 3 of the ruling).
Census sites: **D6** (contract 1, entry) and **D7**
(contract 2, exit) of `TAIL-CENSUS-2026-12-29.md`
(Update 92).

This addendum supersedes the original order's contract 1
and contract 2 **tail language** wherever the two conflict.
Everything else in the original order — contracts 3–6, the
six-decision structure, the layout/piece-decomposition
requirements, the input list, the deliverable and DONE
criterion — stands unchanged.

## Why the tail language changed

The original contracts inherited decode's tail form: the
capstone's exit packages (contract 1) carried the
unbounded hypothesis `hz0`
(`∀ s, StrPkg tape (H + (24 + s) * (3ℓ + 3)) ℓ 0 0`), and
the block's exit, as producer of encode's entry tape
(contract 2), owed encode's unbounded output tail `hzΛ`.
On a finite `List Bool` tape both families are
unsatisfiable at every width ≥ 1 (Update 90T; Claude's
design-pass stop). Under RULE TAIL-FORM (b) both are
replaced by tape-length facts. No bounded-tail (`∀ s < N`)
form is adopted at any site.

## Contract 1 (ENTRY) — redrafted

**FIXED-BY-RULING.** The block is entered on decode's exit
packages: the capstone's exit forms (`decHost4_run_some` /
`decHost4_run_none` in `dev/DecCap.lean`) — per-frame
contracts, the mode package at offset 14, the env package
at offset 17, at the cycle's width ℓ — **with the `hz0`
tail replaced by decode's exit length invariant**: the
entry tape's length is at least decode's reached extent at
`(H, ℓ, cfg)`, in exactly the form the decode repair
(ruling item 2, census sites B1/B2) states it at
`decHost4_run_some` / `decHost4_run_none`. The design pass
consumes the repaired B1/B2 forms by name; it does not
draft its own entry length expression, and it owes no
formatted zero packages at entry streams beyond decode's
reach — length is the whole of the tail obligation at
entry.

On the `none` (malformed code) branch there is no step to
take; the treatment is **unchanged from the original
order** (decode has already parked at its FAIL state — the
design says whether the step block is even entered, and if
so in what form).

## Contract 2 (EXIT) — redrafted

**FIXED-BY-RULING.** The block's exit must present:

1. The **strengthened H0E** at the (possibly new) cycle
   width Λ — encode's entry contract as amended 2026-12-28
   (Update 66): every Zone I stream either pinned (count
   11, mode 14, env 17, frame data +6…+10) or zero-package,
   including the in-group zeros (`hgz`) and the 24-stream
   trailing clause (`htz`). These components are already
   bounded as written (census D1) and are **unchanged** by
   this addendum. David's ruling stands verbatim in
   substance: "Step block exit must present strengthened
   H0E."
2. **PLUS the carried length invariant** (this is the
   redraft): the exit tape's length is at least the extent
   the next encode reaches, in the form the amended
   `encHost_run` will demand of its entry tape — census
   D3's `hzΛ` in length form, computed at the stepped
   configuration `cfg' = stepCL cfg` and the exit width Λ:
   the next encode's output-window base `F_out` (at its
   entry base, Λ, and `cfg'.stack.length`) plus
   `(24 + 20 * cfg'.stack.length) * (3Λ + 3)`. One length
   quantity is threaded across the width change: writes in
   this model are `List.set?`-based and length-preserving,
   so the tape length the block receives at entry (at width
   ℓ, under contract 1's invariant) and the tape length it
   presents at exit (at width Λ) are the same quantity, and
   the exit obligation is that this quantity meets the next
   encode's reached extent. No bound-inequality obligation
   arises (census NE-3 is discharged by this form), and **no
   formatted zero packages are owed beyond reach: the
   producer owes length, not content at unreached streams**
   (Update 95, point 5).

One consequence for the design: contract 3 of the original
order names `encHost_exitPkg` among encode's banked forms
the design consumes. Consume it in its current shape — its
last conjunct is the length fact of the design note's
2026-12-29 amendment (census D4), not the re-based `∀ s`
tail the original order's summary described.

## What the design pass does with this

The six decisions are unchanged, but decisions 2 (entry),
4 (output form), and 5 (bounds hypotheses) are now drafted
against the length-form contracts above: the draft
`stepHost_run` carries the entry length invariant as a
hypothesis and the exit length invariant as a conclusion,
each cited to B1/B2 (entry side) and D3 (exit side) by
name. Where the design needs a length the contracts do not
supply, that is an OPEN-WITH-NAME item in the note, as
before — never a quietly assumed bound, and never a
formatted tail.
