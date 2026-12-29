# ORDER FOR CLAUDE — Region-step block: DESIGN PASS

Written by Talitha, 2026-12-29, on David Fox's word (03:48 PST:
"Build EncC-2 here; Claude takes the design pass"). This is a
design commission, not a build: the deliverable is a design note.
Talitha gates the note against the banked record; David rules on
any decision the note cannot settle from the record. Nothing in
this pass writes Lean.

## Where this piece sits

The Worlds evaluator runs a cycle: **decode** (decHost4 turns a
configuration code `n` into tape packages of the configuration
`decCfgL n`) → **region-step** (apply one `stepCL` step to the
configuration, on tape) → **encode** (encHost turns the stepped
configuration back into its code `encCfgL cfg'`) → decode again.
Decode is banked and its capstone is closed; encode is built and
gating now. The region-step block is the next piece, and it has
never been designed. Your note is its design.

`stepCL` itself is banked in the module (the code-level evaluator's
single-step function on configurations: mode dispatch, frame
push/pop for the quantifier cases, environment update). The block
you design is the *tape machine* that performs one `stepCL` step on
the packaged configuration.

## Fixed contracts — NOT open for redesign

Mark every decision in your note with exactly one of:
**FIXED-BY-RULING** (settled by David; design inside it),
**DESIGNED** (your decision, argued from the record), or
**OPEN-WITH-NAME** (cannot be settled from the record; name it,
state what would settle it, do not paper over it).

1. **Entry form.** The block is entered on decode's exit packages:
   the capstone's exit forms (`decHost4_run_some` /
   `decHost4_run_none` in `dev/DecCap.lean`) — per-frame contracts,
   the mode package at offset 14, the env package at offset 17, at
   the cycle's width ℓ. On the `none` (malformed code) branch there
   is no step to take; your design says what the block does there
   (decode has already parked at its FAIL state — say whether the
   step block is even entered, and if so in what form).
2. **Exit form.** The block's exit must present the **strengthened
   H0E** — encode's entry contract as amended 2026-12-28 (Update
   66): every Zone I stream at the (possibly new) cycle width Λ
   either pinned (count 11, mode 14, env 17, frame data +6…+10) or
   zero-package, including the in-group zeros and the 24-stream
   tail. David's ruling, verbatim in substance: "Step block exit
   must present strengthened H0E." This is the contract that makes
   the next encode instantiation glue-free.
3. **Encode's forms.** encHost's entry (fresh configuration, state
   100000, head = H, packages as hypotheses) and exit
   (`encHost_exitPkg`: SqrtInv preload of the new code at F_out,
   width Λ, plus decode's full entry package re-based there) are
   banked design — your note consumes them, never revises them.
4. **Width.** The stepped configuration's code can exceed the entry
   width's bound (codes grow on push steps). Your design states
   where the exit width Λ comes from and what hypotheses the run
   characterization carries. It may NOT assume `encCfgL cfg' < 2^ℓ`
   at the entry width — that hypothesis is undischargeable on
   growth steps (the encode design's §5c(ii) finding).
5. **L2 stays out.** The per-step table cost and the one-step code
   growth bound, in polynomial form, belong to L2. Your design may
   name exactly what it needs from L2 (as OPEN-WITH-NAME items);
   it must not state, assume, or smuggle a polynomial bound.
6. **House gate shape.** Any machine you design follows the house
   conventions the decode/encode hosts established: deterministic
   table machine, explicit entry/done/park states, Det + full run
   characterization keyed on the configuration (here: on
   `stepCL cfg`), packages in the established StrPkg/SqrtInv forms,
   Axiom-Zero provability at the v4.12.0 pin (no `sorry`, no
   `native_decide`, no axiom beyond propext / Classical.choice /
   Quot.sound in anything the design projects).

## What the design must decide (the six decisions, encode-note shape)

1. **Machine** — one composed host or a small family; entry, done,
   and park states (numbers are yours to propose; they must not
   collide with decode's or encode's allocations — the records
   name theirs).
2. **Entry** — how the block takes decode's exit configuration:
   in place at decode's exit head/state, or a fresh entry
   configuration with the packages as hypotheses (the encode
   precedent) — argue from what the consumers need.
3. **The step itself** — how each `stepCL` case is executed on the
   packages: mode dispatch; the frame operations (push of kEx/kAll
   frames carrying the current env, pop/return, per-frame field
   updates); the env update. Name the banked machinery each case
   composes (cores, walks, copies already gated in the module or
   the encode chain), and name anything genuinely new as
   OPEN-WITH-NAME or as a designed new core with its contract.
4. **Output form** — the exit packages, stream by stream, matching
   contract 2 exactly; where scratch lives and how it is zeroed or
   quarantined so the exit form holds.
5. **Bounds hypotheses** — the exact hypothesis list of the draft
   run characterization (widths, fits, headroom), each one marked
   dischargeable-from-banked-facts or OPEN-WITH-NAME (L2).
6. **Failure shape** — what happens on each degenerate input
   (empty stack, malformed-mode tag reaching the block, k = 0):
   park, pass-through, or excluded-by-hypothesis — argued per case.

Plus: the **layout contract** (zones, offsets, strides, in the
encode note's style) and a **piece decomposition** (named pieces
in build order, each with its statement's role), ending with the
**draft target statements in full** — the machine definition's
shape and the run characterization (`stepHost_run`-form: entry
packages for `cfg` → done state with exit packages for
`stepCL cfg`, far-tape agreement, stability) stated completely
enough to be built from without re-design.

## Inputs

Read these before designing; every banked fact you cite must be
checkable against them by file and name:

- The amended encode-host design note
  (`ENCODE-HOST-DESIGN-2026-12-28.md`, as amended 2026-12-28/29 —
  the copy staged with this order is current: 37,805 B, SHA-256
  `faa3bc2be6fc0d37…`). Its §5 gap analysis and the Update 66
  amendment (strengthened H0E, at the note's end) are load-bearing
  for contracts 2 and 4.
- The decode-host design (`dev/DECODE-HOST-DESIGN-2026-12-16.md`)
  and the capstone record (Update 60 in DECSTAGE2-STATUS.md) for
  decode's exit forms.
- `stepCL` and its banked theory: module
  `worlds/WorldsEvaluator.lean` (6,412 theorems, SHA-256
  `77e1f485…`), the 5e/5i sections (stepCL, encCfgL/decCfgL,
  stepCode) — cited by theorem name in your note.

If a file named here is not in what you were handed, say so and
stop — do not reconstruct it from this summary.

## Deliverable and DONE criterion

One file: `REGION-STEP-DESIGN-2026-12-29.md`, in the encode note's
shape (blocked choices first, the six decisions, layout contract,
piece decomposition, draft statements in full). DONE = the note
exists, every decision carries its FIXED-BY-RULING / DESIGNED /
OPEN-WITH-NAME mark, every cited banked fact names its file and
theorem, and the draft run characterization's hypothesis list is
complete. Talitha gates it against the record and brings David the
OPEN-WITH-NAME items for ruling. No Lean, no builds, no banking —
design only.
