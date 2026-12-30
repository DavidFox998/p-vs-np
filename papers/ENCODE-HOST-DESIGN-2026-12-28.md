# ENCODE HOST (5j(iii), encode direction) — design note, layout contract, stage decomposition
Written 2026-12-28 by the encode-host design pass (commissioned by
David 2026-12-28 after the encode-host build stopped at the statement
gate, DECSTAGE2-STATUS.md Update 61). Design only: no Lean was built
for this note. Base re-verified before design: module
`worlds/WorldsEvaluator.lean` 44,743,587 bytes, SHA-256 77e1f485…,
6,412 theorems (banked census, Update 58), sorry 0 / native_decide 0;
`dev/DecCap.lean` SHA-256 babecbec… (decode capstone, Updates 59–60).
Every banked fact cited below was read off the module text on disk;
line numbers are the banked module's.

## What the host must compute

`encCfgL` (5d, banked, module line 13838) unfolds as a fixed tree of
`Nat.pair` shells — the exact reverse of the decode tree in
DECODE-HOST-DESIGN-2026-12-16.md §1:

```
encCfgL cfg = pair E (pair M S)
  E = encBits cfg.env        = pair (cfg.env.length) (bitsVal cfg.env)      (line 13697)
  M = encModeL cfg.mode      = pair tag payload    (tag 0: eval code;       (line 13814)
                                                    tag 1: pair 1 (encBool v))
  S = encStackL cfg.stack    = pair k B,  k = cfg.stack.length             (line 13798)
  B = encStackBody cfg.stack                                               (line 13772)
      = pair (encFrameL f₀) (pair (encFrameL f₁) (… (pair (encFrameL f_{k-1}) 0)))
  encFrameL f (line 13717):  kAndL m ↦ pair 0 m;  kOrL m ↦ pair 1 m;
      kNot ↦ pair 2 0;
      kEx/kAll i m σ t ↦ pair tag (pair i (pair m (pair (encBits σ) (encBool t))))
```

Pairing count, worst case per frame 5 (shell + 3 payload chain +
`encBits σ`), plus 1 body pairing per frame, plus 5 fixed (E, M,
S-shell, top-inner, top-outer): **6k + 5 pairings** for a k-frame
stack. The pairing unit is banked: `pairMachine` (line 16556) with
run characterization `pairMachine_run` (line 19925) — inputs
`a, b < 2^ℓ₀` at work width `W = 2ℓ₀ + 2`, output `Nat.pair a b` in
`PairInv` form at width `W`, done state 90 — and its loop form
`pairMachine_rounds` (line 19742). The round trips the host's output
feeds are banked: `decCfgL_encCfgL`, `encCfgL_injective` (lines
13853/13862), `stepCode_encCfgL` (line 13908).

## The six decisions

### 1. The machine — a new standalone host, decHost4's conventions

**Decision.** `encHost` is a new `OMachine`, composed on the
decHost4 pattern (control table + glue owning the exits + shifted
copies of banked cores at fresh bases; cf. `decHost4`'s definition,
line 193076, and the DecCtx core pattern). **Entry state 100000,
done state 95 (acceptState, stable), park state 92 (rejectState,
dormant — see item 6), `queryStates = []`** — decHost4's exact
conventions (`decHost4_acceptState`/`decHost4_rejectState`:
95/92). The pairing unit is `pairMachine` embedded as a sink-dropped
core (`pairCore`, EncCtx below), instantiated at `ℓ₀ := Λ` for
every pairing (item 5), so every pairing window has work width
`W = 2Λ + 2` (`pairMachine_run`'s own width law). Internal site
bases follow decHost4's pattern (control/glue low, sites at fresh
six-digit bases); the exact bases are fixed in the build's
pre-build Update, as decHost4's were — they appear in no statement.

*Banked facts it rests on.* decHost4's constants and composition
form (line 193076); `pairMachine`/`pairMachine_run` (16556/19925);
`shiftMachine` (line 5320) and the `decH4Sites` site pattern;
`copyMachine` (1634) / `xcopyMachine` (24390) as the copy units.

*Alternatives rejected.* (a) A monolithic hand-written table: no
banked transfer lemmas consume it; every banked host is a
composition of cores with glue — a monolith restarts the Det and
run-characterization work the cores already carry. (b) Reusing
decHost4's table with reversed control: decode's table computes
unpairings (sqrt descent); pairing is the odd-addition loop — no
table surgery turns one arithmetic into the other, and DecT4*
sources are frozen besides.

*Consumed by.* The 5j assembly, which glues decode (100000/95/92),
the region-step block, and this host under one convention.

### 2. The entry configuration — fresh entry, packages as hypotheses

**Decision.** The characterization is stated from a **fresh entry
configuration**: any `c` with `c.state = 100000`, `c.head = H`,
whose tape carries the entry packages of §3 as hypotheses — exactly
the house form of `pairMachine_run` and `decHost4_run`. The host
does **not** enter in decHost4's exit configuration.

*Banked facts it rests on.* Every banked host characterization is
stated from a fresh entry configuration described by hypotheses
(`pairMachine_run` line 19925; `decHost4_run` as consumed verbatim
by `decHost4_run_some`, DecCap.lean). The capstone's exit packages
(Update 60) pin the entry packages' *forms and offsets* — that
provenance is kept (§3); what is dropped is the configuration's
identity.

*Alternatives rejected.* Entry = the capstone's exit configuration
(state 95, head at the frameDone position
`H + 20*(3Λ+3) + 20k*(3Λ+3) + 3*(3Λ+3) + 3Λ`): (i) the encode
host's actual predecessor in the 5j loop is the **region-step
block**, not the decode host — chaining encode's entry to decode's
exit state/head forces the step block to restore decode's exit
state and a stack-length-dependent head position exactly, coupling
three machines' internals for no gain; (ii) an entry head that
moves with `k` is a strictly worse contract than `head = H`.

*Consumed by.* The region-step block, whose exit statement must
present exactly an `encHost` entry configuration (its own design
pass fixes how it does so).

### 3. The per-frame entry packages — a new clean package, frameContract's geometry

**Decision.** A new abbrev `encHost_framePkg` (§6, draft):
per frame `f = cfg.stack[j]`, at group base
`Hb_j = (H + 20*(3Λ+3)) + 20*j*(3Λ+3)` — the capstone's frame-group
geometry verbatim (base `H + 20*(3Λ+3)`, stride `20*(3Λ+3)`) —
five `StrPkg` data streams at group offsets **+6, +7, +8, +9, +10**
carrying the unpair components of `encFrameL f`, in order:
(tag, payload); (i, rest₁); (m, rest₂); (encBits σ, encBool t);
(σ.length, bitsVal σ) — all at width Λ, stated unconditionally
(the components are defined for every payload; the frame routine
reads only what its tag needs). All other streams of the group
are don't-care (input scratch; the encoder never reads them).

*Banked facts it rests on.* `encFrameL`'s shells (line 13717) fix
the component tree. `decHost4_frameContract` (line 594435) fixes
the group geometry and puts the one clean data stream at offset
+6: `StrPkg … ((Nat.unpair (Nat.unpair B).1).1)
((Nat.unpair (Nat.unpair B).1).2)` = (tag, payload) of the frame
code. `StrPkg` itself: line 90794.

*Alternatives rejected.* Reusing `decHost4_frameContract` itself
as the entry package: **blocked by its banked form** — it is
decode working residue, keyed on the frame *code* `B` (a
`decB`-chain component of the input code), and most of its twenty
streams carry sqrt-decomposition scratch
(`B − √B·√B` terms, duplicated rest-body codes), not the frame's
fields. The post-step configuration the step block presents has
no `B` and no reason to reproduce decode's scratch. What is
inherited is the geometry and the offset-+6 data slot, not the
abbrev.

*Consumed by.* EncStage2 (the frame routine reads +6…+10) and the
region-step block's exit contract (it must write +6…+10 per
frame group).

### 4. The output form — a SqrtInv preload at width Λ on a fresh tail window, carrying decode's whole entry package

**Decision.** The host's exit establishes, at base
`F_out = F + (6k + 5) * (12W + 12)` (zones in §3;
`W = 2Λ + 2`, `k = cfg.stack.length`):
`SqrtInv cfg'.tape F_out Λ (encCfgL cfg) 1 0`, head `= F_out`,
state 95 stable — **together with the complete entry package of
`decHost4_run` re-based at `(F_out, Λ, encCfgL cfg)`** (the draft
abbrev `encHost_exitPkg`, §6: the SqrtInv plus the B/C/D zero
packages, the four window packages, streams 20–23, and the tail,
exactly decHost4's hypothesis list H0 in conclusion form). The
5j assembly's next decode is then `decHost4_run_some` /
`decHost4_run_none` instantiated at `(H, ℓ, n) := (F_out, Λ,
encCfgL cfg)` with **no glue lemma and no transport piece**.

*Banked facts it rests on.* Decode's entry is SqrtInv-form by its
banked statement (`decHost4_run`'s `hinv : SqrtInv c.tape H ℓ n
1 0`, consumed verbatim in DecCap.lean) — anything else as output
form inserts an unbanked transport on the loop's critical path.
`SqrtInv`: line 9303. The output window sits in the entry tape's
Λ-width zero tail (hypothesis `hzΛ`, §3), so its B/C/D streams
and everything beyond are already in decode-entry form and are
preserved, not manufactured; the output transport writes only
stream A's two tracks.

*Alternatives rejected, with trade-offs.* (a) `StrPkg` output at
a stated offset (the form the entry packages take): cheaper
inside this host — the top pairing already leaves the code in a
package-shaped window — but the assembly then owes a
StrPkg→SqrtInv transport before the next decode; no such
transport is banked at any width, and it would be a fourth piece
on the critical path of both the region-step block and the 5j
re-fire. Rejected: the cost is moved, not removed, and it lands
on pieces not yet designed. (b) SqrtInv preload at width ℓ (the
*previous* cycle's decode width) on a Zone-I-geometry window:
**blocked** — the output code is bounded by `2^Λ`, not `2^ℓ`
(item 5); a width-ℓ preload is unsatisfiable exactly on the
steps where the code has grown, which are the steps L2 is about.
(c) Output left in the final pairing window's `PairInv` form:
that form is pairMachine-internal (its stream-0 preservation
clause is stated against the pairing site's own base); the
assembly would need a PairInv→SqrtInv read-off per cycle —
same defect as (a), smaller.

*Consumed by.* The 5j re-fire (its cycle closes with zero glue:
encode exit ≡ decode entry), and the region-step block
indirectly (the cycle width Λ it must present is the width the
previous encode chose).

### 5. The bounds hypotheses — one fit pair (hΛ, hΛsq) at a free width Λ; nothing of L2 inside

**Decision.** The host is stated at a **free width parameter Λ**
with exactly two numeric hypotheses, the mirror image of
decode's `hn`/`hsq`:
`hfit : encCfgL cfg < 2 ^ Λ` and
`hsq : 2 * Nat.sqrt (encCfgL cfg) + 2 < 2 ^ Λ`,
plus the shape hypotheses `3 ≤ H`, `3 ≤ Λ` (mirroring `hH`/`hℓ`).
**All** entry packages are at width Λ (geometry of §3 with
`3Λ + 3` spacing), and **all** pairing work is at width
`W = 2Λ + 2`. No component-bound hypotheses are needed: every
value the host touches is ≤ `encCfgL cfg` (ledger below), hence
`< 2^Λ` by `hfit`, hence representable on the width-Λ packages
and a legal `pairMachine_run` input at `ℓ₀ := Λ`.

*Why the width is Λ and not the capstone's ℓ — the one place
this note corrects the stop's framing.* Update 61 pinned the
entry packages' provenance at the capstone's width ℓ. That is
**blocked as the loop's contract** by a banked fact: codes grow
during a run (gap analysis §5c(ii): "every push pairs a new
frame code into the stack code"; `stepCL`, line 13456, pushes
`kEx`/`kAll` frames carrying the current env). The post-step
configuration's components are bounded by **its own code**
`encCfgL cfg` — not by the previous cycle's decode width. The
concrete witness is the env: a stepped env's `bitsVal` is
bounded by `2^(length+1)` with `length² ≤ encBits env ≤
encCfgL cfg` (`pair_sq_le_left`, line 23983), i.e. by the code,
with no bound at the old width. A width-ℓ entry statement is
provable in isolation (with `encCfgL cfg < 2^ℓ` as an extra
hypothesis) but the 5j loop cannot discharge that hypothesis on
a growth step. At width Λ every package is satisfiable from
`hfit` alone, and Λ is the cycle width the assembly already
chooses per step. The offsets and forms of Update 60 (count —
new, see §3 — mode at 14, env at 17, frame groups at 20 + 20j,
StrPkg form) are kept verbatim; only the width parameter is Λ.

*The sub-code ledger (banked).* For every entry/intermediate
value `v` below, `v ≤ encCfgL cfg` by iterating
`unpair_fst_le` / `unpair_snd_le` (lines 12298/12305) down the
`encCfgL` tree: env length and `bitsVal env` (components of
`encBits cfg.env`); mode tag/payload; stack count `k`; each
frame's code (a first component of a stack-body sub-pair, the
rest by `unpair_snd_le`); each frame field (i, m, `encBits σ`,
`encBool t`, σ.length, `bitsVal σ`). `pairMachine`'s internal
accumulations are ≤ their final pair value by `pairMachine_run`'s
own statement. Track values at width Λ are `< 2^Λ` when read:
`bitsVal_lowBits_lt` (line 9233).

*What the 5j loop can discharge from banked facts, and what
rides to L2.* Dischargeable at assembly time, today: the
component ledger above (pure unpair arithmetic); `hsq` from
`hfit` whenever `Λ ≥ 4` (pure `Nat.sqrt` arithmetic on
`hfit`); and the **existence** of some Λ for every cfg — from
`pair_eq_of_lt` / `pair_eq_of_ge` (lines ~19899/19907) each
pairing is ≤ (max+1)², so a closed-form bound on `encCfgL cfg`
exists by induction on the tree. That closed form is **not**
polynomial (stack-body nesting gives a `2^(2^k · Λ₀)`-scale
worst case) and this note does not pretend otherwise. Riding
to L2, untouched by this design: (i) a polynomial bound on the
table-step cost of one decode–step–encode cycle as a function
of the current code, and (ii) a polynomial one-step growth
bound on `encCfgL (stepCL c)` in terms of `encCfgL c` (gap
analysis §5c, missing lemma L2, verbatim). The host's statement
takes Λ and (hfit, hsq) as **given**; the uniform polynomial
choice of the Λ-sequence across a run is L2's content, and
nothing in §6's draft assumes it — Λ is a universally quantified
parameter with hypotheses, exactly as ℓ is in `decHost4_run`.

*Consumed by.* The 5j re-fire (supplies Λ, hfit, hsq per cycle)
and L2 (whose statement is about that supply).

### 6. The failure shape — unconditional on the hypotheses; a dormant park

**Decision.** The characterization has **no failure case**:
under the entry hypotheses (which tie every package's values to
`cfg`'s components) the run reaches done state 95, always. The
table nevertheless carries park state 92 as its `rejectState`,
routed from off-contract tag reads (a mode/frame tag the
hypotheses exclude), and the characterization proves it is
never entered — the `pairMachine` precedent verbatim: reject
state 91, "the carry-out error exit, never entered under the
layout contract's bounds" (line 16556 header).

*Banked facts it rests on.* `encCfgL` is total (line 13838) —
unlike `decCfgL`, whose partiality (mode tag ≥ 2, frame tag
≥ 5) is exactly what decHost4's park exists for. Encode reads
values, not codes with tags to validate: the tags in the entry
packages are data the hypotheses already tie to `cfg.mode` /
`cfg.stack[j]`, so tag ∈ {0,1} / {0,…,4} holds by hypothesis,
not by check.

*Alternatives rejected.* A stated park disjunct for malformed
entry packages: there is no banked malformedness predicate on
tapes (`StrPkg` well-formedness is a tape-shape fact — rulers
and guards — not a value a machine can cheaply validate; no
banked validator exists), and building one is a validation
machine this programme has never needed: every banked host
handles off-contract inputs by hypothesis, with at most a
dormant sink.

*Consumed by.* Nobody downstream — which is the point: the 5j
assembly's cycle lemma case-splits on decode's two capstone
cases only.

## Layout contract (the statement the run characterization must prove)

Parameters: base `H` (`3 ≤ H`), width `Λ` (`3 ≤ Λ`), the
configuration `cfg`, `k := cfg.stack.length`, work width
`W := 2 * Λ + 2`. All spacings below are in units of the stream
pitch `3Λ + 3` (Zone I) or `3W + 3` (Zone II) from the zone base.

**Zone I — input region (width Λ, read-only).** Base `H`.
- offset 11: `StrPkg · Λ cfg.stack.length 0` — the **count
  package** (this design's one new Zone-I pin; the counted
  frame iteration needs `k` on a track, and no capstone package
  carries it — in decode's exit `k` appears only inside head
  positions and the far boundary).
- offset 14: mode package `StrPkg · Λ (unpair (encModeL
  cfg.mode)).1 (unpair (encModeL cfg.mode)).2` (Update 60's pin).
- offset 17: env package `StrPkg · Λ (unpair (encBits
  cfg.env)).1 (unpair (encBits cfg.env)).2` (Update 60's pin).
- frame groups at offsets `20 + 20j` (`j < k`): the
  `encHost_framePkg` data streams (+6…+10 within each group);
  all other Zone-I streams don't-care.
- Zone I ends at `F := (H + 20*(3Λ+3)) + (20*k + 24)*(3Λ+3)`
  (decode's far-agreement boundary, same closed form).

**Zone II — pairing windows (width W).** Base `F`. Exactly
`6k + 5` windows of `12W + 12` (four W-streams each), entry form
`StrPkg · W 0 0` on every stream (hypothesis `hzW`, bounded
range). A uniform per-frame routine spends 5 windows (shell +
payload chain, degenerate pairings for tags 0–2 so the count is
exact, not a bound); the body pairing spends 1 per frame; the
fixed 5 are E, M, S-shell, top-inner, top-outer.

**Output window.** Base `F_out := F + (6k + 5) * (12W + 12)`,
in the entry tape's Λ-width zero tail (hypothesis `hzΛ`:
`∀ s, StrPkg · (F_out + s*(3Λ+3)) Λ 0 0`). Exit: §decision 4 —
`SqrtInv · F_out Λ (encCfgL cfg) 1 0`, the re-based decode
entry package (`encHost_exitPkg`), head `F_out`, far agreement
from `F_out + (12Λ + 12)`, state 95 stable.

Entry hypothesis list `H0E` = `hfit, hsq` (§5) + `hc, hh` +
`hcnt, hmode, henv, hframes` (Zone I) + `hzW, hzΛ`. That list,
with `decHost4_run`'s H0, is the whole contract: the step block
owes `H0E`; this host owes `encHost_exitPkg`; decode owes the
rest of the cycle.

## Stage decomposition (in order)

- **EncCtx:** `pairCore` — `pairMachine` with its two sink
  states' entries (90 done / 91 park) dropped, on the
  `unpairCore` pattern — plus `tableSucc_pairCore` /
  `stepDet_pairCore` / `runDet_pairCore` transfers (a core run
  agrees with the whole machine's run while the machine's run
  has not reached a sink). Plus the cross-width copy core:
  stream-to-stream copies between Λ-geometry and W-geometry
  windows from the `copyMachine`/`xcopyMachine` cores, with the
  same transfer trio. This is the embedding unit every encode
  stage consumes (a shifted copy per window, glue owning exits).
- **EncStage1 (scalars):** the pairing-site lemma — one
  EncCtx pairing site at a fresh window: from the window's zero
  form and two value packages, the site run leaves
  `Nat.pair x y` in `PairInv` form at width `W` (the
  `pairMachine_run` consumption, stated once, reused by every
  later stage — the mirror of DecStage1's single-embedding
  characterization). Assembled for the two fixed scalars: the
  env code `E` from the offset-17 package and the mode code `M`
  from the offset-14 package, each left on a stated W-track.
- **EncStage2 (frame routine):** for one frame group `j`: the
  uniform 5-window routine consuming `encHost_framePkg`
  (+6…+10), leaving `encFrameL (cfg.stack[j])` on a stated
  W-track, all other Zone-I streams untouched; tag case split
  inside the routine (tags 0–2 run degenerate pairings). Det +
  run characterization per frame.
- **EncStage3 (stack assembly):** the counted reverse
  iteration — frame codes composed from `j = k − 1` down to `0`
  into `encStackBody cfg.stack` (one body pairing per frame,
  driven by the offset-11 count package; the mirror of
  DecStage4's counted iteration, run backwards), then the shell
  pairing `(k, B)` leaving `encStackL cfg.stack` on a W-track.
- **EncStage4 (top assembly + output):** pair `M` `S`, then
  pair `E` `(pair M S)`, leaving `encCfgL cfg` on the final
  window; the output transport establishing `SqrtInv` at
  `F_out` and the full `encHost_exitPkg`; glue to done state
  95 with stability; `encHost_det` assembled from the stages'
  Det facts. The host characterization `encHost_run` (§6) is
  this stage's assembly theorem — unlike decode, no separate
  capstone piece is needed: the run is keyed on `cfg` from the
  start (the DecCap gap — a run characterization keyed on the
  *function* `decCfgL` — has no encode analogue, since the
  entry is keyed on `cfg` itself).

## Gate form (for the build this note authorizes)
Chained-olean, per David's 2026-12-16 ruling: segments against
the banked oleans (the 6,412-theorem environment plus
DecCap.olean), every segment EXIT=0, then a #print axioms audit
over the full chained environment. No monolith build. Heartbeat
ceiling 8,000,000 per command, never raised.

## Draft target statements (what David's ruling authorizes, verbatim in form)

New dev file `dev/EncHost.lean`, `import auditS4` (plus the
capstone olean), namespace `Worlds`. The machine definition
follows §decision 1 (its table is the build's content; its
interface is fixed here):

```lean
def encHost : OMachine  -- table: control + glue + EncCtx sites (§1)
theorem encHost_queryStates : encHost.queryStates = [] := rfl
theorem encHost_acceptState : encHost.acceptState = 95 := rfl
theorem encHost_rejectState : encHost.rejectState = 92 := rfl
theorem encHost_det : Det encHost
```

```lean
/-- One frame's entry package: the unpair components of
`encFrameL f` on the group's data streams (+6…+10), at
width Λ. `fc` below is `encFrameL f`, written out. -/
abbrev encHost_framePkg (Hb Λ : ℕ) (f : CFrameL) (c : Cfg) : Prop :=
  StrPkg c.tape (Hb + 6 * (3 * Λ + 3)) Λ
      (Nat.unpair (encFrameL f)).1 (Nat.unpair (encFrameL f)).2
  ∧ StrPkg c.tape (Hb + 7 * (3 * Λ + 3)) Λ
      (Nat.unpair (Nat.unpair (encFrameL f)).2).1
      (Nat.unpair (Nat.unpair (encFrameL f)).2).2
  ∧ StrPkg c.tape (Hb + 8 * (3 * Λ + 3)) Λ
      (Nat.unpair (Nat.unpair (Nat.unpair (encFrameL f)).2).2).1
      (Nat.unpair (Nat.unpair (Nat.unpair (encFrameL f)).2).2).2
  ∧ StrPkg c.tape (Hb + 9 * (3 * Λ + 3)) Λ
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (encFrameL f)).2).2).2).1
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (encFrameL f)).2).2).2).2
  ∧ StrPkg c.tape (Hb + 10 * (3 * Λ + 3)) Λ
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (encFrameL f)).2).2).2).1).1
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (encFrameL f)).2).2).2).1).2
```

```lean
/-- The exit package: `decHost4_run`'s entry package H0,
re-based at `(Hb, Λ, n)` — SqrtInv preload plus every zero
package, in conclusion form. (Spelled for Λ; decHost4's H0
is this list at its own (H, ℓ).) -/
abbrev encHost_exitPkg (Hb Λ n : ℕ) (c : Cfg) : Prop :=
  SqrtInv c.tape Hb Λ n 1 0
  ∧ StrPkg c.tape (Hb + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 20 * (3 * Λ + 3)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 21 * (3 * Λ + 3)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 22 * (3 * Λ + 3)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 23 * (3 * Λ + 3)) Λ 0 0
  ∧ ∀ s, StrPkg c.tape (Hb + (24 + s) * (3 * Λ + 3)) Λ 0 0
```

```lean
/-- **Encode host run characterization.** From the fresh
entry configuration carrying cfg's component packages at
width Λ (Zone I), the pairing windows in zero form
(Zone II), and the Λ-zero tail, with the fit pair
(hfit, hsq) for the output code: the run reaches the
stable done state 95 with head at the output window base
and the tape carrying decode's complete entry package
for `encCfgL cfg` at that base and width. -/
theorem encHost_run (O : Oracle) (H Λ : ℕ)
    (hH : 3 ≤ H) (hΛ : 3 ≤ Λ)
    (cfg : CCfgL)
    (hfit : encCfgL cfg < 2 ^ Λ)
    (hsq : 2 * Nat.sqrt (encCfgL cfg) + 2 < 2 ^ Λ)
    (c : Cfg) (hc : c.state = 100000) (hh : c.head = H)
    (hcnt : StrPkg c.tape (H + 11 * (3 * Λ + 3)) Λ
        cfg.stack.length 0)
    (hmode : StrPkg c.tape (H + 14 * (3 * Λ + 3)) Λ
        (Nat.unpair (encModeL cfg.mode)).1
        (Nat.unpair (encModeL cfg.mode)).2)
    (henv : StrPkg c.tape (H + 17 * (3 * Λ + 3)) Λ
        (Nat.unpair (encBits cfg.env)).1
        (Nat.unpair (encBits cfg.env)).2)
    (hframes : ∀ j (hj : j < cfg.stack.length),
        encHost_framePkg
          ((H + 20 * (3 * Λ + 3)) + 20 * j * (3 * Λ + 3)) Λ
          (cfg.stack.get ⟨j, hj⟩) c)
    (hzW : ∀ s, s < 4 * (6 * cfg.stack.length + 5) →
        StrPkg c.tape ((H + 20 * (3 * Λ + 3))
            + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
            + s * (3 * (2 * Λ + 2) + 3)) (2 * Λ + 2) 0 0)
    (hzΛ : ∀ s, StrPkg c.tape ((H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5) * (12 * (2 * Λ + 2) + 12)
          + s * (3 * Λ + 3)) Λ 0 0) :
    ∃ T cfg', runDet O encHost c T = cfg'
      ∧ cfg'.state = 95
      ∧ cfg'.head = (H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5)
            * (12 * (2 * Λ + 2) + 12)
      ∧ encHost_exitPkg ((H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5)
            * (12 * (2 * Λ + 2) + 12)) Λ (encCfgL cfg) cfg'
      ∧ (∀ p, (H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5)
            * (12 * (2 * Λ + 2) + 12)
          + (12 * Λ + 12) ≤ p →
          (cfg'.tape.get? p).getD false = (c.tape.get? p).getD false)
      ∧ ∀ s, (runDet O encHost cfg' s).state = 95
```

State of the claim (unchanged by this note): stage 4 banked
and published at 6,412; decode capstone closed in dev; encode
host designed (this note), not built; File 2 still
conditional; L2 OPEN; pieces 7–9 HELD; no P vs NP solution
claimed.

---

## Amendment 2026-12-28 (David's ruling, 12:36 PST) — RULE OPTION 1: H0E strengthened, mirror of decode's H0

*Append-only amendment. The design text above is untouched; where
this amendment and the text above differ (the Zone I entry
contract only), this amendment governs.*

### The ruling

David's ruling of 2026-12-28 12:36 PST, on the EncStage1 stop
of Update 65 (Zone I travel is not determined by the sparse
H0E), verbatim in substance:

> Amend encode-host design: every Zone I stream carries
> zero-package form except pinned packages (11 count, 14 mode,
> 17 env, frame groups +6…+10 data streams). Exact mirror of
> decode's H0 shape. No don't-care Zone I streams remain in
> H0E. This strengthened H0E is final H0E form region-step
> block owes. Decided together, same ruling. Step block exit
> must present strengthened H0E; no travel spine, no
> navigation prologue. All banked travel machinery applies
> verbatim. EncB control table may now be fixed. Resume
> EncStage1, then stages 2–4 in order, under amended H0E.
> Draft encHost_run hypothesis list updated to strengthened
> H0E; all other decisions, layout offsets, output form,
> bounds Λ/hfit/hsq, failure shape unchanged. Gate unchanged.
> If travel still blocks in contracted territory, STOP name
> stage/layout/stuck goal. No merge/push/tag/mint on build.

### The strengthened H0E (final form)

Zone I (streams at pitch `3Λ + 3` from `H`) is now fully
contracted, in the exact shape of `decHost4_run`'s H0
(individually named hypotheses for the pre-group streams, a
∀-clause for the rest):

- Streams 0–10, 12, 13, 15, 16, 18–23: `StrPkg · Λ 0 0`
  (twenty-one zero packages, individually named `hZ0`…`hZ23`
  in the statement, skipping the pinned streams).
- Stream 11: the count package `hcnt` (as drafted in §6).
- Stream 14: the mode package `hmode` (as drafted).
- Stream 17: the env package `henv` (as drafted).
- Frame groups (`hframes`, as drafted): the pinned data
  streams +6…+10 of each group carry `encHost_framePkg`.
- Frame-group zeros (`hgz`, new): every other stream of
  every frame group carries `StrPkg · Λ 0 0`:
  `∀ j < k, ∀ s < 20, s ∉ {6,7,8,9,10} →
   StrPkg · ((H + 20*(3Λ+3)) + 20*j*(3Λ+3) + s*(3Λ+3)) Λ 0 0`.
- Trailing zeros (`htz`, new): the 24 Zone I streams after
  the last frame group carry `StrPkg · Λ 0 0`:
  `∀ s < 24 → StrPkg · ((H + 20*(3Λ+3))
   + (20 * cfg.stack.length + s) * (3Λ+3)) Λ 0 0`.

No don't-care Zone I stream remains. (Decode's H0 covers its
groups-and-beyond with the single tail clause `hz0` because
decode's frame groups are outputs; encode's groups carry
pinned entry data at +6…+10, so the zeros split into the
per-group clause `hgz` and the trailing clause `htz`. The
shape — named pre-group packages, ∀-clauses beyond — is
decode's.) Zone II (`hzW`) and the output tail (`hzΛ`) are
unchanged from §6.

### The updated `encHost_run` hypothesis list

The draft statement of §6 stands with its Zone I hypotheses
replaced by the following block (everything else — `hH`,
`hΛ`, `hfit`, `hsq`, `hc`, `hh`, the conclusion, `hzW`,
`hzΛ` — verbatim as drafted):

```lean
    (hZ0 : StrPkg c.tape (H + 0 * (3 * Λ + 3)) Λ 0 0)
    (hZ1 : StrPkg c.tape (H + 1 * (3 * Λ + 3)) Λ 0 0)
    (hZ2 : StrPkg c.tape (H + 2 * (3 * Λ + 3)) Λ 0 0)
    (hZ3 : StrPkg c.tape (H + 3 * (3 * Λ + 3)) Λ 0 0)
    (hZ4 : StrPkg c.tape (H + 4 * (3 * Λ + 3)) Λ 0 0)
    (hZ5 : StrPkg c.tape (H + 5 * (3 * Λ + 3)) Λ 0 0)
    (hZ6 : StrPkg c.tape (H + 6 * (3 * Λ + 3)) Λ 0 0)
    (hZ7 : StrPkg c.tape (H + 7 * (3 * Λ + 3)) Λ 0 0)
    (hZ8 : StrPkg c.tape (H + 8 * (3 * Λ + 3)) Λ 0 0)
    (hZ9 : StrPkg c.tape (H + 9 * (3 * Λ + 3)) Λ 0 0)
    (hZ10 : StrPkg c.tape (H + 10 * (3 * Λ + 3)) Λ 0 0)
    (hcnt : StrPkg c.tape (H + 11 * (3 * Λ + 3)) Λ
        cfg.stack.length 0)
    (hZ12 : StrPkg c.tape (H + 12 * (3 * Λ + 3)) Λ 0 0)
    (hZ13 : StrPkg c.tape (H + 13 * (3 * Λ + 3)) Λ 0 0)
    (hmode : StrPkg c.tape (H + 14 * (3 * Λ + 3)) Λ
        (Nat.unpair (encModeL cfg.mode)).1
        (Nat.unpair (encModeL cfg.mode)).2)
    (hZ15 : StrPkg c.tape (H + 15 * (3 * Λ + 3)) Λ 0 0)
    (hZ16 : StrPkg c.tape (H + 16 * (3 * Λ + 3)) Λ 0 0)
    (henv : StrPkg c.tape (H + 17 * (3 * Λ + 3)) Λ
        (Nat.unpair (encBits cfg.env)).1
        (Nat.unpair (encBits cfg.env)).2)
    (hZ18 : StrPkg c.tape (H + 18 * (3 * Λ + 3)) Λ 0 0)
    (hZ19 : StrPkg c.tape (H + 19 * (3 * Λ + 3)) Λ 0 0)
    (hZ20 : StrPkg c.tape (H + 20 * (3 * Λ + 3)) Λ 0 0)
    (hZ21 : StrPkg c.tape (H + 21 * (3 * Λ + 3)) Λ 0 0)
    (hZ22 : StrPkg c.tape (H + 22 * (3 * Λ + 3)) Λ 0 0)
    (hZ23 : StrPkg c.tape (H + 23 * (3 * Λ + 3)) Λ 0 0)
    (hframes : ∀ j (hj : j < cfg.stack.length),
        encHost_framePkg
          ((H + 20 * (3 * Λ + 3)) + 20 * j * (3 * Λ + 3)) Λ
          (cfg.stack.get ⟨j, hj⟩) c)
    (hgz : ∀ j (hj : j < cfg.stack.length) (s : ℕ),
        s < 20 → s ≠ 6 → s ≠ 7 → s ≠ 8 → s ≠ 9 → s ≠ 10 →
        StrPkg c.tape ((H + 20 * (3 * Λ + 3))
          + 20 * j * (3 * Λ + 3) + s * (3 * Λ + 3)) Λ 0 0)
    (htz : ∀ s, s < 24,
        StrPkg c.tape ((H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + s) * (3 * Λ + 3)) Λ 0 0)
```

### Consequences (fixed by this ruling)

- **Travel.** Every Zone I stream now carries a package
  (pinned or zero), so the banked ruler-guided travel
  machinery (the walkR/walkL control blocks and their run
  lemmas, on the `decHost4_walkR_run` pattern) applies
  verbatim across all of Zone I, exactly as in decode. The
  Update 65 blocker — no milepost in don't-care territory —
  is removed by contract, not by new machinery: no travel
  spine, no navigation prologue (both expressly excluded).
- **The step block's debt.** This strengthened H0E is the
  FINAL form of the encode entry contract. The region-step
  block's exit statement must present exactly this list
  (decided together, in this same ruling): its exit
  configuration carries every Zone I stream in pinned or
  zero-package form, at the cycle width Λ it presents.
- **Unchanged.** Decisions 1–6 of the note stand as written
  except as the Zone I contract is amended here: layout
  offsets, the output form (SqrtInv at `F_out` plus the full
  `encHost_exitPkg`), the bounds (free Λ, `hfit`/`hsq` only,
  nothing of L2 inside), the failure shape (unconditional,
  park 92 dormant), the site bases of Update 63, and the
  stage order EncCtx → EncStage1 → EncStage2 → EncStage3 →
  EncStage4.

State of the claim (unchanged by this amendment): stage 4
banked and published at 6,412; decode capstone closed in
dev; encode host designed as amended here, build resumed
under this ruling; File 2 still conditional; L2 OPEN;
pieces 7–9 HELD; no P vs NP solution claimed.

---

## Amendment 2026-12-28 (David's ruling, 15:16 PST) — RULE UPDATE 70 OPTION (c): consumption re-ordered

*Append-only amendment. The design text above and the
12:36 amendment are untouched; where this amendment and
the text above differ (the stage decomposition's ORDER
only), this amendment governs. H0E as amended at 12:36
stands, not reopened.*

### The ruling

David's ruling of 2026-12-28 15:16 PST, on the Update 70
stop (the E/M assemblies' Zone I → Zone II transports
cross pinned frame-group data streams, and the fixed
mechanism set — the zero-restoring brigade and the
banked copy cores — has no lossless crossing of a live
two-track package), verbatim in substance:

> Frames first, decreasing j, crossings traverse only
> dead groups. E/M deliveries after, across dead frame
> groups, streams 14/17 to Zone II windows 0/1. Top
> pairings last in EncStage4. Amend stage decomposition
> only. H0E as amended Update 66 stands, not reopened.
> No save/restore crossing, no delivery lane, no
> relocated scalar pairings. EncC resumes under this
> ruling. Gate unchanged.

### The re-ordered stage decomposition

The stage decomposition of §"Stage decomposition" is
re-ordered as follows; every stage's content, the
layout, the window arithmetic (E = window 0, M =
window 1, frame j at windows 2+5j…6+5j, body pairings
at 2+5k+(k−1−j), shell at 6k+2, top-inner at 6k+3,
top-outer at 6k+4; total 6k+5), the output form, the
bounds, and the failure shape are exactly as designed:

1. **Frame routine first** (was EncStage2): the uniform
   5-window routine runs for j = k − 1 down to 0,
   consuming each frame group's `encHost_framePkg` and
   leaving `encFrameL (cfg.stack[j])` on its window's
   stated W-track. Decreasing j is load-bearing: frame
   j's transports cross groups j+1…k−1, which this order
   has already consumed — dead groups, whose streams no
   later step reads (the run characterization owes no
   Zone I final state).
2. **E/M scalar assemblies second** (was EncStage1):
   E from the offset-17 package to window 0 and M from
   the offset-14 package to window 1, delivered across
   the now-dead frame groups by the restoring brigade,
   each left as a `PairInv` at its window. The
   pairing-site lemma (the EncCtx pairing site,
   consuming `pairCore_run_full`) is stated once and
   reused by this stage and all below, as designed.
3. **Stack assembly third** (was EncStage3): the
   counted reverse iteration, body pairings composing
   the frame codes into `encStackBody cfg.stack`, then
   the shell pairing (k, B) leaving `encStackL
   cfg.stack`; driven by the offset-11 count package,
   which no transport ever crosses, so it reads live.
4. **EncStage4 last** (unchanged): the top pairings
   (pair M S, then pair E (pair M S)), the output
   transport establishing `SqrtInv` at `F_out` and the
   full `encHost_exitPkg`, glue to the stable done
   state 95, and `encHost_run` — its hypothesis list
   exactly the strengthened H0E of the 12:36 amendment.

### Why the re-ordering is sound (the ruling's basis)

The Update 70 gap was a liveness fact, not a mechanism
gap: the restoring brigade restores crossed streams to
zero form, which is destructive exactly on streams
still owed to a later consumer. Under the new order no
transport ever crosses a live stream: frame transports
cross dead groups and trailing zeros; the E/M
transports cross only dead groups; Zone II transports
cross zero-form or consumed streams; head travel was
never blocked (Update 66). No new mechanism is
introduced — no save/restore crossing, no delivery
lane, no relocated pairings (all expressly excluded by
the ruling).

State of the claim (unchanged by this amendment):
stage 4 banked and published at 6,412; decode capstone
closed in dev; EncCtx/EncC0/EncB closed in dev; encode
host build resumed under this ruling in the re-ordered
decomposition; File 2 still conditional; L2 OPEN;
pieces 7–9 HELD; no P vs NP solution claimed.

---

## Amendment 2026-12-29 (David's ruling, 14:52 PST) — RULE TAIL-FORM (b): the F_out pair in finite-tape form (census D3/D4)

*Append-only amendment. The design text above and the
2026-12-28 amendments are untouched; where this amendment
and the text above differ (the two tail lines of the draft
`encHost_run` / `encHost_exitPkg` only), this amendment
governs.*

### The ruling

David's ruling of 2026-12-29 14:52 PST (RULE TAIL-FORM
(b), banked as Update 95 in `DECSTAGE2-STATUS.md`, on Tail
Census Update 92), in substance: **finite-tape form
house-wide; no split; (a) bounded tail not adopted at any
site.** Repair item 1 of the ruling: the EncStage4 assembly
statement first — census sites **D3** (`hzΛ`) and **D4**
(`encHost_exitPkg`'s last conjunct) are drafted in length
form here. Sites D1 (H0E Zone I components) and D2 (`hzW`)
stand bounded as written and are NOT restated; the EncB
control table is untouched (0 census sites).

Why these two lines had to change: as drafted, both are
unbounded `∀ s, StrPkg` families — `hzΛ` over every stream
past `F_out`, the exitPkg conjunct over every stream past
`Hb + 24·(3Λ+3)`. On a finite `List Bool` tape they are
unsatisfiable at every Λ ≥ 1 (the catch of Update 90T):
`hzΛ` could never be supplied by a producer, and the
exitPkg conjunct could never be established.

### The replacement form — one length invariant

Writes in this model are `List.set?`-based and
length-preserving (the banked write lemmas; census D3's
recorded basis). A run therefore preserves tape length
exactly: entry length = exit length. The pair (D3, D4) is
replaced by ONE length invariant threaded through the
statement — the entry hypothesis `hzΛ` supplies the length
once, and the exitPkg conjunct is the same fact read at the
exit tape. No cross-statement bound inequality is owed
(census NE-2 is discharged by this form, which is why the
ruling chose it).

The reached extent is the next decode's reach past
`F_out`, fixed by census D3's recorded judgment: 24 streams
plus 20 per frame of the configuration the next decode
recovers — which is `cfg` itself (the round trip
`decCfgL_encCfgL` is banked), so the count is
`24 + 20 * cfg.stack.length` streams at pitch `3Λ + 3`.
Below, `F_out` names the draft statement's output-window
base expression, spelled inline in the statement as
drafted:

```
F_out := (H + 20 * (3 * Λ + 3))
       + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
       + (6 * cfg.stack.length + 5) * (12 * (2 * Λ + 2) + 12)
```

### What changes — exactly two lines, names kept

1. **D3 — hypothesis `hzΛ`** in `encHost_run`: the
   unbounded family
   `∀ s, StrPkg c.tape (F_out + s * (3 * Λ + 3)) Λ 0 0`
   is replaced by the length hypothesis
   `F_out + (24 + 20 * cfg.stack.length) * (3 * Λ + 3) ≤ c.tape.length`.
   The name `hzΛ` is kept; downstream references survive.
2. **D4 — the last conjunct of `encHost_exitPkg`**: the
   unbounded family
   `∀ s, StrPkg c.tape (Hb + (24 + s) * (3 * Λ + 3)) Λ 0 0`
   is replaced by the length fact
   `∀ S, decStackL n = some S → Hb + (24 + 20 * S.length) * (3 * Λ + 3) ≤ c.tape.length`.
   (`decStackL` is the module's banked stack projection;
   at the `encHost_run` application `n = encCfgL cfg` and
   `S = cfg.stack` by the banked round trips, so the
   conjunct is exactly D3's invariant at the exit tape,
   inherited — nothing further is owed to establish it.
   The `decCfgL n = some cfg'` phrasing is interchangeable
   by the banked projections; the build takes either.)
3. Prose only: the draft's doc comment for `encHost_run`
   said "and the Λ-zero tail"; it reads "and the Λ length
   invariant" in the restated statement below. No other
   word of the statement, the abbrev, or their doc
   comments changes.

Everything else — binder order, the `hH`/`hΛ`/`hfit`/`hsq`
bounds, the strengthened H0E block of the 2026-12-28 12:36
amendment (`hZ0`…`hZ23`, `hcnt`, `hmode`, `henv`,
`hframes`, `hgz`, `htz`), `hzW`, and the conclusion — is
verbatim as drafted and amended.

### The restated `encHost_exitPkg` (D4 line marked)

```lean
/-- The exit package: `decHost4_run`'s entry package H0,
re-based at `(Hb, Λ, n)` — SqrtInv preload plus every zero
package, in conclusion form. (Spelled for Λ; decHost4's H0
is this list at its own (H, ℓ).) -/
abbrev encHost_exitPkg (Hb Λ n : ℕ) (c : Cfg) : Prop :=
  SqrtInv c.tape Hb Λ n 1 0
  ∧ StrPkg c.tape (Hb + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 2 * (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 3 * (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12) + 3 * Λ + 3) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12) + 6 * Λ + 6) Λ 0 0
  ∧ StrPkg c.tape (Hb + 4 * (12 * Λ + 12) + 9 * Λ + 9) Λ 0 0
  ∧ StrPkg c.tape (Hb + 20 * (3 * Λ + 3)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 21 * (3 * Λ + 3)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 22 * (3 * Λ + 3)) Λ 0 0
  ∧ StrPkg c.tape (Hb + 23 * (3 * Λ + 3)) Λ 0 0
  ∧ (∀ S, decStackL n = some S →
      Hb + (24 + 20 * S.length) * (3 * Λ + 3)
        ≤ c.tape.length)   -- D4: length form (Update 95)
```

### The restated `encHost_run` (D3 line marked)

```lean
/-- **Encode host run characterization.** From the fresh
entry configuration carrying cfg's component packages at
width Λ (Zone I), the pairing windows in zero form
(Zone II), and the Λ length invariant, with the fit pair
(hfit, hsq) for the output code: the run reaches the
stable done state 95 with head at the output window base
and the tape carrying decode's complete entry package
for `encCfgL cfg` at that base and width. -/
theorem encHost_run (O : Oracle) (H Λ : ℕ)
    (hH : 3 ≤ H) (hΛ : 3 ≤ Λ)
    (cfg : CCfgL)
    (hfit : encCfgL cfg < 2 ^ Λ)
    (hsq : 2 * Nat.sqrt (encCfgL cfg) + 2 < 2 ^ Λ)
    (c : Cfg) (hc : c.state = 100000) (hh : c.head = H)
    (hZ0 : StrPkg c.tape (H + 0 * (3 * Λ + 3)) Λ 0 0)
    (hZ1 : StrPkg c.tape (H + 1 * (3 * Λ + 3)) Λ 0 0)
    (hZ2 : StrPkg c.tape (H + 2 * (3 * Λ + 3)) Λ 0 0)
    (hZ3 : StrPkg c.tape (H + 3 * (3 * Λ + 3)) Λ 0 0)
    (hZ4 : StrPkg c.tape (H + 4 * (3 * Λ + 3)) Λ 0 0)
    (hZ5 : StrPkg c.tape (H + 5 * (3 * Λ + 3)) Λ 0 0)
    (hZ6 : StrPkg c.tape (H + 6 * (3 * Λ + 3)) Λ 0 0)
    (hZ7 : StrPkg c.tape (H + 7 * (3 * Λ + 3)) Λ 0 0)
    (hZ8 : StrPkg c.tape (H + 8 * (3 * Λ + 3)) Λ 0 0)
    (hZ9 : StrPkg c.tape (H + 9 * (3 * Λ + 3)) Λ 0 0)
    (hZ10 : StrPkg c.tape (H + 10 * (3 * Λ + 3)) Λ 0 0)
    (hcnt : StrPkg c.tape (H + 11 * (3 * Λ + 3)) Λ
        cfg.stack.length 0)
    (hZ12 : StrPkg c.tape (H + 12 * (3 * Λ + 3)) Λ 0 0)
    (hZ13 : StrPkg c.tape (H + 13 * (3 * Λ + 3)) Λ 0 0)
    (hmode : StrPkg c.tape (H + 14 * (3 * Λ + 3)) Λ
        (Nat.unpair (encModeL cfg.mode)).1
        (Nat.unpair (encModeL cfg.mode)).2)
    (hZ15 : StrPkg c.tape (H + 15 * (3 * Λ + 3)) Λ 0 0)
    (hZ16 : StrPkg c.tape (H + 16 * (3 * Λ + 3)) Λ 0 0)
    (henv : StrPkg c.tape (H + 17 * (3 * Λ + 3)) Λ
        (Nat.unpair (encBits cfg.env)).1
        (Nat.unpair (encBits cfg.env)).2)
    (hZ18 : StrPkg c.tape (H + 18 * (3 * Λ + 3)) Λ 0 0)
    (hZ19 : StrPkg c.tape (H + 19 * (3 * Λ + 3)) Λ 0 0)
    (hZ20 : StrPkg c.tape (H + 20 * (3 * Λ + 3)) Λ 0 0)
    (hZ21 : StrPkg c.tape (H + 21 * (3 * Λ + 3)) Λ 0 0)
    (hZ22 : StrPkg c.tape (H + 22 * (3 * Λ + 3)) Λ 0 0)
    (hZ23 : StrPkg c.tape (H + 23 * (3 * Λ + 3)) Λ 0 0)
    (hframes : ∀ j (hj : j < cfg.stack.length),
        encHost_framePkg
          ((H + 20 * (3 * Λ + 3)) + 20 * j * (3 * Λ + 3)) Λ
          (cfg.stack.get ⟨j, hj⟩) c)
    (hgz : ∀ j (hj : j < cfg.stack.length) (s : ℕ),
        s < 20 → s ≠ 6 → s ≠ 7 → s ≠ 8 → s ≠ 9 → s ≠ 10 →
        StrPkg c.tape ((H + 20 * (3 * Λ + 3))
          + 20 * j * (3 * Λ + 3) + s * (3 * Λ + 3)) Λ 0 0)
    (htz : ∀ s, s < 24 →
        StrPkg c.tape ((H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + s) * (3 * Λ + 3)) Λ 0 0)
    (hzW : ∀ s, s < 4 * (6 * cfg.stack.length + 5) →
        StrPkg c.tape ((H + 20 * (3 * Λ + 3))
            + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
            + s * (3 * (2 * Λ + 2) + 3)) (2 * Λ + 2) 0 0)
    (hzΛ : (H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5)
            * (12 * (2 * Λ + 2) + 12)
          + (24 + 20 * cfg.stack.length) * (3 * Λ + 3)
          ≤ c.tape.length) :   -- D3: length form (Update 95)
    ∃ T cfg', runDet O encHost c T = cfg'
      ∧ cfg'.state = 95
      ∧ cfg'.head = (H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5)
            * (12 * (2 * Λ + 2) + 12)
      ∧ encHost_exitPkg ((H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5)
            * (12 * (2 * Λ + 2) + 12)) Λ (encCfgL cfg) cfg'
      ∧ (∀ p, (H + 20 * (3 * Λ + 3))
          + (20 * cfg.stack.length + 24) * (3 * Λ + 3)
          + (6 * cfg.stack.length + 5)
            * (12 * (2 * Λ + 2) + 12)
          + (12 * Λ + 12) ≤ p →
          (cfg'.tape.get? p).getD false = (c.tape.get? p).getD false)
      ∧ ∀ s, (runDet O encHost cfg' s).state = 95
```

Note on `htz` above: the 2026-12-28 12:36 amendment's
block writes its bounded clause as `∀ s, s < 24, …`
(comma for the implication); it is reproduced here in the
house `→` spelling with identical meaning. D1 stands
untouched either way — this is a spelling normalization in
the restated copy, not a contract change.

### Status of this statement

The restated `encHost_run` (with the restated
`encHost_exitPkg`) is the **PINNED TARGET** for EncD,
EncE, and the EncStage4 assembly: those builds target
exactly this statement. Per the ruling, census reach
judgments are verified proof by proof in the repair: a
build-time discovery that a proof use exceeds the length
reach stated here is a STOP — name site / layout / stuck
goal — never a silent widening of `hzΛ` or of the exitPkg
conjunct. No formatting machinery is commissioned by this
form: the producer of encode's entry tape (the region-step
block, contracts D6/D7) owes LENGTH — tape length at least
the reached extent — not formatted zero packages beyond
reach. Open drafting items: none — both extent expressions
are fixed by census D3/D4 and the banked round trips.

State of the claim (unchanged by this amendment): stage 4
banked and published at 6,412; decode capstone closed in
dev (its run theorems under decode repair, ruling item 2);
encode host designed as amended here; File 2 still
conditional; L2 OPEN; pieces 7–9 HELD; no P vs NP solution
claimed.
