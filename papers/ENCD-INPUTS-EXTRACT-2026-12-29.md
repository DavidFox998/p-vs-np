# EncD design inputs — Updates 67, 71, 102 verbatim from DECSTAGE2-STATUS.md (extracted 2026-12-29)

> REDACTION (2026-12-29): two bench-endpoint strings in Update 102 are replaced by "[bench endpoint redacted]" in this extract. Nothing else differs from the source record, which stays local and unredacted.

## Update 67 — 2026-12-28: EncC0 CLOSED (pairing run, head pinned); staging architecture fixed for the remaining build

Build resumed under RULE OPTION 1 (Update 66). One
choreography-independent piece of EncStage1 is now closed
and gated; the rest of the build's design is fixed below
at build-record depth, so the next build session starts at
the EncB generator, not at recon.

**EncC0 — CLOSED, gated.** `dev/EncC0.lean` (13,492 B,
SHA-256
d470fb907c2a5e22df6eecd2350c4748735f463b29db3ab4b56222d889afdad4),
3 theorems (raw grep 3 = comment-stripped 3), sorry 0,
native_decide 0, build EXIT=0 on 67309012 (wall ~9 s).
Audit over the segment (`dev/EncC0Audit.lean`): 
`pairCore_run_full` full trio; `pairCore_stepDet_90`,
`pairCore_run_stable90` [propext, Quot.sound]; sorryAx
nowhere. Gate logs `gate-work/EncC0-2026-12-28.log`,
`gate-work/EncC0Audit-2026-12-28.log`.

Contents. `pairCore_run_full`: `pairMachine_run` does not
export the exit head; the site glue needs it. Derived from
banked pieces only: `pairMachine_rounds` (→ state 500 at
the side base, PairInv accumulated), then
`pairMachine_cmpPhase_eq` over the side stream (its tracks
agree: count = other = side track 2; → state 512 at the
side terminator, tape fully preserved), then the pctrl
entry `(512, r, 90, r, Move.stay)` (both reads, in the
table). **Exit head = side terminator
`X + 3 * W + 3 + 3 * W`, not a stream base.** Transfer to
`pairCore` by `runDet_pairCore`: the composed run reaches
90/91 only at the final step — both segments end at
500/512 and the sinks absorb (`runDet_accept_stable` /
`runDet_reject_stable` at `pairMachine_det`).
`pairCore_stepDet_90`: the core is frozen at 90 (its table
dropped every 90-sourced entry; successor list empty).
`pairCore_run_stable90`: stability at 90 for the core.

**Staging architecture (fixed here; build content for
EncB–EncF).** All operand delivery is by a restoring relay
brigade over adjacent streams, from banked cores only:
`xcopySMachine` copies left track 2 → right track 1
(source untouched, head returns to the left base);
`xcopyMachine` copies right track 1 → left track 2;
`copyABMachine`/`copyBAMachine` copy within a stream
(track 1 ↔ track 2); `clearMachine` clears track 2.
Per pitch, rightward: xcopyS hop (value lands on the next
stream's track 1), copyAB there (arm its track 2 as the
next carrier), then erase the stream just left (xcopyS
from the restored stream behind it zeroes its track 1;
copyAB zeroes its track 2). Intermediate zero streams are
restored exactly; the destination's spare track is cleaned
by one xcopyMachine call into the pristine stream beyond.
The relay is one lemma by induction on the pitch count,
width-generic (instantiated at Λ in Zone I, at W in
Zone II). Pinned sources are read once and never re-read:
track-2 operands (env payload, mode payload) are delivered
first with the source untouched; track-1 operands are then
delivered via a copyAB at the source (its track 2, already
delivered or a non-operand rest/payload component, is
overwritten — recorded, not hidden). PairInv sources in
Zone II are dead after consumption; their track 2 (the odd
scratch) is overwritten by the same copyAB step.

**Travel (fixed).** Loops in `encCtrlTable` are fixed
block sets re-entered per iteration, with tape-driven exit
dispatches — decode's driver pattern (DecT4Run's frames
loop). The relay's pitch loop is driven by a counter
staged on a stream adjacent to the source and decremented
per hop (subCore/incACore sites); distances are closed
forms in (k, j) staged by copy/sub/add choreography at
stage entry. Walk blocks are the banked 10-entry
`walkREntries`/`walkLEntries` shape over `encCtrlTable`
membership, ported from DecT4Ctrl.

**Site allocation addition (build-level, recorded per the
Update 63/64 pattern; no statement affected).** Update 63
gave stage 1 no cross-stream copy site, but stage 1 must
fetch the env/mode operands across Zone I. Added:
xcopyS core site S1 = 650000, xcopyCore site S1 = 660000
(free ranges; spans verified disjoint at EncB generation).
The full xcopySMachine is embedded shifted, on the
decHost3/decHost4 precedent (`decT_tableSucc_length_of_succ`
with `xcopySMachine_succ_length`; queryStates = []).

**Pairing-site choreography (fixed).** At a window (main
base X, width W = 2Λ + 2): operands staged with a on the
main stream's track 1, b on its track 2 (width W; a
width-Λ package's bits are the low Λ bits of the W package
at the same base). cmpCore site compares main tracks
(verdict states = site base + 12/13/14). lt: other = b —
copy main track 2 → side track 2 BEFORE setting main
track 2 := 1. ge: other = a — copy main track 1 → side
track 2 BEFORE addCore overwrites track 1 with a + b
(no carry-out: a + b < 2^W). Set main track 2 := 1; side
track 1 is 0 from the zero form; enter pairCore at site
base + 500 with head at the side base. Exit per EncC0:
state 90 at the side terminator; glue returns via a walkL
instance. Window assignment: window 0 = E, window 1 = M;
frame j's routine windows 2 + 5j … 6 + 5j (pairing tree
q0 = pair (σ.length) (bitsVal σ) from stream +10;
q1 = pair q0 (encBool t), t = +9 track 2; q2 = pair m q1,
m = +8 track 1; q3 = pair i q2, i = +7 track 1;
q4 = pair tag q3, tag = +6 track 1; tags 0–2 take the
short path pair tag (payload, +6 track 2) with degenerate
pairings keeping the window count exact; tag ≥ 5 routes
to park 92, proved never entered); body pairings in
stage 3 at windows 2 + 5k + (k−1−j), j descending, acc :=
pair (encFrameL f_j) acc from acc = 0; S-shell (pair k B)
at window 6k + 2; top-inner (pair M S) at 6k + 3;
top-outer (pair E (pair M S)) at 6k + 4. Total 6k + 5. ✓

**Remaining build, in order.** EncB: the ctrl generator +
`encCtrlTable` + `encHost` + region/writeback/tableSucc/
stepDet/runDet ctrl infrastructure + walk lemmas +
`encHost_det` (DecT4Det pattern). EncC: pairing-site lemma
(from EncC0) + relay lemma + the E/M scalar assemblies.
EncD: the uniform frame routine + tag dispatch. EncE:
counted reverse stack assembly + S-shell. EncF: top
pairings + output transport + `encHost_run` under the
strengthened H0E (Update 66). Then the assembled
`EncHost.lean` and the full chained audit. No stage is
blocked mathematically; EncB's generator is the critical
path. Bases unchanged: module 77e1f485…, DecCap
babecbec…, EncA a39f2160…, design note as amended
2ed13794….
---

## Update 71 — 2026-12-28: RULE UPDATE 70 OPTION (c) banked — RE-ORDER CONSUMPTION; encode build RESUMED in the new order

David's ruling of 2026-12-28 15:16 PST, on the Update 70
stop (Zone I → Zone II value transport crosses pinned
frame-group data streams; no lossless crossing in the
fixed mechanism set): **RULE UPDATE 70 OPTION (c) —
RE-ORDER CONSUMPTION.** Frames first, decreasing j,
crossings traverse only dead groups. E/M deliveries
after, across dead frame groups, streams 14/17 to Zone II
windows 0/1. Top pairings last in EncStage4. Stage
decomposition amended only. H0E as amended Update 66
stands, not reopened. No save/restore crossing, no
delivery lane, no relocated scalar pairings (options
(a), (b), (d) expressly excluded). EncC resumes under
this ruling. Gate unchanged (chained-olean, EXIT=0,
sorry 0, native_decide 0, trio-only audit sorryAx
nowhere, heartbeat 8,000,000 never raised). No
merge/push/tag/mint on the build.

WHY IT DISCHARGES THE UPDATE 70 GAP. The restoring
brigade restores the streams it crosses to zero form.
Crossing a LIVE group destroys a pinned component the
frame routine still owes; crossing a DEAD group (already
consumed, its code already banked in its Zone II window)
harms nothing: `encHost_run`'s conclusion constrains
only the exit package at `F_out`, the far agreement
beyond it, the done state and its stability — no Zone I
stream's final state is owed. Decreasing-j consumption
makes every frame transport cross only groups `j+1…k−1`
(already consumed) plus the trailing zeros; the E/M
transports, run after all frames are consumed, cross
only dead groups; Zone II internal transports (stack
assembly, top pairings) cross only zero-form or dead
streams, as Update 70 already verified. The count
package at stream 11 is never crossed by any transport
(all transports start at stream ≥ 14 or inside frame
groups and move right), so the counted drivers read `k`
live at every stage.

AMENDED STAGE DECOMPOSITION (the ruling's order;
statement, layout, strengthened H0E, window arithmetic
all unchanged — the amendment section appended to the
design note this session restates it; the note's §Stage
decomposition and the Update 66 amendment are untouched
and are superseded only in the ORDER of stages 1–3):
(1) FRAME ROUTINE FIRST — for j = k−1 down to 0, the
uniform 5-window routine consumes group j's
`encHost_framePkg` (+6…+10) and leaves `encFrameL
(cfg.stack[j])` on its window's stated W-track (windows
2+5j…6+5j, pairing tree q0…q4 per Update 67), crossings
over dead groups only. (2) E/M ASSEMBLIES — E from
stream 17 → window 0, M from stream 14 → window 1,
across the dead groups, each left as a PairInv at its
window; the pairing-site lemma (on EncC0's
`pairCore_run_full`) is consumed here and by every
pairing below. (3) STACK ASSEMBLY — the counted reverse
iteration over the frame codes in Zone II (windows'
W-tracks), body pairings at windows 2+5k+(k−1−j),
acc := pair (encFrameL f_j) acc descending, then the
shell pairing (k, B) at window 6k+2 leaving `encStackL
cfg.stack`; driven by the stream-11 count package.
(4) EncStage4 LAST — top pairings (pair M S at 6k+3,
pair E (pair M S) at 6k+4), output transport to `F_out`,
the full `encHost_exitPkg`, glue to 95 with stability,
`encHost_run` under the strengthened H0E verbatim.

SEGMENT PLAN (amended; Update 63's file letters kept,
contents re-mapped to the new order). EncC: the
remaining core transfer trios (cmp/add/sub/incA/incB/
xcopyF/copyAB/copyBA + the new `clearCore`) and the
pairing-site lemma. EncD: the frame routine (per-frame
lemma + the decreasing-j counted loop). EncE: the E/M
assemblies (brigade delivery across dead groups + the
site lemma at windows 0/1). EncF: the stack assembly.
EncG: EncStage4 (top pairings + output transport +
`encHost_run`). Then the assembled `EncHost.lean` and
the full chained audit.

SITE MECHANISM PINNED (build-level; the Update 68 open
item, pinned here by the consuming design, on decode's
precedent). A core site is a shifted copy; its exit
state has exactly one ctrl continuation, so EVERY CALL
SITE takes its own shift — decode's `decH4Sites`
families (70 xcopyS sites, 167 clear sites, 6 unpairCore
shifts in decHost4) are the house pattern. The generator
therefore grows from EncB's 26 single sites to site
FAMILIES with a recorded call-site allocation, exactly
as `decH4Sites M F base stride count` does for decode:
each pairing subroutine instance (cmp verdict block,
xcopyF copy-out, add, clear, incB, pair entry) and each
transport core call takes the next free shift of its
family, and the glue entries at that shift's exit states
route to the instance's own continuation. Two cores join
the table by this growth: `xcopyFCore` (banked in the
module, line 29293 — L track 1 → R track 2; the pairing
site's gt/eq copy-out has no other banked route, every
other cross-stream core moving track 2 or right-to-left)
and `clearCore` (the sink-dropped core of the banked
`clearMachine`, defined in EncC on the copyCore pattern —
the set-track-2-to-1 step is clear-then-incB, which
leaves the branch value on track 1 untouched; sub-based
zeroing would destroy it). These are build-level site
additions on the Update 67 precedent (S1 xcopyS/xcopyCore
addition): no statement is affected; `encHost` grows by
regeneration through genenc.py and EncB re-gates at each
growth, its banked theorem statements byte-identical
(the `encHost_table` unfolding follows the definition).

BOUNDS LEDGER (verified this session; the pairing tree
is uniform at ℓ₀ = Λ). Every value any pairing consumes
or produces is an unpair component of `encCfgL cfg`
(frame codes and their components via the stack body;
E, M, S and the top pairings directly), hence
≤ `encCfgL cfg < 2^Λ` by `hfit` and the banked
`unpair_fst_le`/`unpair_snd_le` ledger. So every pairing
site instantiates `pairCore_run_full` at ℓ₀ = Λ, window
width W = 2Λ + 2, operands staged as W-packages whose
values are the Λ-bounded components; cmp at width W
compares the operands themselves; the add branch never
carries out (a + b < 2^Λ + 2^Λ ≤ 2^W).

BASES RE-VERIFIED at resume (all match Update 70):
module 77e1f485… (6,412 thms), DecCap babecbec…,
EncA a39f2160…, EncC0 d470fb90…, EncB 2587e3b2…,
design note as amended 2ed13794…, generator genenc.py
f25b68c1…. Bench 67309012 verified running via the API
([bench endpoint redacted], Ryzen 9 9950X).
---

## Update 102 — 2026-12-29: EncD (EncStage2, the uniform frame routine) PRE-BUILD RECORD — STOP at the statement gate: the per-frame and loop target statements are NOT determined by the record + gated files (blockers named, build held)

This record is written BEFORE any building, on the
Update 59/72/82 pattern. It states everything the record
and the gated files DO determine for EncD, then names
exactly the parts they do NOT determine. Per the fire's
terms, no statement was improvised: **no `dev/EncD.lean`
was created, no generator growth was run, no build was
attempted.** EncD does not bank this run.

BASES RE-VERIFIED this run (local, two ways where the
house pattern applies): module
`worlds/WorldsEvaluator.lean` 44,743,587 B, SHA-256
77e1f485c464024a4c03cdd12ee8441ad1a5ad97305c0a46e5d920d
959a383d4, theorems 6,412 (comment-stripped `^theorem`
count 6,412, verified this run); frozen files
byte-identical (Collapse 333c1128…, TQBF 14e13d33…,
Tableau e47db887…, Toolkit c539b7b1…, Model
8d525e7d…). Gated encode files at their Update 96-CLOSE
hashes: EncB c7b901f9…, EncB2 e8c66008…, EncB3
4c87554d…, EncB4 3540be3d…, EncMove0 ccf0dada…,
EncMove 01742c48…, EncC2 565,019 B / 09665f84… /
69 theorems; EncA a39f2160…, EncC0 d470fb90…, EncC
493d0c2b…; generator `dev/sim34/genenc.py` c14dd2b1….
Bench 67309012 verified via the Vast API only (running,
label pnp-highclock-2026-12-22, [bench endpoint redacted]);
no SSH session, no build — the stop below is at
statement level, before any bench work.

### IMPORT ENVIRONMENT (the dispatch's open question — answered)

EncC-2's re-gate (`gate-work/*-regate2-2026-12-29.log`,
13 files) ran against the **UNREPAIRED** DecCap
(babecbec…, 19,646 B): the regate2 chain's logs are
timestamped ~2 h 07 min BEFORE the tail-repair gates
(`gate-work/*-tailrepair-2026-12-29.log`), and the
repaired sources (DecT4Run 9edfb52e…, DecCap f448a875…)
were written after the regate2 chain finished. Every
Enc file imports `DecCap` directly (EncB line 2, EncC2
line 2, and the rest of the chain), so the regate2
oleans correspond to the pre-repair DecCap environment,
NOT to the current dev sources. No Enc theorem consumes
`decHost4_run_some` / `decHost4_run_none` by name (grep
over `dev/Enc*.lean`: no matches — the repaired B1/B2
statements are not referenced by the encode chain), so
a re-gate of the Enc chain against the repaired DecCap
olean is expected to be mechanical — but it must be
RUN, not assumed. **Prerequisite for any EncD build
(step 0, before EncD's own gate): re-gate, in import
order, EncA, EncC0, EncMove0, EncB, EncB2, EncB3, EncB4,
EncC, EncMove, EncC2 against the post-repair chained
environment (auditS4 + repaired DecT4 chain incl.
DecT4Len + DecCap f448a875…), every segment EXIT=0,
sorry 0 / native_decide 0 two ways, trio-only audit.
EncD imports that re-gated EncC2 environment and no
other. Environments are not mixed.** This prerequisite
is determinate and is NOT itself the stop; the stop is
the statement gate below.

### WHAT IS DETERMINED (the pinned parts of the targets)

Notation: `W := 2 * Λ + 2`; `k := cfg.stack.length`;
frame `f := cfg.stack[j]`, `j < k`. Group base
`Gb j := (H + 20 * (3 * Λ + 3)) + 20 * j * (3 * Λ + 3)`
(the `hframes` base of the pinned `encHost_run`);
group stream `+s` at `Gb j + s * (3 * Λ + 3)`. Zone II
base `F := (H + 20 * (3 * Λ + 3)) + (20 * k + 24) *
(3 * Λ + 3)` (the `hzW` base); window `w`'s main base
`X w := F + w * (12 * W + 12)` (four W-streams per
window at pitch `3 * W + 3`; consistent with `F_out =
F + (6 * k + 5) * (12 * W + 12)` in the pinned target).

(D1) ENTRY PACKAGE. `encHost_framePkg` at group `j`,
verbatim in form from the design note §6 draft (the
abbrev itself exists in NO gated file; EncD would state
it exactly as drafted): five `StrPkg · Λ` streams at
+6…+10 carrying, in order, `(tag, payload)`,
`(i, rest₁)`, `(m, rest₂)`, `(encBits σ, encBool t)`,
`(σ.length, bitsVal σ)` — the unpair components of
`encFrameL f`, stated unconditionally in `f` (design
§3). In particular +6 track 1 = tag and +6 track 2 =
payload for EVERY frame, and against the banked
`encFrameL` (module lines 13717–13727: `pair 0 m`,
`pair 1 m`, `pair 2 0`, `pair 3 (pair i (pair m (pair
(encBits σ) (encBool t))))`, tag 4 likewise) the short
path's final value `pair tag payload` and the long
path's `pair tag q3` both equal `encFrameL f` exactly.

(D2) THE FIVE PAIRING SITES. Instances 0–4 of Update
72, gated as corollaries in EncC2 (§12): q0 (B 700000,
G 101000), q1 (710000, 101100), q2 (720000, 101200),
q3 (730000, 101300), q4 (740000, 101400), at windows
2+5j…6+5j, pairing tree per Update 67 (q0 = pair
(σ.length) (bitsVal σ) from +10; q1 = pair q0
(encBool t), t = +9 track 2; q2 = pair m q1, m = +8
track 1; q3 = pair i q2, i = +7 track 1; q4 = pair
tag q3, tag = +6 track 1).

(D3) THE PAIRING-SITE EXIT FORM (the per-frame exit's
shape, pinned by the gated subroutine lemma, EncC2
`subroutine` / `subroutine_q0…q4`). A subroutine call
entered at state `G`, head `X`, with
`StrPkg τ X W a b`, side `StrPkg τ (X + 3 * W + 3) W
0 0`, guard `(τ.get? (X − 3)).getD false = false`,
`a, b < 2 ^ Λ`, exits at state `G + 36`, head
`X + 3 * W + 3 + 3 * W`, with
`PairInv τ' X W (Nat.pair a b) (2 * ot + 1) ot`,
`ot := if a < b then b else a`, side track-2 `bitsVal
= ot`, and every read below `X − 3` as at entry. The
per-frame lemma's exit is therefore determined IN
SHAPE: at window `6 + 5j`, state 101436, head
`X (6 + 5j) + 3 * W + 3 + 3 * W`, `PairInv τ' (X
(6 + 5j)) W (encFrameL f) (2 * ot₄ + 1) ot₄` with side
track-2 `= ot₄`, where the final pairing's operands
are `(tag, q3)` on the long path and `(tag, payload)`
on the short path (D1), both pairing to `encFrameL f`.

(D4) BOUNDS. Update 71's ledger + design §5: every
value any pairing consumes or produces is an unpair
component of `encCfgL cfg`, hence `≤ encCfgL cfg <
2 ^ Λ` by `hfit` and `unpair_fst_le` / `unpair_snd_le`;
every site instantiates at `ℓ₀ = Λ`, width `W`; the
add branch never carries out (`a + b < 2 ^ W`).

(D5) SITE SPACE (measured this run, generator
simulation re-run: SIM OK, 169 sites, 2,071 ctrl
entries, 1,085 ctrl sources, ranges pairwise
disjoint). Existing sites occupy up to 809,590
(t1clr3, [809500, 809590]); no site base ≥ 810,000
exists; the lowest contiguous free site range above
all existing sites starts at 809,591 (first
10,000-aligned base 810,000). S2 ctrl [101000, 101999]:
415 addresses used (the q0–q4 glue blocks), 585 free
in the intervals [101036,101039], [101069], [101088,
101099], and the same three intervals in each of the
1011xx–1014xx blocks, plus [101488, 101999]. Free
space is ample and verified disjoint — allocation is
NOT the blocker; see (U1)/(U4) for why no allocation
is fixed here.

(D6) GATE FORM (unchanged): chained-olean on
67309012 only, every segment EXIT=0, sorry 0 and
native_decide 0 two ways (raw + comment-stripped),
`#print axioms` audit over the segment's theorems
trio-only or less (propext / Classical.choice /
Quot.sound), sorryAx nowhere, heartbeat ceiling
8,000,000 never raised; frozen files re-verified
byte-identical at close.

### WHAT IS NOT DETERMINED — THE STOP ( blockers named exactly)

(U1) OPERAND STAGING — stage: EncD per-frame lemma,
every pairing after (and including) the first.
Layout: sources on Zone I group streams +6…+10 at
width Λ (pitch `3 * Λ + 3`); destinations the main
streams of windows 2+5j…6+5j at width W (pitch
`3 * W + 3`), plus the inter-pairing deliveries
(qᵢ on window (2+i)+5j's main track 1 → next window's
main package). Stuck choice: the subroutine's entry
hypotheses (`StrPkg τ X W a b` + side zero package)
must be ESTABLISHED at each window, and no gated
lemma delivers a value across more than one pitch
(verified this run: every transport-type theorem in
EncC2 / EncMove / EncMove0 is confined to one stream
or the adjacent pair `X` / `X + 3 * W + 3`; grep
`brigade|relay|pitch` over `dev/Enc*.lean`: zero
hits). The multi-pitch restoring brigade exists only
as Update 67 prose ("one lemma by induction on the
pitch count" — a stated intention, never built), and
Updates 68/69 expressly leave "the site-call return
dispatch, the brigade counter's travel, and the Λ→W
hop" to be pinned by the consuming lemma designs;
Update 72 defers the transport site sets to this
record. A brigade lemma's exact statement — source
track form, per-pitch invariant, what a crossed
stream is restored TO, the counter's staging — is a
design choice no document makes. Without it the
per-frame lemma's hypotheses cannot even be stated
(what entry form do the crossed streams carry?).

(U2) THE CROSS-WIDTH (Λ → W) HOP — stage: EncD,
zone boundary (and every Zone I → Zone II delivery).
The design's EncCtx cross-width copy core was not
among EncA's contents (Update 68, verbatim) and no
later record supplies it: no lemma, no choreography,
no site allocation. Update 67's pairing-site text
presupposes the hop ("a width-Λ package's bits are
the low Λ bits of the W package at the same base")
but states no step that produces a W package from a
Λ package. Every gated subroutine BEGINS from the
W package; the step that feeds it is nowhere stated
or proved.

(U3) DEAD-GROUP FORM / LOOP INVARIANT — stage: EncD
counted loop lemma. "Dead" is defined in the record
only negatively (Update 71: a consumed group "harms
nothing" because `encHost_run` owes no Zone I final
state). No tape form — zero packages, don't-care with
rulers, the routine's own exit residue — is pinned
for a consumed group, and no loop invariant (state /
head / tape form after t frames consumed) exists in
any file. The per-frame lemma's entry and preservation
clauses turn on exactly this: the design's original
EncStage2 text says "all other Zone-I streams
untouched", while Option (c)'s crossings traverse
groups j+1…k−1 and (by (U1)'s brigade) restore them
to SOMETHING — the two texts are reconcilable only
under a dead-group form no document states. Writing
either form now would be designing the statement,
not reading it off the record.

(U4) THE CURRENT-j COUNTER / LOOP DRIVER — stage:
EncD counted loop lemma. The only counter package
pinned anywhere is `k` itself, at stream 11
(`hcnt`), which Update 71 protects from crossings so
"the counted drivers read `k` live". No stream or
track is allocated to hold the mutable current `j`,
no core is named to decrement/test it for the frame
loop, and no driver block exists in the gated table
(genenc.py `CTRL_BLOCKS` = sinks, entry, trampolines,
and the eleven subroutine blocks only). Update 67's
one counter sentence concerns the BRIGADE's pitch
loop ("a counter staged on a stream adjacent to the
source" — no offset, no package form) and does not
transfer to the frame loop. The task's transport
allocation (one set per loop body) cannot be fixed
either: the number and kind of transport sites in
the loop body are a function of the (U1)/(U4)
choreography, which is unpinned — allocating numbers
now would allocate sites for a machine that has not
been designed. (Measured free space is recorded at
(D5) so the eventual allocation starts verified.)

(U5) TAG DISPATCH + THE DEGENERATE PAIRINGS —
stage: EncD per-frame lemma, tag case split. No
states, sites, or cmp choreography reading the tag
and routing 0–2 / 3–4 / ≥5 exist anywhere; the gated
table contains no frame-routine or tag-dispatch ctrl
block (its only cmp dispatch is inside each
subroutine, on the operand comparison). The
degenerate pairings for tags 0–2 are specified only
as "degenerate pairings keeping the window count
exact" (Update 67; design lines 324, 366): no operand
pair for windows 2+5j, 3+5j, 4+5j, 5+5j in the short
path, and no statement of what happens to their
results, appears in any searched file. And the two
governing texts are in tension on whether a dispatch
exists at all: Update 67 routes tag ≥ 5 to park 92
"proved never entered", while design §6 (failure
shape) states the tags "hold by hypothesis, not by
check" and park 92 is routed from "off-contract tag
reads" — for a lemma quantified over `f : CFrameL`
the tag is in {0,…,4} by construction, so which
reading governs EncD's control (a tape-read dispatch
with a never-entered park route, or a proof-side case
split on `f` with no dispatch block) is a free choice
no document makes. The per-frame entry/exit glue
states are downstream of this same choice: the only
S2 entry pin, trampoline 104001 → 101000, lands
directly on subroutine_q0's glue entry, whose
hypotheses already require q0's operands staged at
window 2+5j — no EncD block before it exists or is
allocated to stage them (see (U1)).

### WHAT UNBLOCKS IT

A design ruling / design pass on the Update 62
pattern (David's word), fixing, for EncD only:
(1) the brigade lemma's exact statement (source
form, per-pitch invariant, restore form over dead
groups and zero streams) and its pitch-loop counter
staging; (2) the Λ → W hop (lemma form or an
explicit ruling that staging at W from Λ packages is
by a named banked pattern); (3) the dead-group tape
form and the loop invariant in that form; (4) the
current-j counter's stream, package form, and
decrement/test choreography; (5) the tag case split's
form (dispatch vs proof-side split) and the short
path's degenerate operands per window. With those
five fixed, this record's (D1)–(D6) plus the new
pins determine both target statements completely,
the transport allocation can be made and measured,
and the build proceeds under (D6) with the
environment prerequisite above as step 0.

FENCES HELD: dev only — this Update is the only
write; no EncD file created, no existing source
edited, no generator run against the table, no
banking into WorldsEvaluator.lean (base re-verified
77e1f485…, 6,412 theorems, unchanged), no commit /
push / tag / release / mint; no box rented, started,
or destroyed; 62989492 and 65415585 untouched;
heartbeat ceiling never raised. STATE OF THE CLAIM
(unchanged): stage 4 banked and published at 6,412;
decode capstone closed in dev; decode tail repair
closed in dev (Update 101); EncA/EncB/EncC-1/EncC-2
closed in dev (Enc chain's oleans still at the
pre-repair DecCap environment — re-gate owed, above);
**EncD STOPPED at the pre-build statement gate on
(U1)–(U5); EncE (E/M assemblies) is next in the fired
order only after EncD banks and is not started.**
File 2 still conditional; L2 OPEN; pieces 7–9 HELD;
no P vs NP solution claimed.
