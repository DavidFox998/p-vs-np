# REGION-STEP DESIGN — STAGED INPUTS EXTRACT (2026-12-29)

Staged by Talitha, 2026-12-29, to complete the input set of
papers/REGION-STEP-DESIGN-ORDER-FOR-CLAUDE-2026-12-29.md.
REDACTION (2026-12-29, later the same day): the verbatim
Updates below named the bench's SSH endpoint twice; both
occurrences are redacted in this copy. The unredacted text
remains in this repo's git history at commit d3d8d07 —
redaction here is forward-looking only, and is disclosed
rather than hidden.
The order names DECSTAGE2-STATUS.md as an input (for Update
60, the capstone record, and Update 66, the strengthened
H0E). The full status file is the lane's operational record
and is not published; this extract carries Updates 60, 66
and 71 VERBATIM from it (extracted by line range, unedited)
and stands in for the status file for the purposes of the
order. Update 71 is included because it banks the
re-ordered consumption the encode build now follows.

Staged alongside, in papers/:
- DECODE-HOST-DESIGN-2026-12-16.md — the decode host's
  design note, verbatim except ONE redaction: its header's
  provenance line named a rented bench's id and SSH
  endpoint; that parenthetical is replaced with a redaction
  note. No design content changed.
- DecCap.lean — the decode capstone, verbatim (holds
  decHost4_run_some / decHost4_run_none, the order's fixed
  contract 1).

Pins for every staged input are recorded in papers/README.md
under "Added 2026-12-29" (sha256 + byte size). Verify each
file against its pin before designing; a mismatch is a stop.

---

### Update 60 (2026-12-28 ~07:36 PST — DECODE CAPSTONE CLOSED in dev)

- CLOSED: `dev/DecCap.lean` (19,646 B, SHA-256 babecbec0c350ff7ee4e09294f5f1a157c2b70ee397fcb9b103e13db1bc50919) — 11 new theorems, built against the gated stage-4 environment (import head `auditS4`) on bench 67309012: **EXIT=0**, wall ≈ 19 s for the whole file (launched 15:32:23 UTC, olean written 15:32:42 UTC; no piece approached the 8,000,000 heartbeat ceiling; no re-cuts). Olean: ~/dev/DecCap.olean on the bench (805,088 B). Gate log banked at `gate-work/DecCap-2026-12-28.log` (SHA-256 e0d4404e...).
- THE CAPSTONE THEOREMS: `decHost4_run_some` and `decHost4_run_none`, statements exactly as fixed in Update 59 — the decode host's full run characterization keyed on `decCfgL`: some case = stable done state 95 with cfg's components on the contract tracks (frame contracts per frame of cfg.stack, frameDone at its end, mode package at offset 14, env package at offset 17, decModeL/decStackL/decBits identifications, far agreement, stability); none case = stable FAIL park at 92 with mode/env packages and the failure in frame form (first failing frame's contract set + fail package) or mode form (tag ≥ 2 with its offset-14 tape witness). Both depend on axioms [propext, Classical.choice, Quot.sound] — full trio, sorryAx nowhere.
- BRIDGE LEMMAS (all trio-only or less, as measured in the same log): `decFrameL_none_iff_tag` [full trio], `decModeL_eq_some_tag` [propext], `decModeL_eq_none_tag` [propext, Quot.sound], `decCfgL_eq_some_proj` [propext], `decStackBody_length_of_some` [propext], `decStackBody_frame_ne_none_of_some` [propext, Quot.sound], `decStackBody_none_exists` [propext, Quot.sound], `decHost4_frameFail_tag_ge` [propext], `decHost4_frameContract_tag_le` [propext, Quot.sound]. Axiom distribution over the 11: full trio 3, [propext, Quot.sound] 4, [propext] 4 — parts sum to 11.
- CENSUSES on the final file: sorry 0 raw and 0 comment-stripped; native_decide 0 both ways; theorem count 11 (grep and stripped count agree). Log carries 4 unused-variable linter warnings (the omega-closed branch haves) — no errors; the gated file was not touched for cosmetics.
- PROOF NOTES: the frameContract tag projection path is .2.2.2.2.2.1 (SEVEN top-level conjuncts — the offset-6 StrPkg is its own conjunct, comp4; the tag disjunction is comp5), found by paren-depth parse of the abbrev after the 6-component guess failed at the probe stage; frameFail's is .2.2.2.2.1 as stated in Update 59. The probe file `dev/DecCapProbe.lean` (SHA-256 eb9c71bb...) is superseded scaffolding — its 9 bridge lemmas are in DecCap.lean verbatim; it gated EXIT=0 on its own before assembly.
- FENCES HELD: dev only — no banking into WorldsEvaluator.lean, no commit/push/tag/release/mint; no DecT4* source touched; no other lane's box touched (67309012 only, verified up/idle before the build); univQ not included; pieces 7–9 still HELD.
- STATE OF THE CLAIM (unchanged): decode capstone closed in dev; stage 4 banked AND published at 6,412; File 2 still conditional; L2 OPEN; no P vs NP solution claimed. NEXT in the continuation order: the ENCODE HOST — its entry invariant can now be stated against the capstone's pinned exit packages (done 95 / park 92 with stability, mode package at offset 14, env package at offset 17, frame groups at base H + 20*(3ℓ+3) with stride 20*(3ℓ+3)); the round trips decCfgL_encCfgL / encCfgL_injective are already banked (5d); what it needs built is the encode-direction pairing/frame-iteration machinery over those packages.


## Update 66 — 2026-12-28: RULE OPTION 1 banked — H0E strengthened (mirror of decode's H0); encode build RESUMED under the amended design

David's ruling of 2026-12-28 12:36 PST, on the Update 65
stop: **RULE OPTION 1 — STRENGTHEN H0E, MIRROR DECODE'S
H0.** Every Zone I stream carries zero-package form except
the pinned packages (11 count, 14 mode, 17 env, frame
groups +6…+10 data streams); no don't-care Zone I streams
remain in H0E. The strengthened H0E is the FINAL H0E form
the region-step block owes at its exit — decided together,
same ruling: the step block's exit must present the
strengthened H0E. No travel spine, no navigation prologue
(both expressly excluded). All banked travel machinery
applies verbatim. The EncB control table may now be fixed;
the build resumes at EncStage1, then stages 2–4 in order,
under the amended H0E. The draft `encHost_run` hypothesis
list is updated to the strengthened H0E; all other
decisions, layout offsets, output form, bounds Λ/hfit/hsq,
and failure shape are unchanged. Gate unchanged
(chained-olean, EXIT=0, sorry 0, native_decide 0,
trio-only audit, sorryAx nowhere, heartbeat 8,000,000
never raised). If travel still blocks in contracted
territory, STOP and name stage/layout/stuck goal. No
merge/push/tag/mint on the build.

AMENDMENT RECORDED (before any building, per the resume
order): a dated amendment section is appended to
`dev/ENCODE-HOST-DESIGN-2026-12-28.md` (append-only; the
original design text untouched). The note is now 33,817 B,
SHA-256
2ed137948bad52af37c6d5347e345dd99362f326947dddde8dde9b6c923b46db
(was 0efb10d76b5dad6047ddc042fcda959a42aa6c1efcbbc2868f7eee1284515b40).
The amendment states the ruling, the strengthened H0E in
full (twenty-one named zero packages hZ0…hZ23 skipping the
pinned streams; hcnt/hmode/henv as drafted; hframes as
drafted; new per-group zeros hgz and trailing zeros htz in
∀-form, splitting decode's single hz0 tail because encode's
groups carry pinned data), the updated `encHost_run`
hypothesis list verbatim, and the consequences: travel by
banked walk machinery across all of Zone I, and the
step block's exit debt fixed to this exact list.

BASES RE-VERIFIED at resume: module
`worlds/WorldsEvaluator.lean` SHA-256 77e1f485… (6,412
theorems); `dev/DecCap.lean` babecbec…; `dev/EncA.lean`
a39f2160… (EncCtx, gated, Update 64). Bench 67309012
verified up via the Vast API (running, [bench endpoint redacted 2026-12-29 — see header note];
host key rotated on restart and re-accepted per house
procedure); 769 oleans in ~/dev, EncA.olean and
DecCap.olean present.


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
([bench endpoint redacted 2026-12-29 — see header note], Ryzen 9 9950X).

