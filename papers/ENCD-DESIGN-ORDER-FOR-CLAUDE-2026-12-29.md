# EncD design order — for Claude (written 2026-12-29, Talitha's lane)

DESIGN ONLY. One design note as the deliverable; no Lean is built under
this order. The note follows the encode-host design note's shape:
blocked choices first, then the decisions, each marked FIXED-BY-RULING /
DESIGNED / OPEN-WITH-NAME, the layout contract, the piece decomposition,
and the draft target statements in full.

## Why this pass exists

EncD (EncStage2, the uniform frame routine) stopped at its statement
gate on 2026-12-29 (DECSTAGE2-STATUS Update 102). The record determines
the frame package, the geometry, the five pairing sites, the exit form,
and the bounds ledger (Update 102's D1–D6). It does NOT determine five
things, U1–U5 below. Your pass fixes exactly those five, as statements.
With the five pins, D1–D6 determine both target statements (the
per-frame lemma and the EncD loop assembly) completely — the note must
end with both, in full.

## Inputs (staged in the repo at the current head, or named where they live)

1. Update 102 in full (the pre-build record: D1–D6 determined, U1–U5
   named) — in the staged extract
   papers/ENCD-INPUTS-EXTRACT-2026-12-29.md.
2. Update 67 (the restoring relay brigade as prose — your U1 source)
   and Update 71 (bounds ledger) — same extract.
3. The encode design note as amended (pinned EncStage4 statement,
   length form): papers copy of ENCODE-HOST-DESIGN-2026-12-28.md as
   amended through 2026-12-29, incl. the Update 66 H0E amendment and
   the D3/D4 length-form amendment.
4. EncC-2's gated subroutine lemma (dev/EncC2.lean, 69 theorems, gated
   2026-12-29): the exit form at D5 of Update 102 is pinned from it —
   the frame routine composes eleven of those subroutines; EncD's five
   frame sites q0–q4 are instances 0–4 of the same family.

## The five pins you owe

- **U1 — the multi-pitch restoring brigade.** No gated lemma delivers a
  value across more than one pitch; Update 67 describes the brigade in
  prose ("one lemma by induction on the pitch count") and it was never
  built. Fix its exact statement: source form, per-pitch invariant,
  restore form, and where its counter is staged. EncD's per-frame entry
  hypotheses for crossed streams cannot be stated until this exists.
- **U2 — the cross-width Λ→W hop.** Every gated subroutine begins from
  a W-width package; nothing in the record produces one from a Λ-width
  package. Fix the hop: statement, and whether it is a machine, a
  brigade instance, or a clause of the per-frame lemma.
- **U3 — dead-group form + loop invariant.** Update 71 defines "dead"
  only negatively. Fix the tape form of a consumed group and the loop
  invariant the counted iteration maintains, in a form the assembly
  theorem can carry.
- **U4 — the current-j counter.** Only k (stream 11) is pinned. Fix the
  scratch stream for mutable j, its package form, and the
  decrement/test choreography; the loop-body transport site allocation
  depends on it.
- **U5 — tag dispatch + degenerate pairings.** No gated states read the
  tag. Fix the tag-split form; fix the short-path degenerate operands
  (beyond "keeping the window count exact"); and resolve the conflict
  between Update 67's park-92 routing and design §6's "tags hold by
  hypothesis, not by check" — say which reading governs, and why the
  record supports it.

## Fixed by ruling (not open)

- RULE TAIL-FORM (b) house-wide: any tail in your statements is a
  tape-length fact; the producer owes length, not formatted packages
  beyond reach; no formatting machinery.
- The pinned EncStage4 statement (input 3) is the contract EncD serves;
  EncD's exit must present exactly the frame-delivery form that
  statement's stages consume.
- Ruling (c) consumption order (frames first, decreasing j; E/M after;
  top pairings in EncStage4) stands.
- Gate: Axiom-Zero (trio-only, sorry 0, native_decide 0) applies to
  every statement you draft as it will be gated later; heartbeat ceiling
  discipline means statements must be cut at package joints, not
  monolithic.

## Deliverable

One note: `ENCD-DESIGN-<date>.md` in the repo's papers/ (or returned for
staging), containing the five pins as exact statements, the layout
contract they induce, the piece decomposition for the build, and the
two target statements (per-frame lemma; EncD loop assembly) in full.
