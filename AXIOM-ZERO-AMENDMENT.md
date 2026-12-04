# Axiom-Zero Amendment — Eutheos1419 v4.12.0 Repair

Original sign: 2026-12-04, hash
4d116cc74af5161338485aeffde8cad01872f48e72b3c5328dcfb697f2033353.
Defect found before filing: two theorems (isopsephia_eutheos,
eutheos_derived_eq_factored) failed under the pinned toolchain v4.12.0 —
`List.sum` does not exist in core Lean v4.12.0 without a Mathlib import;
both fell back to sorryAx. Reproduced 2026-12-04 before the repair.

Repair: foldl repair — the two `.sum` steps rewritten as
`eutheosLetters.foldl (fun acc x => acc + x) 0`, the file's own idiom
(cf. eutheos_bits_reconstruct). Two lines changed; no other byte moved.
The old hash stays in history as: signed, failed on v4.12.0 List.sum,
superseded by this repair. It is annotated, not deleted.

New hash: b1a1f409586631a1ba1c5edecb09e7c53e78f72591acd6031f6cc51835b626c1
New build: v4.12.0, green — all eight theorems compile, and each of the
eight #print axioms lines reads "does not depend on any axioms"
(zero axioms). Also green at v4.15.0. Verified 2026-12-04.

I sign that the lemma is unchanged — 1419 derived, not stipulated —
and the repair preserves it. The original sign stands for the lemma.
This amendment stands for the repaired file.

Signature: David Fox — SIGNED 2026-12-04
