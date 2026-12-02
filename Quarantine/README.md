# Quarantine — what was taken out of the build, and why it stays here

When the Axiom-Zero pass audited this repository (December 2026), it applied one rule to every axiom in the tree: prove it with no new axiom, remove it with everything that depends on it, or move it here. Nineteen axioms could not be proved trio-only. They — and every theorem that depended on them — were moved into this folder.

Three things about everything in this folder:

- **It is verbatim.** Each item's text is byte-for-byte what it was in the tree (verified by hash against a pre-move backup). Nothing was edited to make it look better or worse.
- **It is excluded.** This folder is outside the Lean build. Nothing here compiles as part of the library, and nothing here is cited in the filing — not as proved, not as a result, not at all.
- **It is kept on purpose.** Deleting it would hide what the earlier version of the tree claimed. Quarantine is the honest alternative: out of the record, but not out of sight.

Ten of the nineteen axioms are *refutable as stated* — their negations compile from the tree's own definitions (the audit proved this; the headline case is `Cert_PNP_Separation`, the separation axiom, in a model where the opposite is provable). The other nine are genuine statements this framework cannot support — mostly certificates over placeholder definitions that were never given content.

## What's in it

Each file is named after the library module its contents came from:

- `ClayStatement.lean` — the separation axiom, the SAT-hardness axiom, and the certificate theorem that discharged the Gates from them (`PNP_CLAY_CERTIFICATE`).
- `PvsNPCertificate.lean` — the formal certificate wrapper that depended on the above.
- `PvsNPCollection.lean` — the two collection entries that pointed at the certificate and the oracle barrier.
- `Barriers.lean` — the algebrization axiom and certificate, the oracle separation axiom, and the three theorems that depended on them.
- `CircuitComplexity.lean` — the Cook–Levin axiom and the monotone lower-bound axiom.
- `Hierarchy.lean` — the time- and space-hierarchy axioms, the P ≠ EXP axiom, and a hierarchy witness.
- `DescriptiveComplexity.lean` — seven items: the five descriptive-complexity certificates (over a satisfaction placeholder with no content) and two closure facts that depended on them.
- `IndependenceFramework.lean` — six items: the forcing, constructible-universe, and CH-independence certificates, a Gödel-sentence placeholder, and the independent-conjunction pair.
- `Computability.lean` — the Rice's-theorem and halting axioms (both refutable as stated).
- `ArithmeticalHierarchy.lean` — the hierarchy-strictness axiom.
- `CountingComplexity.lean` — the #SAT-completeness axiom (refutable as stated).
- `ApproximationComplexity.lean` — the Håstad inapproximability axiom (refutable as stated).
- `KonigTheorem.lean` — two theorems set aside during repair: one with a genuine proof gap, one whose statement is false at limit stages.
- `ConductorHash.lean` — two prose theorems from the checker file, set aside during repair.
- `EFGames.lean` — two game-theory items set aside during repair: a partial-isomorphism definition and a symmetry theorem.

41 items in all: the 19 axioms, 16 theorems that depended on them, and the 6 repair-era items.

## What it is not

Nothing in this folder is a result, a near-miss, or a claim. A future model repair (scoped separately) may make some of these statements honestly statable again — as new work, in a new tree, under the same axiom gate. Until then, this folder is a record of what was removed, and why.
