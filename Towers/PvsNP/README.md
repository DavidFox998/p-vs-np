# PvsNP — the centre of the tree

This is the area the repository is named for. It holds the definitions of P and NP that everything else is stated in, the one theorem the filing is built on, the ConductorHash checker, and — stated plainly — the material the audit found wanting.

Start with the definitions, because everything in this folder depends on how they are shaped. A language is a set of Boolean strings. `InP L` says: some Boolean function agrees with membership in L, and some polynomial bound exists. `InNP L` says the same with a verifier shape. The catch, proved by compilation in the Axiom-Zero pass: the bound is never tied to the function's runtime, so the classical membership function always qualifies — **`InP L` and `InNP L` hold for every language L** (`InP_universal`, `InNP_universal`). The model is degenerate. That finding is a result of this work, and it sorts everything below.

## What's in it

- `Complexity.lean` — the definitions (languages, `InP`, `InNP`, `InPSPACE`, relativized classes, the universality theorems above), plus closure facts. `P_subset_NP`, `InP_comp`, and `PneNP_iff` are true facts *about these definitions* and are cited only with the finding attached.
- `ClayStatement.lean` — the Clay statement (`PNP_ClayStatement := PneNP`), the two Gates, and the conditional core below.
- `CircuitComplexity.lean` — circuit definitions, the Shannon counting argument, and `SATLanguage`.
- `Barriers.lean` — the barrier statements (relativization, natural proofs, algebrization), in the state described below.
- `PolynomialHierarchy.lean` and `PHStructure.lean` — the hierarchy definitions and their structural facts.
- `CountingComplexity.lean` — counting classes (#P, PP) and their shapes.
- `DescriptiveComplexity.lean` — logical descriptions of classes (existential second-order logic and friends), over an opaque satisfaction placeholder.
- `EFGames.lean` — Ehrenfeucht–Fraïssé game definitions.
- `FaginFragment.lean` — the encoding of 3-colourability as an existential second-order sentence.
- `Hierarchy.lean` — padding arguments and hierarchy shapes.
- `ImmermanVardi.lean` — least fixed points: the Knaster–Tarski core.
- `KarpLipton.lean` — the Karp–Lipton conditional, as bricks.
- `ConductorHash.lean` — the prefix checker (see the repo README, §4).
- `PvsNPCertificate.lean` and `PvsNPCollection.lean` — summary and index modules.

## What is proved here — the filing record

- `pnp_clay_combinator` — **the conditional core.** If SAT is NP-complete (Gate 1) and SAT is not in P (Gate 2), then P ≠ NP. Proved outright from those hypotheses, at [propext]. Gate 2 is the Clay problem itself and is *not* discharged anywhere in this tree.
- `PeqNP_implies_SAT_in_P` — the companion: if P = NP then SAT ∈ P. At [propext].
- `shannon_counting_argument` — a genuine counting bound (in `CircuitComplexity.lean`).
- `LFP_minimal` — Knaster–Tarski minimality (in `ImmermanVardi.lean`).
- `Cert_PH_UpwardClosed` and `PHDelta_self_complement_succ` — structural facts about this tree's own hierarchy definitions, cited as exactly that.

## The barriers, stated plainly

The three famous obstacles to proving P ≠ NP — relativization (Baker–Gill–Solovay 1975), natural proofs (Razborov–Rudich 1994), algebrization (Aaronson–Wigderson 2009) — are **not** formalized in this tree as literature results. What is actually here:

- One barrier theorem whose statement collapses to `True` — true, and contentless.
- One barrier conclusion proved from the two relativization axioms — and those axioms are quarantined, so the conclusion is quarantined with them (`Quarantine/Barriers.lean`).
- The algebrization certificate — quarantined.

Those works are *cited* in the filing as literature. They are not claimed as formalized here.

## What is quarantined from this area

The certificate theorem that once discharged the Gates from axioms (`PNP_CLAY_CERTIFICATE`), the separation axiom that *was* the conjecture wearing a certificate's clothes (`Cert_PNP_Separation` — refutable as stated, since the model proves the opposite), the Cook–Levin axiom, the hierarchy axioms, the descriptive-complexity certificates, and their dependents — 35 items in all from this area's files, kept word for word in `Quarantine/`, out of the build and out of the filing. One placeholder definition from the repair era (`IsDefinableExSO`) was removed outright, with its one dependent; their texts are preserved in the audit record.
