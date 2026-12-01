/-
================================================================
QUARANTINE — Axiom-Zero pass, 2026-12-01.
Source module: Towers/Computability/Computability.lean
These declarations were removed from the build under the
Axiom-Zero invariant (no axiom beyond propext,
Classical.choice, Quot.sound; zero sorry). Text is preserved
VERBATIM from the working tree at extraction time (audited
head 858ed7dc + 2026-12-01 repair + Axiom-Zero A-conversions).
This file is NOT part of the build and NOT part of any
presentation or filing record.
================================================================
-/

-- ---- Cert_Halt_Not_coRE (decision C) ----

/-- **CERT AXIOM** (Turing 1936):
    The complement of the halting set is NOT recursively enumerable.
    Proof: the diagonal argument applied to the SPECIFIC TM diagonal
    (distinct from the abstract diagonal above, which gives a different
    non-RE language for each enumeration).
    Mathematical gap: TM encoding not in Mathlib v4.12.0. -/
axiom Cert_Halt_Not_coRE :
    ¬∃ (recognize : BStr → Language) (idx : BStr), recognize idx = HaltingSetᶜ

-- Axiom-Zero 2026-12-01: `Cert_Rice_Theorem` quarantined → Quarantine/Computability.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- Cert_Rice_Theorem (decision C) ----

/-- **CERT AXIOM** (Rice 1953):
    Every nontrivial semantic property of partial computable functions
    is undecidable.
    Formal statement: if P is a property of languages and ∅ ∉ P ∨ Language_univ ∉ P,
    then {M | L(M) ∈ P} is not decidable.
    Mathematical gap: TM semantic function not in Mathlib v4.12.0. -/
axiom Cert_Rice_Theorem :
    ∀ (P : Language → Prop),
      (∃ L₁ L₂ : Language, P L₁ ∧ ¬P L₂) →
      ¬IsDecidable { w : BStr | True }  -- placeholder shape
