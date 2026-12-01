/-
================================================================
QUARANTINE — Axiom-Zero pass, 2026-12-01.
Source module: Towers/PvsNP/DescriptiveComplexity.lean
These declarations were removed from the build under the
Axiom-Zero invariant (no axiom beyond propext,
Classical.choice, Quot.sound; zero sorry). Text is preserved
VERBATIM from the working tree at extraction time (audited
head 858ed7dc + 2026-12-01 repair + Axiom-Zero A-conversions).
This file is NOT part of the build and NOT part of any
presentation or filing record.
================================================================
-/

-- ---- Cert_DC_DisjunctionClosure (decision C) ----

-- (The two cert axioms of this section are declared here, before their
-- uses; they were previously in §6, after the theorems that use them.)
/-- **Cert axiom**: ∃SO closure under disjunction.
    Used in DC_ExSO_closed_disj above. -/
axiom Cert_DC_DisjunctionClosure :
    ∀ {σ : Signature} (φ ψ : ExSOSentence σ),
    ∃ χ : ExSOSentence σ,
    ∀ s : FinStructure σ, Satisfies s χ ↔ Satisfies s φ ∨ Satisfies s ψ

-- Axiom-Zero 2026-12-01: `Cert_DC_EmptyExSO` quarantined → Quarantine/DescriptiveComplexity.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- Cert_DC_EmptyExSO (decision C) ----

/-- **Cert axiom**: Empty ∃SO class exists (unsatisfiable sentence). -/
axiom Cert_DC_EmptyExSO :
    ∃ σ : Signature, ∃ φ : ExSOSentence σ,
    ∀ s : FinStructure σ, ¬Satisfies s φ

-- Axiom-Zero 2026-12-01: `DC_ExSO_closed_disj` quarantined → Quarantine/DescriptiveComplexity.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- DC_ExSO_closed_disj (decision C) ----

/-- **CLAY_VALID**: ∃SO sentences are closed under disjunction.
    ∃R.φ ∨ ∃S.ψ is equivalent to ∃R∃S.(φ ∨ ψ) (pad unused relations). -/
theorem DC_ExSO_closed_disj {σ : Signature} (φ ψ : ExSOSentence σ) :
    ∃ χ : ExSOSentence σ,
    ∀ s : FinStructure σ, Satisfies s χ ↔ Satisfies s φ ∨ Satisfies s ψ :=
  Cert_DC_DisjunctionClosure φ ψ

-- ---- DC_ExSO_empty_exists (decision C) ----

/-- **CLAY_VALID**: The empty ∃SO class (empty structure language) corresponds
    to an unsatisfiable sentence. -/
theorem DC_ExSO_empty_exists : ∃ σ : Signature, ∃ φ : ExSOSentence σ,
    ∀ s : FinStructure σ, ¬Satisfies s φ :=
  Cert_DC_EmptyExSO

-- ---- Cert_DC_Fagin (decision C) ----

/-- **Cert axiom**: Fagin's theorem — NP = ∃SO (1974).
    A language (of finite structures) is in NP iff it is ∃SO-definable.
    This is the foundational result of descriptive complexity theory.
    Ref: Fagin 1974, Journal of Symbolic Logic 39(3):484–504.
    Mathlib gap: finite model theory / ∃SO satisfaction absent from v4.12.0. -/
axiom Cert_DC_Fagin :
    ∀ (σ : Signature) (L : StructureLanguage σ),
    StructLangInNP L ↔ IsExSODefinable L

-- Axiom-Zero 2026-12-01: `Cert_DC_ImmermanVardi` quarantined → Quarantine/DescriptiveComplexity.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- Cert_DC_ImmermanVardi (decision C) ----

/-- **Cert axiom**: Immerman-Vardi — P = FO(LFP) on ordered structures (1982/86).
    On ordered finite structures, P is characterized by FO with least fixed point.
    Ref: Immerman 1982, Vardi 1982; full proof: Immerman 1986, STOC.
    Mathlib gap: fixed-point logic absent. -/
axiom Cert_DC_ImmermanVardi :
    ∀ (σ : Signature) (L : StructureLanguage σ),
    StructLangInNP L → IsExSODefinable L

-- ---- Cert_DC_PiSO (decision C) ----

/-- **Cert axiom**: co-NP = ∀SO (dual of Fagin).
    A language is in co-NP iff it is defined by a universal SO sentence.
    Ref: Direct from Fagin's theorem by complementation. -/
axiom Cert_DC_PiSO :
    ∀ (σ : Signature) (L : StructureLanguage σ),
    StructLangInNP { s | s ∉ L } ↔
    ∃ φ : ExSOSentence σ, ∀ s : FinStructure σ, s ∉ L ↔ Satisfies s φ
