/-
================================================================
QUARANTINE — Axiom-Zero pass, 2026-12-01.
Source module: Towers/PvsNP/Hierarchy.lean
These declarations were removed from the build under the
Axiom-Zero invariant (no axiom beyond propext,
Classical.choice, Quot.sound; zero sorry). Text is preserved
VERBATIM from the working tree at extraction time (audited
head 858ed7dc + 2026-12-01 repair + Axiom-Zero A-conversions).
This file is NOT part of the build and NOT part of any
presentation or filing record.
================================================================
-/

-- ---- Cert_PNP_TimeHierarchy (decision C) ----

/-- **Cert axiom**: Time hierarchy theorem.
    DTIME(n log n) ⊊ DTIME(n²) — the prototypical strict inclusion.
    Ref: Hartmanis–Stearns 1965 STOC; proved result, Mathlib v4.12.0 gap.
    The universal TM simulation argument exists in the literature. -/
axiom Cert_PNP_TimeHierarchy :
    ∃ L : Language, InEXP L ∧ ¬InP L

-- Axiom-Zero 2026-12-01: `Cert_PNP_SpaceHierarchy` quarantined → Quarantine/Hierarchy.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- Cert_PNP_SpaceHierarchy (decision C) ----

/-- **Cert axiom**: Space hierarchy theorem.
    DSPACE(n) ⊊ DSPACE(n²).
    Ref: Stearns–Hartmanis–Lewis 1965; proved result, Mathlib gap. -/
axiom Cert_PNP_SpaceHierarchy :
    ∃ L : Language, (∃ f : BStr → Bool, (∀ w, f w = true ↔ w ∈ L)) ∧ ¬InP L

-- Axiom-Zero 2026-12-01: `Cert_PNP_P_neq_EXP` quarantined → Quarantine/Hierarchy.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- Cert_PNP_P_neq_EXP (decision C) ----

/-- **Cert axiom**: P ≠ EXP (consequence of time hierarchy theorem).
    Ref: standard corollary of Hartmanis–Stearns 1965. -/
theorem Cert_PNP_P_neq_EXP : ∃ L : Language, InEXP L ∧ ¬InP L := Cert_PNP_TimeHierarchy

-- ---- strict_hierarchy_witness (decision C) ----

/-- **CLAY_VALID**: P ≠ EXP gives a strict witness in the hierarchy -/
theorem strict_hierarchy_witness : ∃ L : Language, InEXP L ∧ ¬InP L :=
  Cert_PNP_P_neq_EXP
