/-
================================================================
QUARANTINE — Axiom-Zero pass, 2026-12-01.
Source module: Towers/PvsNP/CircuitComplexity.lean
These declarations were removed from the build under the
Axiom-Zero invariant (no axiom beyond propext,
Classical.choice, Quot.sound; zero sorry). Text is preserved
VERBATIM from the working tree at extraction time (audited
head 858ed7dc + 2026-12-01 repair + Axiom-Zero A-conversions).
This file is NOT part of the build and NOT part of any
presentation or filing record.
================================================================
-/

-- ---- Cert_PNP_CookLevin (decision C) ----

/-- **Cert axiom**: SAT is NP-hard (Cook-Levin theorem).
    Every NP language poly-time many-one reduces to SAT.
    Ref: Cook 1971 STOC, Levin 1973 Problems of Information Transmission.
    This is perhaps the most fundamental result in complexity theory.
    Mathlib gap: the polynomial reduction construction is absent from v4.12.0. -/
axiom Cert_PNP_CookLevin :
    ∀ L : Language, InNP L →
    ∃ (f : BStr → BStr) (T : ℕ → ℕ), IsPolyBound T ∧
    ∀ w : BStr, w ∈ L ↔ f w ∈ SATLanguage

-- Axiom-Zero 2026-12-01: `Cert_PNP_MonotoneLower` quarantined → Quarantine/CircuitComplexity.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- Cert_PNP_MonotoneLower (decision C) ----

/-- **Cert axiom**: Monotone circuit lower bound — MATCHING ∉ mono-P.
    The monotone circuit complexity of the perfect matching function requires
    exponential monotone circuits (Razborov 1985 Combinatorica).
    This is a PROVED result. Mathlib gap: monotone circuit model absent. -/
axiom Cert_PNP_MonotoneLower :
    ∃ L : Language, InNP L ∧
    ¬HasPolyCircuitFamily L
