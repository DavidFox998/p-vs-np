/-
================================================================
QUARANTINE — Axiom-Zero pass, 2026-12-01.
Source module: Towers/PvsNP/PvsNPCollection.lean
These declarations were removed from the build under the
Axiom-Zero invariant (no axiom beyond propext,
Classical.choice, Quot.sound; zero sorry). Text is preserved
VERBATIM from the working tree at extraction time (audited
head 858ed7dc + 2026-12-01 repair + Axiom-Zero A-conversions).
This file is NOT part of the build and NOT part of any
presentation or filing record.
================================================================
-/

-- ---- col_oracle_barrier (decision C) ----

/-- Both oracle worlds coexist — relativization barrier -/
theorem col_oracle_barrier :
    (∃ A : Oracle, RelativePeqNP A) ∧ (∃ B : Oracle, ¬RelativePeqNP B) :=
  barrier_relativization_consistency

-- Axiom-Zero 2026-12-01: `col_PNP_CLAY_CERTIFICATE` quarantined → Quarantine/PvsNPCollection.lean (excluded from build and filing; see AXIOM-ZERO-1419.md).

-- ---- col_PNP_CLAY_CERTIFICATE (decision C) ----

/-- The Clay certificate (conditional on open conjecture) -/
theorem col_PNP_CLAY_CERTIFICATE : PNP_ClayStatement :=
  PNP_CLAY_CERTIFICATE
