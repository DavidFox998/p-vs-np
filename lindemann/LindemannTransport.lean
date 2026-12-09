/-
LindemannTransport.lean — Lindemann lane, Stage 2, file 2A.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
The transport line: if `π` (a real number) is algebraic over
`ℚ`, then `I * π` is algebraic over `ℚ` in `ℂ`, and nonzero
when `π ≠ 0`. Method for the transport: polynomial-reuse —
the same witnessing polynomial, pushed through the AlgHom
(Stage 2 scoping note, 2026-12-08: the
`isAlgebraic_algebraMap` route is rejected — it algebraizes
base-ring elements and cannot transport across ℝ → ℂ).
Working tree only; no commit, no push.
-/
import Mathlib

open Complex Polynomial

namespace LindemannStage2

/-- `I` is algebraic over `ℚ`, via `X ^ 2 + 1`. -/
theorem isAlgebraic_I : IsAlgebraic ℚ (Complex.I : ℂ) := by
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have hc : (X ^ 2 + 1 : ℚ[X]).coeff 0 = 0 := by
      rw [h]
      simp
    simp at hc
  · simp [aeval_def, Complex.ext_iff]

/-- **The transport line.** If `π` is algebraic over `ℚ` as
a real, then `(π : ℂ)` is algebraic over `ℚ`: the same
polynomial witnesses it, its `aeval` pushed through the
coercion. (Per the Stage 2 scoping note the build-check line
`simpa [aeval_def] using hp` was tried first and missed —
`eval₂ (algebraMap ℚ ℝ) π p = 0` does not simp to the
`ℂ` goal. The fallback below is the same polynomial-reuse
through the hom, via `map_aeval_eq_aeval_map` with
`ψ = algebraMap ℝ ℂ` and the scalar tower `ℚ ℝ ℂ`;
`Complex.ofRealHom` does not exist at this pin.) -/
theorem isAlgebraic_coe_pi {π : ℝ} (hπ : IsAlgebraic ℚ π) :
    IsAlgebraic ℚ (π : ℂ) := by
  obtain ⟨p, hp0, hp⟩ := hπ
  refine ⟨p, hp0, ?_⟩
  have h := Polynomial.map_aeval_eq_aeval_map (S := ℝ) (T := ℚ) (U := ℂ)
    (φ := RingHom.id ℚ) (ψ := algebraMap ℝ ℂ)
    (by rw [RingHom.comp_id]; exact (IsScalarTower.algebraMap_eq ℚ ℝ ℂ).symm) p π
  rw [Polynomial.map_id, hp, map_zero, Complex.coe_algebraMap] at h
  exact h.symm

/-- If `π` is algebraic over `ℚ`, so is `I * π` in `ℂ`:
the `.mp` conversions fed to `IsIntegral.mul` as terms. -/
theorem isAlgebraic_I_mul_pi {π : ℝ} (hπ : IsAlgebraic ℚ π) :
    IsAlgebraic ℚ (Complex.I * (π : ℂ)) := by
  rw [isAlgebraic_iff_isIntegral]
  exact IsIntegral.mul (isAlgebraic_iff_isIntegral.mp isAlgebraic_I)
    (isAlgebraic_iff_isIntegral.mp (isAlgebraic_coe_pi hπ))

/-- `π ≠ 0` as a real implies `I * π ≠ 0` in `ℂ`. -/
theorem I_mul_pi_ne_zero {π : ℝ} (hπ0 : π ≠ 0) :
    Complex.I * (π : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hπ0)

/-- The combined 2A payload: algebraicity and
nonvanishing of `I * π`. -/
theorem stage2A {π : ℝ} (hπ : IsAlgebraic ℚ π) (hπ0 : π ≠ 0) :
    IsAlgebraic ℚ (Complex.I * (π : ℂ)) ∧
      Complex.I * (π : ℂ) ≠ 0 :=
  ⟨isAlgebraic_I_mul_pi hπ, I_mul_pi_ne_zero hπ0⟩

end LindemannStage2
