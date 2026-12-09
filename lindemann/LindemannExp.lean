/-
LindemannExp.lean — Lindemann lane, Stage 2, file 2B.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
Euler's identity in the form the assembly consumes:
`exp (I * π) = -1` in `ℂ`, bridged from Mathlib's
`Complex.exp_pi_mul_I` (stated for `↑π * I`) by `mul_comm`
— the lemma is bridged, not rewritten (Stage 2 scoping
note, 2026-12-08). The transport facts are imported from
File 2A (`LindemannTransport`), not re-proved.
Working tree only; no commit, no push.
-/
import Mathlib
import LindemannTransport

open Complex Polynomial

namespace LindemannStage2

/-- Euler's identity in the `I * π` form:
`exp (I * ↑π) = -1`, bridged from `Complex.exp_pi_mul_I`
by `mul_comm`. -/
theorem exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm Complex.I (Real.pi : ℂ)]
  exact Complex.exp_pi_mul_I

/-- `-1` is algebraic over `ℚ` in `ℂ`, via `X + 1`. -/
theorem isAlgebraic_neg_one : IsAlgebraic ℚ (-1 : ℂ) := by
  refine ⟨X + 1, ?_, ?_⟩
  · intro h
    have hc : (X + 1 : ℚ[X]).coeff 0 = 0 := by
      rw [h]
      simp
    simp at hc
  · simp [aeval_def]

/-- The combined 2B payload: assuming `π` algebraic over
`ℚ`, the exponential identity holds at an algebraic
nonzero exponent, and its value `-1` is algebraic — the
exact input set the Stage 2 contradiction (File 2C, the
Lindemann build) consumes. Transport from File 2A,
imported. -/
theorem stage2B (hπ : IsAlgebraic ℚ Real.pi) :
    Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 ∧
      IsAlgebraic ℚ (Complex.I * (Real.pi : ℂ)) ∧
      Complex.I * (Real.pi : ℂ) ≠ 0 ∧
      IsAlgebraic ℚ (-1 : ℂ) :=
  ⟨exp_I_mul_pi, (stage2A hπ Real.pi_ne_zero).1,
    (stage2A hπ Real.pi_ne_zero).2, isAlgebraic_neg_one⟩

end LindemannStage2
