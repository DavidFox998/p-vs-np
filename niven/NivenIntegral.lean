-- NivenIntegral.lean — Niven lane, File 2 of 3.
-- Lean v4.12.0 + Mathlib commit 809c3fb3b5c8f5d7dace56e200b426187516535a.
-- F_n = f_n - f_n'' + f_n'''' - … (alternating even derivatives),
-- the identity ∫₀^π f_n sin = F_n(0) + F_n(π), positivity of the
-- integral, and smallness for large n.
-- Gate: Axiom-Zero. No axiom declarations, no sorry, no native_decide.

import Mathlib
import NivenPoly

open Polynomial Real Finset intervalIntegral Topology

/-- F_n: the alternating sum of even derivatives of f_n. -/
noncomputable def nivenFsum (a b n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (deriv^[2 * k] (nivenF a b n)) x

/-- The odd companion sum: F_n' written out. -/
noncomputable def nivenFsumOdd (a b n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (deriv^[2 * k + 1] (nivenF a b n)) x

/-- Every derivative-iterate of nivenF is differentiable (it is a
    polynomial evaluation). -/
theorem differentiable_deriv_iterate_nivenF (a b n j : ℕ) :
    Differentiable ℝ (deriv^[j] (nivenF a b n)) := by
  have h : deriv^[j] (nivenF a b n)
      = fun x => (derivative^[j] (nivenPoly a b n)).eval x := by
    funext x
    exact deriv_nivenF a b n j x
  rw [h]
  exact fun x => (derivative^[j] (nivenPoly a b n)).differentiableAt

/-- F_n is differentiable. -/
theorem differentiable_nivenFsum (a b n : ℕ) :
    Differentiable ℝ (nivenFsum a b n) := by
  unfold nivenFsum
  apply Differentiable.sum
  intro k _
  exact Differentiable.const_mul (differentiable_deriv_iterate_nivenF a b n (2 * k)) _

/-- The derivative of F_n is the odd sum. -/
theorem deriv_nivenFsum (a b n : ℕ) :
    deriv (nivenFsum a b n) = nivenFsumOdd a b n := by
  funext x
  unfold nivenFsum nivenFsumOdd
  rw [deriv_sum]
  · apply Finset.sum_congr rfl
    intro k _
    have hd := ((differentiable_deriv_iterate_nivenF a b n (2 * k) x).hasDerivAt
      |>.const_mul ((-1 : ℝ) ^ k)).deriv
    have hfun : deriv^[2 * k + 1] (nivenF a b n)
        = deriv (deriv^[2 * k] (nivenF a b n)) :=
      Function.iterate_succ_apply' deriv (2 * k) (nivenF a b n)
    rw [hd, hfun]
  · intro k _
    exact DifferentiableAt.const_mul (differentiable_deriv_iterate_nivenF a b n (2 * k) x) _

/-- The derivative of the odd sum is the shifted even sum. -/
theorem deriv_nivenFsumOdd (a b n : ℕ) (x : ℝ) :
    deriv (nivenFsumOdd a b n) x
      = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (deriv^[2 * k + 2] (nivenF a b n)) x := by
  unfold nivenFsumOdd
  rw [deriv_sum]
  · apply Finset.sum_congr rfl
    intro k _
    have hd := ((differentiable_deriv_iterate_nivenF a b n (2 * k + 1) x).hasDerivAt
      |>.const_mul ((-1 : ℝ) ^ k)).deriv
    have hfun : deriv^[2 * k + 1 + 1] (nivenF a b n)
        = deriv (deriv^[2 * k + 1] (nivenF a b n)) :=
      Function.iterate_succ_apply' deriv (2 * k + 1) (nivenF a b n)
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [hd, ← hfun, hidx]
  · intro k _
    exact DifferentiableAt.const_mul (differentiable_deriv_iterate_nivenF a b n (2 * k + 1) x) _

/-- Derivatives of f_n beyond the degree vanish. -/
theorem deriv_iterate_nivenF_eq_zero (a b n j : ℕ) (h : 2 * n < j) :
    deriv^[j] (nivenF a b n) = 0 := by
  funext x
  rw [deriv_nivenF]
  have hz : derivative^[j] (nivenPoly a b n) = 0 :=
    Polynomial.iterate_derivative_eq_zero
      (lt_of_le_of_lt (nivenPoly_natDegree_le a b n) h)
  rw [hz]
  simp

/-- The pure telescoping identity, for a fixed sequence g:
    the paired sums collapse to g 0 plus the boundary term. -/
theorem sum_telescope_aux (g : ℕ → ℝ) : ∀ m : ℕ,
    (∑ k ∈ Finset.range (m + 1), (-1) ^ k * g (2 * k))
      + (∑ k ∈ Finset.range (m + 1), (-1) ^ k * g (2 * k + 2))
      = g 0 + (-1) ^ m * g (2 * m + 2) := by
  intro m
  induction m with
  | zero =>
      simp [Finset.sum_range_one]
  | succ m ih =>
      rw [Finset.sum_range_succ (fun k => (-1) ^ k * g (2 * k)),
        Finset.sum_range_succ (fun k => (-1) ^ k * g (2 * k + 2))]
      have h1 : 2 * (m + 1) = 2 * m + 2 := by ring
      have h2 : 2 * m + 2 + 2 = 2 * m + 4 := by ring
      rw [h1, h2]
      have hsign : (-1 : ℝ) ^ (m + 1) = -((-1) ^ m) := by
        rw [pow_succ]; ring
      rw [hsign]
      linarith [ih]

/-- The telescoping sum: S₁ + S₂ = f + boundary term. -/
theorem sum_telescope (a b n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (-1) ^ k * (deriv^[2 * k] (nivenF a b n)) x)
      + (∑ k ∈ Finset.range (n + 1), (-1) ^ k * (deriv^[2 * k + 2] (nivenF a b n)) x)
      = nivenF a b n x + (-1) ^ n * (deriv^[2 * n + 2] (nivenF a b n)) x :=
  sum_telescope_aux (fun j => (deriv^[j] (nivenF a b n)) x) n

/-- The fire's identity: F'' + F = f, pointwise. -/
theorem nivenFsum_deriv (a b n : ℕ) (x : ℝ) :
    deriv (deriv (nivenFsum a b n)) x + nivenFsum a b n x
      = nivenF a b n x := by
  rw [deriv_nivenFsum, deriv_nivenFsumOdd]
  have h := sum_telescope a b n x
  have hvan : (deriv^[2 * n + 2] (nivenF a b n)) x = 0 := by
    have hz : deriv^[2 * n + 2] (nivenF a b n) = 0 :=
      deriv_iterate_nivenF_eq_zero a b n (2 * n + 2) (by omega)
    rw [hz]
    rfl
  rw [hvan, mul_zero, add_zero] at h
  unfold nivenFsum
  linarith [h]

/-- nivenF is continuous (a polynomial evaluation). -/
theorem continuous_nivenF (a b n : ℕ) : Continuous (nivenF a b n) := by
  have h : nivenF a b n = fun x => (nivenPoly a b n).eval x := by
    funext x
    exact (nivenPoly_eval a b n x).symm
  rw [h]
  exact Polynomial.continuous _

/-- The integral identity: ∫₀^π f_n sin = F_n(0) + F_n(π). -/
theorem niven_integral_identity (a b n : ℕ) :
    ∫ x in (0 : ℝ)..π, nivenF a b n x * Real.sin x
      = nivenFsum a b n 0 + nivenFsum a b n π := by
  have hint : IntervalIntegrable (fun x => nivenF a b n x * Real.sin x)
      MeasureTheory.volume 0 π :=
    ((continuous_nivenF a b n).mul Real.continuous_sin).intervalIntegrable 0 π
  have hF₀ : ∀ x : ℝ, HasDerivAt (nivenFsum a b n) (nivenFsumOdd a b n x) x := by
    intro x
    have h := (differentiable_nivenFsum a b n x).hasDerivAt
    rwa [deriv_nivenFsum] at h
  have hF₁ : ∀ x : ℝ, HasDerivAt (nivenFsumOdd a b n)
      (deriv (nivenFsumOdd a b n) x) x := by
    intro x
    have hd : Differentiable ℝ (nivenFsumOdd a b n) := by
      unfold nivenFsumOdd
      apply Differentiable.sum
      intro k _
      exact Differentiable.const_mul (differentiable_deriv_iterate_nivenF a b n (2 * k + 1)) _
    exact (hd x).hasDerivAt
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun y => nivenFsumOdd a b n y * Real.sin y
          - nivenFsum a b n y * Real.cos y)
        (nivenF a b n x * Real.sin x) x := by
    intro x _
    have h := ((hF₁ x).mul (Real.hasDerivAt_sin x)).sub ((hF₀ x).mul (Real.hasDerivAt_cos x))
    convert h using 1
    have ht := nivenFsum_deriv a b n x
    rw [deriv_nivenFsum] at ht
    linear_combination -ht * Real.sin x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
  ring

/-- The integral is positive: f_n > 0 and sin > 0 on (0, π). -/
theorem niven_integral_pos (a b n : ℕ) (hb : 0 < (b : ℝ))
    (hπ : (a : ℝ) = (b : ℝ) * π) :
    0 < ∫ x in (0 : ℝ)..π, nivenF a b n x * Real.sin x := by
  have hint : IntervalIntegrable (fun x => nivenF a b n x * Real.sin x)
      MeasureTheory.volume 0 π :=
    ((continuous_nivenF a b n).mul Real.continuous_sin).intervalIntegrable 0 π
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hint _ Real.pi_pos
  intro x hx
  apply mul_pos _ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have hbx : (b : ℝ) * x < (a : ℝ) := by
    rw [hπ]
    exact mul_lt_mul_of_pos_left hx.2 hb
  unfold nivenF
  apply div_pos
  · exact mul_pos (pow_pos hx.1 n) (pow_pos (by linarith) n)
  · exact_mod_cast Nat.factorial_pos n

/-- For large N the integral is < 1: factorial beats the fixed
    exponential (π a)^N, via summability of the exponential series. -/
theorem niven_integral_lt_one (a b _n : ℕ) (hb : 0 < (b : ℝ))
    (hπ : (a : ℝ) = (b : ℝ) * π) :
    ∃ N ≥ 1, ∫ x in (0 : ℝ)..π, nivenF a b N x * Real.sin x < 1 := by
  have htend : Filter.Tendsto
      (fun N : ℕ => (π * (a : ℝ)) ^ N / (Nat.factorial N : ℝ))
      Filter.atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (π * (a : ℝ))).tendsto_atTop_zero
  have hπtend : Filter.Tendsto
      (fun N : ℕ => π * ((π * (a : ℝ)) ^ N / (Nat.factorial N : ℝ)))
      Filter.atTop (𝓝 0) := by
    have h := htend.const_mul π
    simpa using h
  have hev : ∀ᶠ N in Filter.atTop,
      π * ((π * (a : ℝ)) ^ N / (Nat.factorial N : ℝ)) < 1 :=
    hπtend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hNlt, hN1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, ?_⟩
  have hint1 : IntervalIntegrable (fun x => nivenF a b N x * Real.sin x)
      MeasureTheory.volume 0 π :=
    ((continuous_nivenF a b N).mul Real.continuous_sin).intervalIntegrable 0 π
  have hint2 : IntervalIntegrable
      (fun _ => (π * (a : ℝ)) ^ N / (Nat.factorial N : ℝ))
      MeasureTheory.volume 0 π :=
    intervalIntegrable_const
  have hmono : ∫ x in (0 : ℝ)..π, nivenF a b N x * Real.sin x
      ≤ ∫ _x in (0 : ℝ)..π, (π * (a : ℝ)) ^ N / (Nat.factorial N : ℝ) := by
    apply intervalIntegral.integral_mono_on Real.pi_pos.le hint1 hint2
    intro x hx
    have hf0 := nivenF_nonneg_on_Icc a b N hb hπ hx
    have hfb := nivenF_bound a b N hb hπ hx
    calc nivenF a b N x * Real.sin x ≤ nivenF a b N x * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_le_one x) hf0
      _ = nivenF a b N x := mul_one _
      _ ≤ (π * (a : ℝ)) ^ N / (Nat.factorial N : ℝ) := hfb
  rw [intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  exact lt_of_le_of_lt hmono hNlt
