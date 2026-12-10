-- NivenPoly.lean — Niven lane, File 1 of 3.
-- Lean v4.12.0 + Mathlib commit 809c3fb3b5c8f5d7dace56e200b426187516535a.
-- Niven (1947): the polynomial f_n(x) = x^n (a - b x)^n / n! and its
-- derivatives. Core facts: f_n ≥ 0 on [0, π], f_n vanishes at both
-- endpoints (n ≥ 1), every derivative of f_n at 0 and at π is an
-- integer, and the crude bound f_n ≤ (π a)^n / n! on [0, π].
-- Gate: Axiom-Zero. No axiom declarations, no sorry, no native_decide.

import Mathlib

open Polynomial Real Finset

/-- The integer polynomial n! • f_n, over ℤ. -/
noncomputable def nivenIntPoly (a b n : ℕ) : ℤ[X] :=
  X ^ n * (C (a : ℤ) - C (b : ℤ) * X) ^ n

/-- The Niven polynomial over ℝ: the integer coefficients divided
    by n!. -/
noncomputable def nivenPoly (a b n : ℕ) : ℝ[X] :=
  C ((Nat.factorial n : ℝ))⁻¹ * (nivenIntPoly a b n).map (Int.castRingHom ℝ)

/-- Niven's f_n as a function ℝ → ℝ. -/
noncomputable def nivenF (a b n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * ((a : ℝ) - (b : ℝ) * x) ^ n / (Nat.factorial n : ℝ)

/-- The polynomial in unmapped form. -/
theorem nivenPoly_eq (a b n : ℕ) :
    nivenPoly a b n
      = C ((Nat.factorial n : ℝ))⁻¹ * (X ^ n * (C (a : ℝ) - C (b : ℝ) * X) ^ n) := by
  simp [nivenPoly, nivenIntPoly, map_mul, map_pow, map_sub, map_C, map_X]

/-- Evaluation of the polynomial is the function. -/
theorem nivenPoly_eval (a b n : ℕ) (x : ℝ) :
    (nivenPoly a b n).eval x = nivenF a b n x := by
  rw [nivenPoly_eq]
  simp [nivenF, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  ring

/-- Coefficients of nivenPoly are the integer coefficients over n!. -/
theorem nivenPoly_coeff (a b n k : ℕ) :
    (nivenPoly a b n).coeff k
      = ((Nat.factorial n : ℝ))⁻¹ * ((nivenIntPoly a b n).coeff k : ℝ) := by
  simp [nivenPoly, coeff_C_mul, coeff_map]

/-- Iterated function derivatives of a polynomial evaluation are
    evaluations of iterated polynomial derivatives. -/
theorem deriv_iterate_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    (deriv^[k] (fun y => p.eval y)) x = (derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      have hfun : deriv^[k] (fun y => p.eval y)
          = fun y => (derivative^[k] p).eval y := funext ih
      have e1 : deriv^[k + 1] (fun y => p.eval y)
          = deriv (fun y => (derivative^[k] p).eval y) := by
        funext y
        rw [Function.iterate_succ_apply', hfun]
      have e2 : derivative^[k + 1] p = derivative (derivative^[k] p) :=
        Function.iterate_succ_apply' derivative k p
      rw [e1, e2]
      exact (Polynomial.hasDerivAt (derivative^[k] p) x).deriv

/-- The bridge: derivatives of nivenF are evaluations of derivatives
    of nivenPoly. -/
theorem deriv_nivenF (a b n k : ℕ) (x : ℝ) :
    (deriv^[k] (nivenF a b n)) x = (derivative^[k] (nivenPoly a b n)).eval x := by
  have h : nivenF a b n = fun y => (nivenPoly a b n).eval y := by
    funext y
    exact (nivenPoly_eval a b n y).symm
  rw [h]
  exact deriv_iterate_eval _ k x

/-- The k-th derivative at 0 reads off the k-th coefficient times k!. -/
theorem eval_zero_iterate_derivative (p : ℝ[X]) (k : ℕ) :
    (derivative^[k] p).eval 0 = (Nat.factorial k : ℝ) * p.coeff k := by
  induction k generalizing p with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ k ih =>
      have e : derivative^[k + 1] p = derivative^[k] (derivative p) :=
        Function.iterate_succ_apply derivative k p
      rw [e, ih, coeff_derivative, Nat.factorial_succ]
      push_cast
      ring

/-- Every derivative of f_n at 0 is an integer: for k < n the
    coefficient vanishes (the X^n factor), and for k ≥ n the factor
    k! / n! is a natural number. -/
theorem nivenF_deriv_int_at_zero (a b n k : ℕ) :
    ∃ z : ℤ, (deriv^[k] (nivenF a b n)) 0 = (z : ℝ) := by
  rw [deriv_nivenF, eval_zero_iterate_derivative, nivenPoly_coeff]
  by_cases hk : k < n
  · refine ⟨0, ?_⟩
    have hc : (nivenIntPoly a b n).coeff k = 0 := by
      rw [nivenIntPoly, coeff_X_pow_mul']
      simp [not_le.mpr hk]
    rw [hc]
    simp
  · push_neg at hk
    refine ⟨((Nat.factorial k / Nat.factorial n : ℕ) : ℤ) * (nivenIntPoly a b n).coeff k, ?_⟩
    have hdvd : Nat.factorial n ∣ Nat.factorial k := Nat.factorial_dvd_factorial hk
    have hfact : (Nat.factorial k : ℝ) * ((Nat.factorial n : ℝ))⁻¹ = ((Nat.factorial k / Nat.factorial n : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd (by positivity), div_eq_mul_inv]
    rw [← mul_assoc, hfact, Int.cast_mul, Int.cast_natCast]

/-- Reflection: substituting π - x leaves nivenPoly unchanged,
    given a = b π. -/
theorem nivenPoly_comp_reflect (a b n : ℕ) (hπ : (a : ℝ) = (b : ℝ) * π) :
    (nivenPoly a b n).comp (C π - X) = nivenPoly a b n := by
  have hC : C (b : ℝ) * C π = C (a : ℝ) := by rw [← C_mul, ← hπ]
  have hfac : C (a : ℝ) - C (b : ℝ) * X = C (b : ℝ) * (C π - X) := by
    rw [mul_sub, hC]
  have hfac2 : (C (a : ℝ) - C (b : ℝ) * X).comp (C π - X) = C (b : ℝ) * X := by
    simp only [sub_comp, C_comp, mul_comp, X_comp, mul_sub, hC]
    ring
  rw [nivenPoly_eq]
  simp only [mul_comp, pow_comp, X_comp, C_comp, hfac2]
  rw [hfac, mul_pow, mul_pow]
  ring

/-- Iterated polynomial derivatives commute with negation. -/
theorem iterate_derivative_neg (r : ℝ[X]) (k : ℕ) :
    derivative^[k] (-r) = -derivative^[k] r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        derivative_neg, ih]

/-- Iterated derivatives of the reflected polynomial, evaluated at 0,
    are ± the derivatives at π. -/
theorem eval_iterate_derivative_comp_reflect (p : ℝ[X]) (k : ℕ) :
    (derivative^[k] (p.comp (C π - X))).eval 0
      = (-1) ^ k * (derivative^[k] p).eval π := by
  induction k generalizing p with
  | zero => simp [eval_comp]
  | succ k ih =>
      have step : derivative (p.comp (C π - X)) = -((derivative p).comp (C π - X)) := by
        rw [derivative_comp]
        simp [derivative_sub, derivative_C, derivative_X]
      have e : derivative^[k + 1] (p.comp (C π - X))
          = derivative^[k] (derivative (p.comp (C π - X))) :=
        Function.iterate_succ_apply derivative k _
      have e2 : derivative^[k] (derivative p) = derivative^[k + 1] p :=
        (Function.iterate_succ_apply derivative k p).symm
      rw [e, step, iterate_derivative_neg, eval_neg, ih (derivative p), ← e2]
      simp [pow_succ]

/-- Every derivative of f_n at π is an integer: by the reflection it
    is ± the corresponding derivative at 0. -/
theorem nivenF_deriv_int_at_pi (a b n : ℕ) (hπ : (a : ℝ) = (b : ℝ) * π)
    (k : ℕ) : ∃ z : ℤ, (deriv^[k] (nivenF a b n)) π = (z : ℝ) := by
  obtain ⟨z, hz⟩ := nivenF_deriv_int_at_zero a b n k
  refine ⟨(-1) ^ k * z, ?_⟩
  rw [deriv_nivenF a b n k 0] at hz
  rw [deriv_nivenF a b n k π]
  have h := eval_iterate_derivative_comp_reflect (nivenPoly a b n) k
  rw [nivenPoly_comp_reflect a b n hπ] at h
  have h3 : (-1 : ℝ) ^ k * (derivative^[k] (nivenPoly a b n)).eval π = (z : ℝ) := by
    rw [← h]
    exact hz
  have h2 : (derivative^[k] (nivenPoly a b n)).eval π = (-1) ^ k * (z : ℝ) := by
    calc (derivative^[k] (nivenPoly a b n)).eval π
        = (-1) ^ k * ((-1) ^ k * (derivative^[k] (nivenPoly a b n)).eval π) := by
          rw [← mul_assoc, ← pow_add]
          simp [show Even (k + k) from ⟨k, by ring⟩]
      _ = (-1) ^ k * (z : ℝ) := by rw [h3]
  rw [h2]
  push_cast
  ring

/-- The fire's core lemma: all derivatives of f_n at 0 and at π are
    integers. -/
theorem nivenF_deriv_int (a b n : ℕ) (hπ : (a : ℝ) = (b : ℝ) * π) (k : ℕ) :
    (∃ z : ℤ, (deriv^[k] (nivenF a b n)) 0 = (z : ℝ))
      ∧ (∃ z : ℤ, (deriv^[k] (nivenF a b n)) π = (z : ℝ)) :=
  ⟨nivenF_deriv_int_at_zero a b n k, nivenF_deriv_int_at_pi a b n hπ k⟩

/-- f_n is nonnegative on [0, π]. -/
theorem nivenF_nonneg_on_Icc (a b n : ℕ) (hb : 0 < (b : ℝ))
    (hπ : (a : ℝ) = (b : ℝ) * π) {x : ℝ} (hx : x ∈ Set.Icc 0 π) :
    0 ≤ nivenF a b n x := by
  have hbx : (b : ℝ) * x ≤ (a : ℝ) := by
    rw [hπ]
    exact mul_le_mul_of_nonneg_left hx.2 hb.le
  have h1 : 0 ≤ (a : ℝ) - (b : ℝ) * x := sub_nonneg.mpr hbx
  unfold nivenF
  apply div_nonneg _ (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ))
  exact mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg h1 n)

/-- f_n vanishes at both endpoints for n ≥ 1. -/
theorem nivenF_eq_zero_at_endpoints (a b n : ℕ) (hn : 1 ≤ n)
    (hπ : (a : ℝ) = (b : ℝ) * π) :
    nivenF a b n 0 = 0 ∧ nivenF a b n π = 0 := by
  have hn0 : n ≠ 0 := by omega
  constructor
  · simp [nivenF, zero_pow hn0]
  · have h : (a : ℝ) - (b : ℝ) * π = 0 := by rw [hπ]; ring
    simp [nivenF, h, zero_pow hn0]

/-- The crude bound: f_n ≤ (π a)^n / n! on [0, π]. -/
theorem nivenF_bound (a b n : ℕ) (hb : 0 < (b : ℝ))
    (hπ : (a : ℝ) = (b : ℝ) * π) {x : ℝ} (hx : x ∈ Set.Icc 0 π) :
    nivenF a b n x ≤ (π * (a : ℝ)) ^ n / (Nat.factorial n : ℝ) := by
  have hbx : (b : ℝ) * x ≤ (a : ℝ) := by
    rw [hπ]
    exact mul_le_mul_of_nonneg_left hx.2 hb.le
  have h1 : 0 ≤ (a : ℝ) - (b : ℝ) * x := sub_nonneg.mpr hbx
  have h2 : (a : ℝ) - (b : ℝ) * x ≤ (a : ℝ) := by
    have : 0 ≤ (b : ℝ) * x := mul_nonneg hb.le hx.1
    linarith
  have h3 : x ^ n * ((a : ℝ) - (b : ℝ) * x) ^ n ≤ π ^ n * (a : ℝ) ^ n :=
    mul_le_mul (pow_le_pow_left hx.1 hx.2 n) (pow_le_pow_left h1 h2 n)
      (pow_nonneg h1 n) (pow_nonneg Real.pi_pos.le n)
  unfold nivenF
  rw [mul_pow]
  exact div_le_div_of_nonneg_right h3 (by positivity)

/-- Degree bound for nivenPoly: at most 2n. -/
theorem nivenPoly_natDegree_le (a b n : ℕ) :
    (nivenPoly a b n).natDegree ≤ 2 * n := by
  rw [nivenPoly_eq]
  have hS : (C (a : ℝ) - C (b : ℝ) * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    have h1 : (C (b : ℝ) * X).natDegree ≤ 1 := by
      refine (natDegree_mul_le).trans ?_
      simp [natDegree_C, natDegree_X]
    rw [natDegree_C]
    exact max_le (Nat.zero_le _) h1
  have hpow : ((C (a : ℝ) - C (b : ℝ) * X) ^ n).natDegree ≤ n := by
    refine (natDegree_pow_le).trans ?_
    simpa using Nat.mul_le_mul_left n hS
  have hQ : (X ^ n * (C (a : ℝ) - C (b : ℝ) * X) ^ n).natDegree ≤ 2 * n := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow, Nat.two_mul]
    exact add_le_add_left hpow n
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add]
  exact hQ
