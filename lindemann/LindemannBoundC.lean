/-
LindemannBoundC.lean — Lindemann lane, Stage 2, file 2C-4
(analytic core, re-scoped 2026-12-09 after
STAGE2C-BLOCKER-2026-12-09.md). Pin: Lean / Mathlib v4.12.0,
box 64190817. Contents, exactly what the blocker confirmed
as true and needed by every correct route: the Hermite
identity over ℂ (segment integral, real-parametrized),
the remainder bound `‖R_z‖ ≤ ‖z‖ · e^R · coeffBoundC ·
R^deg`, the coefficient-bound machinery over ℂ, and the
limit `C^p / (p-1)! → 0` (with its polynomial-factor form
and the through-primes corollary). No conjugate bound,
no assembly — those belong to the symmetrized files.
Working tree only; no commit/push until all three
Lindemann stages bank.
-/
import Mathlib
import LindemannPsi

open Polynomial Finset Filter Topology

namespace Lindemann

/-! ## Coefficient bound over ℂ -/

/-- The coefficient bound of a complex polynomial: the `ℓ¹`
norm of its coefficient list (real-valued). -/
noncomputable def coeffBoundC (q : ℂ[X]) : ℝ :=
  ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖

theorem coeffBoundC_nonneg (q : ℂ[X]) : 0 ≤ coeffBoundC q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Sum of `‖coeff‖` over any initial range is at most the
coefficient bound (terms past the degree vanish). -/
theorem sum_norm_coeff_le_coeffBoundC (q : ℂ[X]) (M : ℕ) :
    ∑ j ∈ Finset.range M, ‖q.coeff j‖ ≤ coeffBoundC q := by
  rcases le_total M (q.natDegree + 1) with hM | hM
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.2 hM)
      fun i _ _ => norm_nonneg _
  · have h : ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖
        = ∑ j ∈ Finset.range M, ‖q.coeff j‖ :=
      Finset.sum_subset (Finset.range_subset.2 hM) fun j _ hjM => by
        rw [Finset.mem_range] at hjM
        push_neg at hjM
        rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j), norm_zero]
    rw [coeffBoundC, h]

/-- The shifted coefficient sum is also at most the bound. -/
theorem sum_norm_coeff_succ_le_coeffBoundC (q : ℂ[X]) (M : ℕ) :
    ∑ i ∈ Finset.range M, ‖q.coeff (i + 1)‖ ≤ coeffBoundC q := by
  have h := sum_norm_coeff_le_coeffBoundC q (M + 1)
  rw [Finset.sum_range_succ'] at h
  have h0 : (0:ℝ) ≤ ‖q.coeff 0‖ := norm_nonneg _
  linarith

/-- Evaluation bound: on `‖t‖ ≤ m` (with `1 ≤ m`), a
polynomial is bounded by its coefficient bound times
`m ^ natDegree`. -/
theorem norm_eval_le_coeffBoundC (q : ℂ[X]) {t : ℂ} {m : ℝ}
    (hm : 1 ≤ m) (ht : ‖t‖ ≤ m) :
    ‖q.eval t‖ ≤ coeffBoundC q * m ^ q.natDegree := by
  rw [eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * t ^ i‖
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * m ^ q.natDegree := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (pow_le_pow_left (norm_nonneg t) ht i).trans ?_
        exact pow_le_pow_right hm (by omega : i ≤ q.natDegree)
    _ = coeffBoundC q * m ^ q.natDegree := by
        rw [coeffBoundC, Finset.sum_mul]

/-- One derivative costs at most a factor of the degree in
the coefficient bound. -/
theorem coeffBoundC_derivative_le (q : ℂ[X]) :
    coeffBoundC (derivative q) ≤ (q.natDegree : ℝ) * coeffBoundC q := by
  have hterm : ∀ i : ℕ, ‖(derivative q).coeff i‖
      ≤ (q.natDegree : ℝ) * ‖q.coeff (i + 1)‖ := by
    intro i
    by_cases h : q.coeff (i + 1) = 0
    · have hz : (derivative q).coeff i = 0 := by rw [coeff_derivative, h]; simp
      rw [hz, norm_zero, h, norm_zero, mul_zero]
    · have hi : i + 1 ≤ q.natDegree := le_natDegree_of_ne_zero h
      have hfac : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by
        have he : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [he, Complex.norm_natCast]
        push_cast
        ring
      rw [coeff_derivative, norm_mul, hfac]
      calc ‖q.coeff (i + 1)‖ * ((i : ℝ) + 1)
          ≤ ‖q.coeff (i + 1)‖ * (q.natDegree : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (norm_nonneg _)
        _ = (q.natDegree : ℝ) * ‖q.coeff (i + 1)‖ := mul_comm _ _
  calc coeffBoundC (derivative q)
      ≤ ∑ i ∈ Finset.range ((derivative q).natDegree + 1),
          (q.natDegree : ℝ) * ‖q.coeff (i + 1)‖ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (q.natDegree : ℝ) * ∑ i ∈ Finset.range ((derivative q).natDegree + 1),
          ‖q.coeff (i + 1)‖ := by
        rw [Finset.mul_sum]
    _ ≤ (q.natDegree : ℝ) * coeffBoundC q :=
        mul_le_mul_of_nonneg_left (sum_norm_coeff_succ_le_coeffBoundC q _)
          (Nat.cast_nonneg _)

theorem natDegree_iterate_derivative_le_C (q : ℂ[X]) (j : ℕ) :
    (derivative^[j] q).natDegree ≤ q.natDegree := by
  induction j generalizing q with
  | zero => exact le_refl _
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (ih q)

/-- Iterating: the `j`-th derivative costs at most
`natDegree ^ j` in the coefficient bound. -/
theorem coeffBoundC_iterate_derivative_le (q : ℂ[X]) (j : ℕ) :
    coeffBoundC (derivative^[j] q) ≤ (q.natDegree : ℝ) ^ j * coeffBoundC q := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      calc coeffBoundC (derivative (derivative^[j] q))
          ≤ ((derivative^[j] q).natDegree : ℝ) * coeffBoundC (derivative^[j] q) :=
            coeffBoundC_derivative_le _
        _ ≤ (q.natDegree : ℝ) * ((q.natDegree : ℝ) ^ j * coeffBoundC q) := by
            refine mul_le_mul (by exact_mod_cast natDegree_iterate_derivative_le_C q j)
              (ih q) (coeffBoundC_nonneg _) (Nat.cast_nonneg _)
        _ = (q.natDegree : ℝ) ^ (j + 1) * coeffBoundC q := by
            rw [pow_succ]; ring

/-! ## The derivative sum over ℂ and the Hermite identity -/

/-- The sum of all derivatives of a complex polynomial,
truncated one step past the degree. -/
noncomputable def linFC (q : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (q.natDegree + 1), derivative^[j] q

/-- The telescope identity at the polynomial level:
`F' = F - q` over ℂ. -/
theorem derivative_linFC (q : ℂ[X]) :
    derivative (linFC q) = linFC q - q := by
  have hvan : derivative^[q.natDegree + 1] q = 0 :=
    iterate_derivative_eq_zero (lt_add_one _)
  have hS : (∑ j ∈ Finset.range (q.natDegree + 1), derivative^[j] q)
      = q + ∑ j ∈ Finset.range q.natDegree, derivative^[j + 1] q := by
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply]
    ring
  have hD : derivative (∑ j ∈ Finset.range (q.natDegree + 1), derivative^[j] q)
      = ∑ j ∈ Finset.range q.natDegree, derivative^[j + 1] q := by
    rw [derivative_sum, Finset.sum_range_succ]
    simp only [← Function.iterate_succ_apply']
    rw [hvan, add_zero]
  unfold linFC
  rw [hD, hS, add_sub_cancel_left]

/-- The bridge to the lane's `F`: for the lane's integer
polynomial `g = linG α n p`, the complex derivative sum
`linFC` evaluated anywhere agrees with File 2C-2's `linF`
mapped to ℂ. -/
theorem linFC_map_linG (α : ℂ) (n p : ℕ) :
    linFC ((linG α n p).map (Int.castRingHom ℂ))
      = (linF α n p).map (Int.castRingHom ℂ) := by
  have hle : ((linG α n p).map (Int.castRingHom ℂ)).natDegree + 1
      ≤ linDeg α n p + 1 :=
    Nat.add_le_add_right
      ((natDegree_map_le _ _).trans (linG_natDegree_le α n p)) 1
  have hsum : (∑ j ∈ Finset.range (linDeg α n p + 1),
        derivative^[j] ((linG α n p).map (Int.castRingHom ℂ)))
      = ∑ j ∈ Finset.range (((linG α n p).map (Int.castRingHom ℂ)).natDegree + 1),
        derivative^[j] ((linG α n p).map (Int.castRingHom ℂ)) := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j => derivative^[j] ((linG α n p).map (Int.castRingHom ℂ))) hle
    have htail : ∑ j ∈ Finset.Ico
        (((linG α n p).map (Int.castRingHom ℂ)).natDegree + 1) (linDeg α n p + 1),
        derivative^[j] ((linG α n p).map (Int.castRingHom ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact iterate_derivative_eq_zero (by omega)
    rw [htail, add_zero] at hsplit
    exact hsplit.symm
  unfold linFC
  rw [linF_map, hsum]

/-- Bound on `F(z)` in terms of the coefficient bound of
`q`, for `‖z‖ ≤ R`, `1 ≤ R`. -/
theorem norm_eval_linFC_le (q : ℂ[X]) {z : ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖(linFC q).eval z‖
      ≤ ((q.natDegree : ℝ) + 1)
        * (((q.natDegree : ℝ) + 1) ^ q.natDegree * coeffBoundC q)
        * R ^ q.natDegree := by
  have hterm : ∀ j ∈ Finset.range (q.natDegree + 1),
      ‖(derivative^[j] q).eval z‖
        ≤ (((q.natDegree : ℝ) + 1) ^ q.natDegree * coeffBoundC q)
          * R ^ q.natDegree := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hd0 : (0:ℝ) ≤ (q.natDegree : ℝ) := Nat.cast_nonneg _
    have hdegj : (derivative^[j] q).natDegree ≤ q.natDegree :=
      natDegree_iterate_derivative_le_C q j
    calc ‖(derivative^[j] q).eval z‖
        ≤ coeffBoundC (derivative^[j] q) * R ^ (derivative^[j] q).natDegree :=
          norm_eval_le_coeffBoundC _ hR hz
      _ ≤ (((q.natDegree : ℝ) + 1) ^ q.natDegree * coeffBoundC q)
            * R ^ q.natDegree := by
          refine mul_le_mul ?_ (pow_le_pow_right hR hdegj)
            (pow_nonneg (by linarith) _) ?_
          · refine (coeffBoundC_iterate_derivative_le q j).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (coeffBoundC_nonneg _)
            calc (q.natDegree : ℝ) ^ j
                ≤ ((q.natDegree : ℝ) + 1) ^ j :=
                  pow_le_pow_left hd0 (by linarith) j
              _ ≤ ((q.natDegree : ℝ) + 1) ^ q.natDegree :=
                  pow_le_pow_right (by linarith) (by omega : j ≤ q.natDegree)
          · exact mul_nonneg (pow_nonneg (by linarith) _) (coeffBoundC_nonneg _)
  unfold linFC
  rw [eval_finset_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => hterm j hj).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

/-- The Hermite remainder over ℂ: the segment integral
from `0` to `z`, real-parametrized by `t = u • z`,
`u ∈ [0, 1]`. -/
noncomputable def linRem (q : ℂ[X]) (z : ℂ) : ℂ :=
  ∫ u in (0:ℝ)..1, z * Complex.exp (z * (1 - (u:ℂ))) * q.eval ((u:ℂ) * z)

/-- The antiderivative: `d/du [ -e^{z(1-u)} F(u•z) ]
= z • e^{z(1-u)} q(u•z)` as a function of the real
variable `u`. -/
theorem hasDerivAt_antiderivC (q : ℂ[X]) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => - Complex.exp (z * (1 - (u:ℂ)))
        * (linFC q).eval ((u:ℂ) * z))
      (z * Complex.exp (z * (1 - (s:ℂ))) * q.eval ((s:ℂ) * z)) s := by
  have hofReal : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s))
  have h1 : HasDerivAt (fun u : ℝ => z * (1 - (u:ℂ))) (-z) s := by
    simpa using (hofReal.const_sub 1).const_mul z
  have hE : HasDerivAt (fun u : ℝ => Complex.exp (z * (1 - (u:ℂ))))
      (Complex.exp (z * (1 - (s:ℂ))) * (-z)) s :=
    (Complex.hasDerivAt_exp _).comp s h1
  have h2 : HasDerivAt (fun u : ℝ => (u:ℂ) * z) z s := by
    have h := hofReal.mul_const z
    rwa [one_mul] at h
  have hH : HasDerivAt (fun u : ℝ => (linFC q).eval ((u:ℂ) * z))
      ((derivative (linFC q)).eval ((s:ℂ) * z) * z) s :=
    ((linFC q).hasDerivAt ((s:ℂ) * z)).comp s h2
  have hmul := (hE.mul hH).neg
  have h₁ : (fun u : ℝ => - Complex.exp (z * (1 - (u:ℂ)))
        * (linFC q).eval ((u:ℂ) * z))
      =ᶠ[𝓝 s] (fun u : ℝ => - (Complex.exp (z * (1 - (u:ℂ)))
        * (linFC q).eval ((u:ℂ) * z))) :=
    Filter.Eventually.of_forall fun u => by simp only [neg_mul]
  have hfun := hmul.congr_of_eventuallyEq h₁
  convert hfun using 1
  rw [derivative_linFC, eval_sub]
  ring

/-- **Hermite identity over ℂ.**
`exp(z) • F(0) = F(z) + R_z`, with `R_z` the segment
integral `linRem`. -/
theorem exp_mul_linFC_eval_zero (q : ℂ[X]) (z : ℂ) :
    Complex.exp z * (linFC q).eval 0
      = (linFC q).eval z + linRem q z := by
  have hcont : Continuous fun u : ℝ =>
      z * Complex.exp (z * (1 - (u:ℂ))) * q.eval ((u:ℂ) * z) := by
    refine ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub
        Complex.continuous_ofReal)))).mul
      ((q.continuous).comp (Complex.continuous_ofReal.mul
        continuous_const)))
  have hint : IntervalIntegrable
      (fun u : ℝ => z * Complex.exp (z * (1 - (u:ℂ))) * q.eval ((u:ℂ) * z))
      MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => - Complex.exp (z * (1 - (u:ℂ)))
      * (linFC q).eval ((u:ℂ) * z))
    (f' := fun u : ℝ => z * Complex.exp (z * (1 - (u:ℂ)))
      * q.eval ((u:ℂ) * z))
    (fun x _ => hasDerivAt_antiderivC q z x) hint
  unfold linRem
  rw [h]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, sub_zero,
    mul_one, mul_zero, one_mul, zero_mul, Complex.exp_zero]
  ring

/-- **Remainder bound.** For `‖z‖ ≤ R`, `1 ≤ R`:
`‖R_z‖ ≤ ‖z‖ • e^R • coeffBoundC(q) • R^{deg q}`. -/
theorem norm_linRem_le (q : ℂ[X]) (z : ℂ) {R : ℝ}
    (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖linRem q z‖ ≤ ‖z‖ * Real.exp R * coeffBoundC q * R ^ q.natDegree := by
  unfold linRem
  have hbound : ∀ u ∈ Set.uIoc (0:ℝ) 1,
      ‖z * Complex.exp (z * (1 - (u:ℂ))) * q.eval ((u:ℂ) * z)‖
        ≤ ‖z‖ * Real.exp R * coeffBoundC q * R ^ q.natDegree := by
    intro u hu
    rw [Set.uIoc_of_le (zero_le_one)] at hu
    obtain ⟨hu0, hu1⟩ := hu
    have hu0' : (0:ℝ) ≤ u := hu0.le
    have huz : ‖(u:ℂ) * z‖ ≤ R := by
      have h1 : ‖(u:ℂ) * z‖ = |u| * ‖z‖ := by
        rw [norm_mul, Complex.norm_eq_abs, Complex.abs_ofReal]
      rw [h1]
      calc |u| * ‖z‖ ≤ 1 * R :=
            mul_le_mul (by rwa [abs_of_nonneg hu0']) hz (norm_nonneg _)
              zero_le_one
        _ = R := one_mul R
    have h1u : ‖(1:ℂ) - (u:ℂ)‖ = |1 - u| := by
      have he : (1:ℂ) - (u:ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
      rw [he, Complex.norm_eq_abs, Complex.abs_ofReal]
    have habs : |1 - u| ≤ 1 := by
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - u)]
      linarith
    have hexp : ‖Complex.exp (z * (1 - (u:ℂ)))‖ ≤ Real.exp R := by
      have hre : (z * (1 - (u:ℂ))).re ≤ R := by
        refine ((Complex.re_le_abs _).trans_eq (Complex.norm_eq_abs _).symm).trans ?_
        calc ‖z * (1 - (u:ℂ))‖ = ‖z‖ * ‖(1:ℂ) - (u:ℂ)‖ := norm_mul _ _
          _ = ‖z‖ * |1 - u| := by rw [h1u]
          _ ≤ R * 1 :=
              mul_le_mul hz habs (abs_nonneg _) (by linarith)
          _ = R := mul_one R
      rw [Complex.norm_eq_abs, Complex.abs_exp]
      exact Real.exp_le_exp.2 hre
    calc ‖z * Complex.exp (z * (1 - (u:ℂ))) * q.eval ((u:ℂ) * z)‖
        = ‖z‖ * ‖Complex.exp (z * (1 - (u:ℂ)))‖ * ‖q.eval ((u:ℂ) * z)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖z‖ * Real.exp R * (coeffBoundC q * R ^ q.natDegree) :=
          mul_le_mul (mul_le_mul (le_refl _) hexp (norm_nonneg _)
            (norm_nonneg _)) (norm_eval_le_coeffBoundC q hR huz)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      _ = ‖z‖ * Real.exp R * coeffBoundC q * R ^ q.natDegree := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine h.trans_eq ?_
  simp

/-! ## The limit -/

/-- The normalized exponential tends to `0`:
`|C|^p / (p-1)! → 0` for every real `C`. -/
theorem tendsto_abs_pow_div_factorial_pred (C : ℝ) :
    Tendsto (fun p : ℕ => |C| ^ p / (Nat.factorial (p - 1) : ℝ))
      atTop (𝓝 0) := by
  have hg : Tendsto (fun p : ℕ => ((2 * |C|) ^ p / (Nat.factorial p : ℝ)))
      atTop (𝓝 0) :=
    Real.tendsto_pow_div_factorial_atTop (2 * |C|)
  refine squeeze_zero' (Eventually.of_forall fun p => ?_)
    (eventually_atTop.2 ⟨1, fun p hp => ?_⟩) hg
  · exact div_nonneg (pow_nonneg (abs_nonneg _) _)
      (Nat.cast_nonneg _)
  · have hfact : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
      have h : Nat.factorial p = p * Nat.factorial (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        rw [Nat.factorial_succ]
        congr 1
        omega
      exact_mod_cast h
    have h2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by
      have h := Nat.lt_two_pow (n := p)
      have h' : (p : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast h.le
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
    have hAp : |C| ^ p * (p : ℝ) ≤ (2 : ℝ) ^ p * |C| ^ p := by
      rw [mul_comm ((2 : ℝ) ^ p) (|C| ^ p)]
      exact mul_le_mul_of_nonneg_left h2p (pow_nonneg (abs_nonneg _) _)
    rw [div_le_div_iff (Nat.cast_pos.2 (Nat.factorial_pos _))
      (Nat.cast_pos.2 (Nat.factorial_pos _))]
    rw [hfact, mul_pow]
    calc |C| ^ p * ((p : ℝ) * (Nat.factorial (p - 1) : ℝ))
        = (Nat.factorial (p - 1) : ℝ) * (|C| ^ p * (p : ℝ)) := by ring
      _ ≤ (Nat.factorial (p - 1) : ℝ) * ((2 : ℝ) ^ p * |C| ^ p) :=
          mul_le_mul_of_nonneg_left hAp (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ p * |C| ^ p * (Nat.factorial (p - 1) : ℝ) := by ring

/-- The signed form: `C^p / (p-1)! → 0`. -/
theorem tendsto_pow_div_factorial_pred (C : ℝ) :
    Tendsto (fun p : ℕ => C ^ p / (Nat.factorial (p - 1) : ℝ))
      atTop (𝓝 0) := by
  have h := tendsto_abs_pow_div_factorial_pred C
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
  refine h.congr fun p => ?_
  simp only [Function.comp_apply, abs_div, abs_pow, Nat.abs_cast]

/-- With a polynomial factor: `p^m • C^p / (p-1)! → 0`
for every fixed `m` and `C`. -/
theorem tendsto_poly_pow_div_factorial_pred (m : ℕ) (C : ℝ) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ m * C ^ p
      / (Nat.factorial (p - 1) : ℝ)) atTop (𝓝 0) := by
  set D : ℝ := 2 ^ (m + 1) * (|C| + 1) with hD
  have hg : Tendsto (fun p : ℕ => D ^ p / (Nat.factorial p : ℝ))
      atTop (𝓝 0) :=
    Real.tendsto_pow_div_factorial_atTop D
  have hmain : Tendsto (fun p : ℕ => |(p : ℝ) ^ m * C ^ p
      / (Nat.factorial (p - 1) : ℝ)|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun p => abs_nonneg _)
      (eventually_atTop.2 ⟨1, fun p hp => ?_⟩) hg
    have hfact : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
      have h : Nat.factorial p = p * Nat.factorial (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        rw [Nat.factorial_succ]
        congr 1
        omega
      exact_mod_cast h
    have hpm : (p : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ ((m + 1) * p) := by
      have h2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by
        have h := Nat.lt_two_pow (n := p)
        have h' : (p : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast h.le
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
      calc (p : ℝ) ^ (m + 1) ≤ ((2 : ℝ) ^ p) ^ (m + 1) :=
            pow_le_pow_left (Nat.cast_nonneg _) h2p _
        _ = (2 : ℝ) ^ ((m + 1) * p) := by
            rw [show ((2:ℝ) ^ p) ^ (m + 1) = (2:ℝ) ^ (p * (m + 1)) from
              (pow_mul _ _ _).symm, mul_comm p (m + 1)]
    have hCD : (p : ℝ) ^ (m + 1) * |C| ^ p ≤ D ^ p := by
      calc (p : ℝ) ^ (m + 1) * |C| ^ p
          ≤ (2 : ℝ) ^ ((m + 1) * p) * (|C| + 1) ^ p :=
            mul_le_mul hpm (pow_le_pow_left (abs_nonneg _)
              (by linarith [abs_nonneg C]) p) (pow_nonneg (abs_nonneg _) _)
              (pow_nonneg (by positivity) _)
        _ = D ^ p := by
            rw [hD, mul_pow, pow_mul]
    have hfactabs : |(Nat.factorial (p - 1) : ℝ)|
        = (Nat.factorial (p - 1) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast, hfactabs,
      div_le_div_iff (Nat.cast_pos.2 (Nat.factorial_pos _))
        (Nat.cast_pos.2 (Nat.factorial_pos _)), hfact]
    calc (p : ℝ) ^ m * |C| ^ p * ((p : ℝ) * (Nat.factorial (p - 1) : ℝ))
        = (Nat.factorial (p - 1) : ℝ) * ((p : ℝ) ^ (m + 1) * |C| ^ p) := by
          ring
      _ ≤ (Nat.factorial (p - 1) : ℝ) * D ^ p :=
          mul_le_mul_of_nonneg_left hCD (Nat.cast_nonneg _)
      _ = D ^ p * (Nat.factorial (p - 1) : ℝ) := by ring
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hmain

/-- Through primes: arbitrarily large primes make the
normalized exponential smaller than any prescribed `ε`. -/
theorem exists_prime_pow_div_factorial_pred_small (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ p ≥ M, p.Prime ∧ |C| ^ p / (Nat.factorial (p - 1) : ℝ) < ε := by
  have hev : ∀ᶠ p in atTop, |C| ^ p / (Nat.factorial (p - 1) : ℝ) < ε :=
    (tendsto_abs_pow_div_factorial_pred C).eventually (Iio_mem_nhds hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  obtain ⟨p, hpM, hpprime⟩ := Nat.exists_infinite_primes (max N₀ M)
  exact ⟨p, (le_max_right N₀ M).trans hpM,
    hpprime, hN₀ p ((le_max_left N₀ M).trans hpM)⟩

end Lindemann
