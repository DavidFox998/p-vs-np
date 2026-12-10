/-
HermiteIntegral.lean — Lindemann lane, Stage 1 (HERMITE), file 2.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
The analytic package over ℝ: for a real polynomial `q`, with
`F = ∑_j q^{(j)}` the sum of all derivatives, the telescope identity
for the weight `e^{-t}`, the tail limit, the improper integral
`∫₀^∞ e^{-t} q = F(0)`, and the shift/combination identity
`e^k F(0) = F(k) + ∫₀^k e^{k-t} q(t) dt` that Hermite's assembly
consumes. No Mathlib transcendence fact is used; the only
named inputs are the Gamma integral's convergence (for
integrability of `e^{-t} · monomial`) and `Polynomial`'s
`exp` tail limit.
-/
import Mathlib
import HermitePoly

open Polynomial Finset Filter Topology MeasureTheory

/-- The sum of all derivatives of a real polynomial, truncated one
step past the degree (further derivatives vanish). -/
noncomputable def hermiteFReal (q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (q.natDegree + 1), derivative^[j] q

/-- The shift `x ↦ x + a` commutes with iterated derivatives (ℝ form
of File 1's `iterate_derivative_comp_X_add_C`). -/
theorem iterate_derivative_comp_X_add_C_real (q : ℝ[X]) (a : ℝ) (j : ℕ) :
    derivative^[j] (q.comp (X + C a))
      = (derivative^[j] q).comp (X + C a) := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      simp only [Function.iterate_succ_apply, derivative_comp, derivative_add, derivative_X,
        derivative_C, add_zero, one_mul]
      exact ih (derivative q)

/-- `F` commutes with the shift. -/
theorem hermiteFReal_comp_X_add_C (q : ℝ[X]) (a : ℝ) :
    hermiteFReal (q.comp (X + C a)) = (hermiteFReal q).comp (X + C a) := by
  have hdeg : (q.comp (X + C a)).natDegree = q.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have key : (compRingHom (X + C a))
        (∑ j ∈ Finset.range (q.natDegree + 1), derivative^[j] q)
      = ∑ j ∈ Finset.range (q.natDegree + 1), (derivative^[j] q).comp (X + C a) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => coe_compRingHom_apply _ _
  unfold hermiteFReal
  rw [hdeg]
  conv_rhs => rw [← coe_compRingHom_apply]
  rw [key]
  exact Finset.sum_congr rfl fun j _ => iterate_derivative_comp_X_add_C_real q a j

/-- The telescope identity at the polynomial level: `F' = F - q`. -/
theorem derivative_hermiteFReal (q : ℝ[X]) :
    derivative (hermiteFReal q) = hermiteFReal q - q := by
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
  unfold hermiteFReal
  rw [hD, hS, add_sub_cancel_left]

/-- The antiderivative: `d/dt [ -e^{c-t} F(t) ] = e^{c-t} q(t)`. -/
theorem hasDerivAt_antideriv_shift (q : ℝ[X]) (c x : ℝ) :
    HasDerivAt (fun t => -Real.exp (c - t) * (hermiteFReal q).eval t)
      (Real.exp (c - x) * q.eval x) x := by
  have hF : HasDerivAt (fun t => (hermiteFReal q).eval t)
      ((derivative (hermiteFReal q)).eval x) x := (hermiteFReal q).hasDerivAt x
  have hexp : HasDerivAt (fun t => Real.exp (c - t)) (-Real.exp (c - x)) x := by
    have h := ((hasDerivAt_id x).const_sub c).exp
    simpa using h
  have hmul := (hexp.mul hF).neg
  have hval : -((-Real.exp (c - x)) * (hermiteFReal q).eval x
      + Real.exp (c - x) * (derivative (hermiteFReal q)).eval x)
      = Real.exp (c - x) * q.eval x := by
    rw [derivative_hermiteFReal, eval_sub]
    ring
  rw [hval] at hmul
  refine hmul.congr_of_eventuallyEq
    (f₁ := fun t => -Real.exp (c - t) * (hermiteFReal q).eval t)
    (Filter.Eventually.of_forall fun t => by simp only [neg_mul])

/-- The antiderivative at `c = 0`: `d/dt [ -e^{-t} F(t) ] = e^{-t} q(t)`. -/
theorem hasDerivAt_antideriv (q : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => -Real.exp (-t) * (hermiteFReal q).eval t)
      (Real.exp (-x) * q.eval x) x := by
  simpa using hasDerivAt_antideriv_shift q 0 x

/-- **Telescope identity.** `∫₀^A e^{-t} q(t) dt = F(0) - e^{-A} F(A)`,
with the exact remainder `e^{-A} F(A)`. -/
theorem telescope_integral (q : ℝ[X]) (A : ℝ) :
    ∫ t in (0:ℝ)..A, Real.exp (-t) * q.eval t
      = (hermiteFReal q).eval 0 - Real.exp (-A) * (hermiteFReal q).eval A := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) A, HasDerivAt
      (fun t => -Real.exp (-t) * (hermiteFReal q).eval t) (Real.exp (-x) * q.eval x) x :=
    fun x _ => hasDerivAt_antideriv q x
  have hint : IntervalIntegrable (fun t => Real.exp (-t) * q.eval t)
      MeasureTheory.volume 0 A :=
    ((continuous_neg.rexp).mul q.continuous).intervalIntegrable 0 A
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [neg_zero, Real.exp_zero, one_mul]
  ring

/-- **Tail limit.** The telescope remainder vanishes at infinity. -/
theorem tendsto_exp_neg_mul_hermiteFReal_eval (q : ℝ[X]) :
    Tendsto (fun A => Real.exp (-A) * (hermiteFReal q).eval A) atTop (𝓝 0) := by
  refine (Polynomial.tendsto_div_exp_atTop (hermiteFReal q)).congr fun A => ?_
  rw [div_eq_inv_mul, Real.exp_neg]

/-- `e^{-t} q(t)` is integrable on `(0, ∞)`: the polynomial is a
finite sum of monomials, and each monomial against `e^{-t}` is the
Gamma integrand at `s = j + 1`. -/
theorem integrableOn_exp_neg_mul_eval (q : ℝ[X]) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * q.eval t) (Set.Ioi 0) MeasureTheory.volume := by
  have hmono : ∀ j : ℕ, IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ j) (Set.Ioi 0)
      MeasureTheory.volume := by
    intro j
    have h := Real.GammaIntegral_convergent (s := (j : ℝ) + 1) (by positivity)
    have hje : ((j : ℝ) + 1) - 1 = (j : ℝ) := by ring
    refine h.congr_fun_ae (Filter.Eventually.of_forall fun t => by
      simp only [hje, Real.rpow_natCast])
  have hfun : (fun t : ℝ => Real.exp (-t) * q.eval t)
      = fun t => ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * (Real.exp (-t) * t ^ j) := by
    funext t
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [hfun]
  exact integrable_finset_sum _ fun j _ => (hmono j).const_mul _

/-- **Improper integral.** `∫₀^∞ e^{-t} q(t) dt = F(0)`. -/
theorem integral_Ioi_exp_neg_mul_eval (q : ℝ[X]) :
    ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval t = (hermiteFReal q).eval 0 := by
  have hlim : Tendsto (fun t => -Real.exp (-t) * (hermiteFReal q).eval t)
      atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul_hermiteFReal_eval q).neg
    rw [neg_zero] at h
    exact h.congr fun t => by rw [neg_mul]
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t => -Real.exp (-t) * (hermiteFReal q).eval t)
    (f' := fun t => Real.exp (-t) * q.eval t) (a := (0:ℝ)) (m := 0)
    (fun x _ => hasDerivAt_antideriv q x) (integrableOn_exp_neg_mul_eval q) hlim
  rw [h]
  simp only [neg_zero, Real.exp_zero, one_mul]
  ring

/-- The shifted improper integral: `∫₀^∞ e^{-t} q(t + a) dt = F(a)`. -/
theorem integral_Ioi_exp_neg_mul_eval_add (q : ℝ[X]) (a : ℝ) :
    ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (t + a) = (hermiteFReal q).eval a := by
  have hcomp : ∀ t : ℝ, q.eval (t + a) = (q.comp (X + C a)).eval t := by
    intro t
    rw [eval_comp, eval_add, eval_X, eval_C]
  have hcong : (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (t + a))
      = ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (q.comp (X + C a)).eval t :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => by
      simp only [hcomp t])
  rw [hcong, integral_Ioi_exp_neg_mul_eval (q.comp (X + C a)), hermiteFReal_comp_X_add_C,
    eval_comp, eval_add, eval_X, eval_C, zero_add]

/-- **Shift / combination identity.** For `k ≥ 0`,
`e^k F(0) = F(k) + ∫₀^k e^{k-t} q(t) dt`: the value `F(k)` is the
improper integral of the shifted integrand over `(k, ∞)`, and the
remainder is the explicit finite integral over `[0, k]`. -/
theorem exp_mul_hermiteFReal_eval_zero (q : ℝ[X]) {k : ℝ} (hk : 0 ≤ k) :
    Real.exp k * (hermiteFReal q).eval 0
      = (hermiteFReal q).eval k + ∫ t in (0:ℝ)..k, Real.exp (k - t) * q.eval t := by
  have hexp : ∀ t : ℝ, Real.exp (k - t) = Real.exp k * Real.exp (-t) := by
    intro t
    rw [sub_eq_add_neg, Real.exp_add]
  have hfun : ∀ t : ℝ, Real.exp (k - t) * q.eval t
      = Real.exp k * (Real.exp (-t) * q.eval t) := by
    intro t
    rw [hexp t]
    ring
  have hbase : IntegrableOn (fun t => Real.exp k * (Real.exp (-t) * q.eval t)) (Set.Ioi 0)
      MeasureTheory.volume := (integrableOn_exp_neg_mul_eval q).const_mul (Real.exp k)
  have hint : IntegrableOn (fun t => Real.exp (k - t) * q.eval t) (Set.Ioi 0)
      MeasureTheory.volume :=
    hbase.congr_fun (fun t _ => (hfun t).symm) measurableSet_Ioi
  have hIoi : ∫ t in Set.Ioi k, Real.exp (k - t) * q.eval t
      = (hermiteFReal q).eval k := by
    have hlim : Tendsto (fun t => -Real.exp (k - t) * (hermiteFReal q).eval t)
        atTop (𝓝 0) := by
      have h2 := ((tendsto_exp_neg_mul_hermiteFReal_eval q).const_mul (Real.exp k)).neg
      rw [mul_zero, neg_zero] at h2
      refine h2.congr fun t => ?_
      rw [hexp t]
      ring
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun t => -Real.exp (k - t) * (hermiteFReal q).eval t)
      (f' := fun t => Real.exp (k - t) * q.eval t) (a := k) (m := 0)
      (fun x _ => hasDerivAt_antideriv_shift q k x)
      (hint.mono_set (Set.Ioi_subset_Ioi hk)) hlim
    rw [h]
    simp only [sub_self, Real.exp_zero, one_mul]
    ring
  have hsplit : ∫ t in Set.Ioi (0:ℝ), Real.exp (k - t) * q.eval t
      = (∫ t in Set.Ioc (0:ℝ) k, Real.exp (k - t) * q.eval t)
        + ∫ t in Set.Ioi k, Real.exp (k - t) * q.eval t := by
    have hunion : ∫ t in (Set.Ioc (0:ℝ) k ∪ Set.Ioi k), Real.exp (k - t) * q.eval t
        = (∫ t in Set.Ioc (0:ℝ) k, Real.exp (k - t) * q.eval t)
          + ∫ t in Set.Ioi k, Real.exp (k - t) * q.eval t :=
      MeasureTheory.integral_union
        (Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2 ht2) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hk))
    have hset : Set.Ioc (0:ℝ) k ∪ Set.Ioi k = Set.Ioi (0:ℝ) := by
      ext t
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, -⟩ | h)
        · exact h1
        · exact hk.trans_lt h
      · intro h
        by_cases ht : t ≤ k
        · exact Or.inl ⟨h, ht⟩
        · exact Or.inr (lt_of_not_ge ht)
    rwa [hset] at hunion
  calc Real.exp k * (hermiteFReal q).eval 0
      = Real.exp k * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval t := by
        rw [integral_Ioi_exp_neg_mul_eval q]
    _ = ∫ t in Set.Ioi (0:ℝ), Real.exp (k - t) * q.eval t := by
        show Real.exp k • ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval t = _
        rw [← MeasureTheory.integral_smul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => by
          simp only [smul_eq_mul, hfun t])
    _ = (hermiteFReal q).eval k + ∫ t in (0:ℝ)..k, Real.exp (k - t) * q.eval t := by
        rw [hsplit, hIoi, ← intervalIntegral.integral_of_le hk, add_comm]
