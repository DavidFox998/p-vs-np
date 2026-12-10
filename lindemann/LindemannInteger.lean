import Mathlib
import LindemannPsi

/-!
# Lindemann Stage 2, File 2C-3 — the divisibility package

The arithmetic heart of the Lindemann build. Contents:

* the `ℤ`-side at `0`: `(p-1)! ∣ F(0)`, the integer
  `T₀ = F(0)/(p-1)!`, and its congruence
  `T₀ ≡ (M₀^n · (n!)^d)^p (mod p)`;
* integrality of `ℓ·z` at every root `z` of `M`;
* the node integrality: for `k ≥ 1`,
  `ℓ^D · F(kz) = p·(p-1)! · w` with `w` an algebraic
  integer;
* the conjugate values `S_z = aeval z (linQ)`, each an
  algebraic integer congruent to `b₀·ℓ^D·T₀ (mod p)`;
* the norm `N = ∏_z S_z ∈ ℤ`, in the form
  `N = (b₀·ℓ^D·T₀)^d + p·W` with `W` an algebraic integer.

Working tree only; v4.12.0 pin; box 64190817.
-/

namespace Lindemann

open Polynomial

/-- The node-free part of `g`: `h = ∏_{k=1}^n ψ_k^p`. -/
noncomputable def linH (α : ℂ) (n p : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.Icc 1 n, (linPsi α k) ^ p

theorem linG_eq (α : ℂ) (n p : ℕ) :
    linG α n p = X ^ (p - 1) * linH α n p := rfl

/-- `(ψ_k).eval 0 = M.coeff 0 * k^d`. -/
theorem linPsi_eval_zero (α : ℂ) (k : ℕ) :
    (linPsi α k).eval 0 = (linM α).coeff 0 * (k : ℤ) ^ (linD α) := by
  rw [← coeff_zero_eq_eval_zero, linPsi_coeff, if_pos (Nat.zero_le _),
    Nat.sub_zero]

/-- Derivatives of a monomial at `0`. -/
theorem iterate_derivative_X_pow_eval_zero (m e : ℕ) :
    (derivative^[m] ((X : ℤ[X]) ^ e)).eval 0
      = if m = e then (Nat.factorial e : ℤ) else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, coeff_X_pow]
  by_cases h : m = e
  · subst h
    simp [Nat.descFactorial_self]
  · rw [if_neg h, if_neg (by simpa using h)]
    simp

/-- The derivatives of `g` at `0` vanish below `p - 1`. -/
theorem linG_iterate_derivative_eval_zero_of_lt (α : ℂ) (n p j : ℕ)
    (hj : j < p - 1) :
    (derivative^[j] (linG α n p)).eval 0 = 0 := by
  have hterm : ∀ a : ℕ,
      (j.choose a • (derivative^[j - a] ((X : ℤ[X]) ^ (p - 1))
        * derivative^[a] (linH α n p))).eval 0
      = (j.choose a : ℤ)
        * ((derivative^[j - a] ((X : ℤ[X]) ^ (p - 1))).eval 0
          * (derivative^[a] (linH α n p)).eval 0) := by
    intro a
    simp [eval_mul, nsmul_eq_mul]
  rw [linG_eq, iterate_derivative_mul, eval_finset_sum]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  apply Finset.sum_eq_zero
  intro a _
  rw [iterate_derivative_X_pow_eval_zero, if_neg (by omega : j - a ≠ p - 1),
    zero_mul, mul_zero]

/-- The derivatives of `g` at `0`, for `p - 1 ≤ j`: only
the term where `X^{p-1}` is differentiated exactly `p - 1`
times survives the Leibniz expansion. -/
theorem linG_iterate_derivative_eval_zero (α : ℂ) (n p j : ℕ)
    (hj : p - 1 ≤ j) :
    (derivative^[j] (linG α n p)).eval 0
      = (Nat.factorial (p - 1) : ℤ) * (j.choose (p - 1) : ℤ)
        * (derivative^[j - (p - 1)] (linH α n p)).eval 0 := by
  have hterm : ∀ a : ℕ,
      (j.choose a • (derivative^[j - a] ((X : ℤ[X]) ^ (p - 1))
        * derivative^[a] (linH α n p))).eval 0
      = (j.choose a : ℤ)
        * ((derivative^[j - a] ((X : ℤ[X]) ^ (p - 1))).eval 0
          * (derivative^[a] (linH α n p)).eval 0) := by
    intro a
    simp [eval_mul, nsmul_eq_mul]
  rw [linG_eq, iterate_derivative_mul, eval_finset_sum]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  rw [Finset.sum_eq_single (j - (p - 1))]
  · rw [Nat.sub_sub_self hj, iterate_derivative_X_pow_eval_zero,
      if_pos rfl, Nat.choose_symm hj]
    ring
  · intro b hb hbne
    rw [Finset.mem_range] at hb
    rw [iterate_derivative_X_pow_eval_zero,
      if_neg (by omega : j - b ≠ p - 1)]
    simp
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- `(p-1)! ∣ F(0)` over `ℤ`. -/
theorem fact_dvd_linF_eval_zero (α : ℂ) (n p : ℕ) :
    (Nat.factorial (p - 1) : ℤ) ∣ (linF α n p).eval 0 := by
  rw [linF, eval_finset_sum]
  apply Finset.dvd_sum
  intro j _
  by_cases hj : p - 1 ≤ j
  · rw [linG_iterate_derivative_eval_zero α n p j hj]
    exact ⟨_, mul_assoc _ _ _⟩
  · rw [linG_iterate_derivative_eval_zero_of_lt α n p j (by omega)]
    exact dvd_zero _

/-- `T₀ = F(0) / (p-1)!` over `ℤ`. -/
noncomputable def linT0 (α : ℂ) (n p : ℕ) : ℤ :=
  (linF α n p).eval 0 / (Nat.factorial (p - 1) : ℤ)

theorem linF_eval_zero_eq (α : ℂ) (n p : ℕ) :
    (linF α n p).eval 0 = (Nat.factorial (p - 1) : ℤ) * linT0 α n p :=
  (Int.mul_ediv_cancel' (fact_dvd_linF_eval_zero α n p)).symm

/-- In characteristic `p`, the derivative of a `p`-th
power vanishes; hence `p ∣ h^{(m)}(0)` over `ℤ` for
every `m ≥ 1`. -/
theorem dvd_linH_iterate_derivative_eval_zero (α : ℂ) (n p : ℕ)
    (m : ℕ) (hm : 1 ≤ m) : (p : ℤ) ∣ (derivative^[m] (linH α n p)).eval 0 := by
  have hderiv : ∀ (q : ℤ[X]) (j : ℕ),
      (derivative^[j] q).map (Int.castRingHom (ZMod p))
        = derivative^[j] (q.map (Int.castRingHom (ZMod p))) := by
    intro q j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        Polynomial.derivative_map]
  have hcast : (((derivative^[m] (linH α n p)).eval 0 : ℤ) : ZMod p)
      = (derivative^[m] ((linH α n p).map (Int.castRingHom (ZMod p)))).eval 0 := by
    conv_rhs => rw [← coeff_zero_eq_eval_zero, ← hderiv, coeff_map,
      coeff_zero_eq_eval_zero]
    rfl
  have hmap : (linH α n p).map (Int.castRingHom (ZMod p))
      = (∏ k ∈ Finset.Icc 1 n, (linPsi α k).map (Int.castRingHom (ZMod p))) ^ p := by
    have hpc : ∏ k ∈ Finset.Icc 1 n,
          ((linPsi α k) ^ p).map (Int.castRingHom (ZMod p))
        = ∏ k ∈ Finset.Icc 1 n,
          ((linPsi α k).map (Int.castRingHom (ZMod p))) ^ p := by
      apply Finset.prod_congr rfl
      intro k _
      rw [Polynomial.map_pow]
    rw [linH, Polynomial.map_prod, hpc, Finset.prod_pow]
  have hzero : ∀ k : ℕ, derivative^[k] (0 : (ZMod p)[X]) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_zero]
  have hder : ∀ q : (ZMod p)[X], derivative^[m] (q ^ p) = 0 := by
    intro q
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hd : derivative (q ^ p) = 0 := by
      rw [derivative_pow]
      simp [ZMod.natCast_self]
    rw [Function.iterate_succ_apply, hd, hzero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast, hmap, hder]
  simp

/-- The value `h(0) = (M₀^n · (n!)^d)^p`. -/
theorem linH_eval_zero (α : ℂ) (n p : ℕ) :
    (linH α n p).eval 0
      = ((linM α).coeff 0 ^ n * (Nat.factorial n : ℤ) ^ linD α) ^ p := by
  rw [linH, eval_prod]
  have h1 : ∏ k ∈ Finset.Icc 1 n, ((linPsi α k) ^ p).eval 0
      = ∏ k ∈ Finset.Icc 1 n, ((linM α).coeff 0 * (k : ℤ) ^ linD α) ^ p := by
    apply Finset.prod_congr rfl
    intro k _
    rw [eval_pow, linPsi_eval_zero]
  rw [h1]
  have h2 : ∀ k : ℕ, ((linM α).coeff 0 * (k : ℤ) ^ linD α) ^ p
      = (linM α).coeff 0 ^ p * ((k : ℤ) ^ linD α) ^ p := fun k => mul_pow _ _ _
  rw [Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Icc]
  have h4 : ∏ k ∈ Finset.Icc 1 n, (k : ℤ) = (Nat.factorial n : ℤ) := by
    have h5 : ∏ k ∈ Finset.Icc 1 n, k = Nat.factorial n := by
      rw [← Finset.prod_Ico_id_eq_factorial, Nat.Ico_succ_right]
    rw [← h5]
    simp
  have h3 : ∏ k ∈ Finset.Icc 1 n, ((k : ℤ) ^ linD α) ^ p
      = (Nat.factorial n : ℤ) ^ (linD α * p) := by
    simp only [← pow_mul]
    rw [Finset.prod_pow, h4]
  have e1 : ((linM α).coeff 0 ^ p) ^ (n + 1 - 1)
      = ((linM α).coeff 0 ^ n) ^ p := by
    rw [Nat.add_sub_cancel, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have e2 : (Nat.factorial n : ℤ) ^ (linD α * p) = ((Nat.factorial n : ℤ) ^ linD α) ^ p := by
    rw [pow_mul]
  rw [h3, e1, e2, mul_pow]

/-- The congruence `T₀ ≡ (M₀^n · (n!)^d)^p (mod p)`. -/
theorem linT0_modEq (α : ℂ) (n p : ℕ) :
    Int.ModEq p (linT0 α n p)
      (((linM α).coeff 0 ^ n * (Nat.factorial n : ℤ) ^ linD α) ^ p) := by
  have hT : linT0 α n p = ∑ j ∈ Finset.range (linDeg α n p + 1),
      (if p - 1 ≤ j then (j.choose (p - 1) : ℤ)
        * (derivative^[j - (p - 1)] (linH α n p)).eval 0 else 0) := by
    apply mul_left_cancel₀ (a := (Nat.factorial (p - 1) : ℤ))
    · exact_mod_cast (Nat.factorial_pos (p - 1)).ne'
    · rw [← linF_eval_zero_eq, linF, eval_finset_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p - 1 ≤ j
      · rw [if_pos hj, linG_iterate_derivative_eval_zero α n p j hj]
        ring
      · rw [if_neg hj, linG_iterate_derivative_eval_zero_of_lt α n p j
          (by omega)]
        simp
  rw [hT, ← linH_eval_zero, Int.modEq_iff_dvd]
  have hmem : p - 1 ∈ Finset.range (linDeg α n p + 1) := by
    rw [Finset.mem_range, linDeg]
    omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have hterm : (if p - 1 ≤ p - 1 then ((p - 1).choose (p - 1) : ℤ)
      * (derivative^[p - 1 - (p - 1)] (linH α n p)).eval 0 else 0)
      = (linH α n p).eval 0 := by
    rw [if_pos (le_refl _), Nat.choose_self, Nat.sub_self]
    simp
  rw [hterm]
  simp only [sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [dvd_neg]
  apply Finset.dvd_sum
  intro j hj
  rw [Finset.mem_erase] at hj
  by_cases hjj : p - 1 ≤ j
  · rw [if_pos hjj]
    apply Dvd.dvd.mul_left
    apply dvd_linH_iterate_derivative_eval_zero α n p (j - (p - 1))
    omega
  · rw [if_neg hjj]
    exact dvd_zero _


/-- `M`, mapped to `ℂ`, is nonzero. -/
theorem linM_map_ne_zero (hα : IsAlgebraic ℚ α) :
    ((linM α).map (Int.castRingHom ℂ)) ≠ 0 := by
  intro h
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℂ)) :=
    Polynomial.map_injective _ (by
      rw [Int.coe_castRingHom]; exact Int.cast_injective)
  have h0 : linM α = 0 := hinj (by rw [h]; simp)
  exact linM_ne_zero hα h0

/-- `α` itself is a root of `M` over `ℂ`. -/
theorem mem_roots_linM (hα : IsAlgebraic ℚ α) :
    α ∈ ((linM α).map (Int.castRingHom ℂ)).roots := by
  rw [Polynomial.mem_roots (linM_map_ne_zero hα)]
  show ((linM α).map (Int.castRingHom ℂ)).eval α = 0
  rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
  exact linM_aeval_eq_zero

/-- At every root `z` of `M`, the minimal polynomial of
`α` vanishes. -/
theorem aeval_minpoly_eq_zero_of_mem_roots (hα : IsAlgebraic ℚ α) (z : ℂ)
    (hz : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots) :
    aeval z (minpoly ℚ α) = 0 := by
  have hz0 : ((linM α).map (Int.castRingHom ℂ)).eval z = 0 :=
    (Polynomial.mem_roots (linM_map_ne_zero hα)).mp hz
  obtain ⟨b, hb0, hb⟩ := linM_spec (α := α)
  have hcast : ∀ i : ℕ, ((linM α).coeff i : ℂ)
      = (b : ℂ) * ((minpoly ℚ α).coeff i : ℂ) := by
    intro i
    have h2 := congrArg (fun q : ℚ => (q : ℂ)) (hb i)
    simp only [Rat.cast_mul, Rat.cast_intCast] at h2
    exact h2
  have hnat : ((linM α).map (Int.castRingHom ℂ)).natDegree = linD α := by
    have hf : (Int.castRingHom ℂ) (linM α).leadingCoeff ≠ 0 := by
      have h1 : (linM α).leadingCoeff = linL α := by
        rw [linL]
      rw [h1, eq_intCast]
      exact_mod_cast linL_ne_zero hα
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hf, linM_natDegree hα]
  have hsum : (b : ℂ) * aeval z (minpoly ℚ α) = 0 := by
    have e1 : ((linM α).map (Int.castRingHom ℂ)).eval z
        = ∑ i ∈ Finset.range (linD α + 1),
            ((linM α).coeff i : ℂ) * z ^ i := by
      rw [eval_eq_sum_range, hnat]
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_map, eq_intCast]
    have e2 : aeval z (minpoly ℚ α)
        = ∑ i ∈ Finset.range (linD α + 1),
            ((minpoly ℚ α).coeff i : ℂ) * z ^ i := by
      rw [aeval_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def]
      rfl
    rw [e1] at hz0
    rw [e2, Finset.mul_sum]
    rw [← hz0]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcast i]
    ring
  have hb0' : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
  exact (mul_eq_zero.mp hsum).resolve_left hb0'

/-- Every root `z` of `M` has the same minimal
polynomial as `α`. -/
theorem minpoly_eq_of_mem_roots (hα : IsAlgebraic ℚ α) (z : ℂ)
    (hz : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots) :
    minpoly ℚ z = minpoly ℚ α := by
  have hαint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hαint)
    (aeval_minpoly_eq_zero_of_mem_roots hα z hz)
    (minpoly.monic hαint)).symm

/-- `ℓ·z` is an algebraic integer at every root `z`
of `M`. -/
theorem linL_mul_isIntegral_of_mem_roots (hα : IsAlgebraic ℚ α) (z : ℂ)
    (hz : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots) :
    IsIntegral ℤ ((linL α : ℂ) * z) := by
  have hzalg : IsAlgebraic ℚ z :=
    ⟨minpoly ℚ α, minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp hα),
      aeval_minpoly_eq_zero_of_mem_roots hα z hz⟩
  have hminp : minpoly ℚ z = minpoly ℚ α := minpoly_eq_of_mem_roots hα z hz
  have hM : linM z = linM α :=
    congrArg (IsLocalization.integerNormalization (nonZeroDivisors ℤ)) hminp
  have hL : linL z = linL α := congrArg Polynomial.leadingCoeff hM
  have h := linL_mul_isIntegral hzalg
  rwa [hL] at h

/-- The scaled Taylor coefficients of `g` at a node are
algebraic integers: for `z` a root of `M` and every
`j`, `ℓ^D · g^{(j)}(k·z) = j! · B` with
`B ∈ integralClosure ℤ ℂ`. -/
theorem linG_derivative_eval_scaling (hα : IsAlgebraic ℚ α) (z : ℂ)
    (hz : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots) (n p k j : ℕ) :
    ∃ B ∈ integralClosure ℤ ℂ,
      (linL α : ℂ) ^ (linDeg α n p)
        * (derivative^[j] ((linG α n p).map (Int.castRingHom ℂ))).eval
            ((k : ℂ) * z)
      = ((Nat.factorial j : ℕ) : ℂ) * B := by
  classical
  set D := linDeg α n p
  have hℓz : IsIntegral ℤ ((linL α : ℂ) * z) :=
    linL_mul_isIntegral_of_mem_roots hα z hz
  -- the candidate `B`
  refine ⟨∑ m ∈ Finset.range (D + 1),
      ((m + j).choose j : ℂ) * ((linG α n p).coeff (m + j) : ℂ)
        * (linL α : ℂ) ^ (D - m) * ((linL α : ℂ) * ((k : ℂ) * z)) ^ m,
    ?_, ?_⟩
  · -- integrality, term by term
    apply (integralClosure ℤ ℂ).sum_mem
    intro m _
    apply (integralClosure ℤ ℂ).mul_mem
    apply (integralClosure ℤ ℂ).mul_mem
    apply (integralClosure ℤ ℂ).mul_mem
    · exact (integralClosure ℤ ℂ).algebraMap_mem _
    · exact (integralClosure ℤ ℂ).algebraMap_mem _
    · apply (integralClosure ℤ ℂ).pow_mem
      exact (integralClosure ℤ ℂ).algebraMap_mem _
    · apply (integralClosure ℤ ℂ).pow_mem
      have e1 : (linL α : ℂ) * ((k : ℂ) * z) = (k : ℂ) * ((linL α : ℂ) * z) := by
        ring
      rw [e1]
      apply (integralClosure ℤ ℂ).mul_mem
      · exact (integralClosure ℤ ℂ).natCast_mem _
      · exact hℓz
  · -- the identity
    have hnatdeg : ∀ j' : ℕ,
        (derivative^[j'] ((linG α n p).map (Int.castRingHom ℂ))).natDegree
          ≤ D := by
      have h1 : ∀ j' : ℕ, ∀ q : ℂ[X],
          (derivative^[j'] q).natDegree ≤ q.natDegree := by
        intro j' q
        induction j' with
        | zero => exact le_refl _
        | succ j' ih =>
          rw [Function.iterate_succ_apply']
          exact le_trans (le_trans (natDegree_derivative_le _) (Nat.sub_le _ _)) ih
      have h2 : ((linG α n p).map (Int.castRingHom ℂ)).natDegree
          = (linG α n p).natDegree :=
        natDegree_map_eq_of_injective (f := Int.castRingHom ℂ)
          (by rw [Int.coe_castRingHom]; exact Int.cast_injective) _
      intro j'
      refine le_trans (h1 j' _) ?_
      rw [h2]
      exact linG_natDegree_le α n p
    have heval : (derivative^[j] ((linG α n p).map (Int.castRingHom ℂ))).eval
          ((k : ℂ) * z)
        = ∑ m ∈ Finset.range (D + 1),
            ((m + j).descFactorial j : ℂ)
              * ((linG α n p).coeff (m + j) : ℂ) * ((k : ℂ) * z) ^ m := by
      rw [eval_eq_sum_range]
      rw [Finset.sum_subset (s₂ := Finset.range (D + 1))]
      · apply Finset.sum_congr rfl
        intro m _
        rw [coeff_iterate_derivative, coeff_map, eq_intCast]
        simp [nsmul_eq_mul]
      · intro m hm
        rw [Finset.mem_range] at hm ⊢
        have := hnatdeg j
        omega
      · intro m hm1 hm2
        rw [Finset.mem_range] at hm1 hm2
        push_neg at hm2
        have hcoef : (derivative^[j] ((linG α n p).map
            (Int.castRingHom ℂ))).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by
            have := hnatdeg j
            omega)
        rw [hcoef]
        simp
    rw [heval, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    have hmD : m ≤ D := by omega
    have hdesc : ((m + j).descFactorial j : ℂ)
        = ((Nat.factorial j : ℕ) : ℂ) * ((m + j).choose j : ℂ) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + j) j
      rw [h]
      simp
    have hℓ : (linL α : ℂ) ^ (D - m) * (linL α : ℂ) ^ m = (linL α : ℂ) ^ D := by
      rw [← pow_add, Nat.sub_add_cancel hmD]
    have hpow : (linL α : ℂ) ^ D * ((k : ℂ) * z) ^ m
        = (linL α : ℂ) ^ (D - m) * ((linL α : ℂ) * ((k : ℂ) * z)) ^ m := by
      conv_rhs => rw [mul_pow, ← mul_assoc, hℓ]
    calc (linL α : ℂ) ^ D
          * (((m + j).descFactorial j : ℂ)
            * ((linG α n p).coeff (m + j) : ℂ) * ((k : ℂ) * z) ^ m)
        = (((Nat.factorial j : ℕ) : ℂ) * ((m + j).choose j : ℂ))
            * ((linG α n p).coeff (m + j) : ℂ)
            * ((linL α : ℂ) ^ D * ((k : ℂ) * z) ^ m) := by
          rw [hdesc]; ring
      _ = ((Nat.factorial j : ℕ) : ℂ)
            * (((m + j).choose j : ℂ) * ((linG α n p).coeff (m + j) : ℂ)
              * (linL α : ℂ) ^ (D - m)
              * ((linL α : ℂ) * ((k : ℂ) * z)) ^ m) := by
            rw [hpow]; ring

/-- The node integrality: for `1 ≤ k ≤ n` and a root
`z` of `M`, `ℓ^D · F(k·z) = p·(p-1)! · w` with `w` an
algebraic integer. -/
theorem linNode_integral (hα : IsAlgebraic ℚ α) (z : ℂ)
    (hz : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots) (n k : ℕ)
    (hk : k ∈ Finset.Icc 1 n) (p : ℕ) (hp : 1 ≤ p) :
    ∃ w ∈ integralClosure ℤ ℂ,
      (linL α : ℂ) ^ (linDeg α n p)
        * ((linF α n p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * z)
      = ((p * Nat.factorial (p - 1) : ℕ) : ℂ) * w := by
  classical
  set D := linDeg α n p
  have hB : ∀ j : ℕ, ∃ B ∈ integralClosure ℤ ℂ,
      (linL α : ℂ) ^ D
        * (derivative^[j] ((linG α n p).map (Int.castRingHom ℂ))).eval
            ((k : ℂ) * z)
      = ((Nat.factorial j : ℕ) : ℂ) * B :=
    fun j => linG_derivative_eval_scaling hα z hz n p k j
  choose B hBmem hBeq using hB
  have hsj : ∀ j : ℕ, p ≤ j →
      ((p * Nat.factorial (p - 1) : ℕ) : ℂ) * ((Nat.factorial j / Nat.factorial p : ℕ) : ℂ)
        = ((Nat.factorial j : ℕ) : ℂ) := by
    intro j hj
    have hpfact : p * Nat.factorial (p - 1) = Nat.factorial p := by
      obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      show (p' + 1) * Nat.factorial (p' + 1 - 1) = Nat.factorial (p' + 1)
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
    have hdvd : Nat.factorial p ∣ Nat.factorial j :=
      Nat.factorial_dvd_factorial hj
    rw [hpfact]
    have h := Nat.mul_div_cancel' hdvd
    have h2 : ((Nat.factorial p : ℕ) : ℂ) * ((Nat.factorial j / Nat.factorial p : ℕ) : ℂ)
        = ((Nat.factorial p * (Nat.factorial j / Nat.factorial p) : ℕ) : ℂ) := by simp
    rw [h2, h]
  refine ⟨∑ j ∈ Finset.range (D + 1),
      (if j < p then 0 else ((Nat.factorial j / Nat.factorial p : ℕ) : ℂ) * B j), ?_, ?_⟩
  · apply (integralClosure ℤ ℂ).sum_mem
    intro j _
    by_cases hjj : j < p
    · rw [if_pos hjj]
      exact (integralClosure ℤ ℂ).zero_mem
    · rw [if_neg hjj]
      apply (integralClosure ℤ ℂ).mul_mem
      · exact (integralClosure ℤ ℂ).algebraMap_mem _
      · exact hBmem j
  · have hF : ((linF α n p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * z)
        = ∑ j ∈ Finset.range (D + 1),
            (derivative^[j] ((linG α n p).map (Int.castRingHom ℂ))).eval
              ((k : ℂ) * z) := by
      rw [linF_map, eval_finset_sum]
    rw [hF, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hjj : j < p
    · rw [if_pos hjj, mul_zero]
      have hvan : (derivative^[j] ((linG α n p).map
          (Int.castRingHom ℂ))).eval ((k : ℂ) * z) = 0 :=
        linG_derivative_eval_eq_zero hα z hz k hk j hjj
      rw [hvan, mul_zero]
    · rw [if_neg hjj]
      have hge : p ≤ j := by omega
      calc (linL α : ℂ) ^ D
            * (derivative^[j] ((linG α n p).map
                (Int.castRingHom ℂ))).eval ((k : ℂ) * z)
          = ((Nat.factorial j : ℕ) : ℂ) * B j := hBeq j
        _ = ((p * Nat.factorial (p - 1) : ℕ) : ℂ)
              * (((Nat.factorial j / Nat.factorial p : ℕ) : ℂ) * B j) := by
            rw [← hsj j hge]; ring


/-- Evaluating a `ℤ`-polynomial mapped to `ℚ` at a
complex point is evaluating its map to `ℂ`. -/
theorem aeval_map_algebraMap_int (q : ℤ[X]) (y : ℂ) :
    aeval y (q.map (algebraMap ℤ ℚ)) = (q.map (Int.castRingHom ℂ)).eval y := by
  rw [aeval_eq_sum_range, eval_eq_sum_range,
    natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ)
      (algebraMap ℤ ℚ).injective_int q,
    natDegree_map_eq_of_injective (f := Int.castRingHom ℂ)
      (by rw [Int.coe_castRingHom]; exact Int.cast_injective) q]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map, coeff_map, Algebra.smul_def]
  simp

/-- The rational polynomial whose values at the
conjugates of `α` are the scaled conjugate sums. -/
noncomputable def linQ (α β : ℂ) (p : ℕ) : ℚ[X] :=
  C ((linL α : ℚ) ^ (linDeg α (linD β) p) / (Nat.factorial (p - 1) : ℚ))
    * ∑ k ∈ Finset.range (linD β + 1),
        C ((linM β).coeff k : ℚ)
          * ((linF α (linD β) p).map (algebraMap ℤ ℚ)).comp (C (k : ℚ) * X)

/-- The conjugate sum at `w`. -/
noncomputable def linVal (α β : ℂ) (p : ℕ) (w : ℂ) : ℂ := aeval w (linQ α β p)

/-- The evaluation formula: `(p-1)! · S_w` in terms of
`F` at the nodes `k·w`. -/
theorem factorial_mul_linVal (α β : ℂ) (p : ℕ) (w : ℂ) :
    ((Nat.factorial (p - 1) : ℕ) : ℂ) * linVal α β p w
      = (linL α : ℂ) ^ (linDeg α (linD β) p)
        * ∑ k ∈ Finset.range (linD β + 1), ((linM β).coeff k : ℂ)
            * ((linF α (linD β) p).map (Int.castRingHom ℂ)).eval
                ((k : ℂ) * w) := by
  have hinner : ∀ k : ℕ, aeval w (((linF α (linD β) p).map
        (algebraMap ℤ ℚ)).comp (C (k : ℚ) * X))
      = ((linF α (linD β) p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * w) := by
    intro k
    rw [Polynomial.aeval_comp]
    have e1 : aeval w (C (k : ℚ) * X) = (k : ℂ) * w := by simp
    rw [e1]
    exact aeval_map_algebraMap_int _ _
  have hc0 : algebraMap ℚ ℂ ((linL α : ℚ) ^ (linDeg α (linD β) p)
        / (Nat.factorial (p - 1) : ℚ))
      = (linL α : ℂ) ^ (linDeg α (linD β) p)
        / ((Nat.factorial (p - 1) : ℕ) : ℂ) := by
    rw [map_div₀, map_pow]
    simp
  have hfact : ((Nat.factorial (p - 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (p - 1)).ne'
  have hterm : ∀ k ∈ Finset.range (linD β + 1),
      aeval w (C ((linM β).coeff k : ℚ)
          * ((linF α (linD β) p).map (algebraMap ℤ ℚ)).comp (C (k : ℚ) * X))
        = ((linM β).coeff k : ℂ)
            * ((linF α (linD β) p).map (Int.castRingHom ℂ)).eval
                ((k : ℂ) * w) := by
    intro k _
    rw [map_mul, aeval_C, hinner k]
    simp
  have hcan : ((Nat.factorial (p - 1) : ℕ) : ℂ)
        * ((linL α : ℂ) ^ (linDeg α (linD β) p)
          / ((Nat.factorial (p - 1) : ℕ) : ℂ))
      = (linL α : ℂ) ^ (linDeg α (linD β) p) := by
    field_simp
  rw [linVal, linQ, map_mul, map_sum, aeval_C, hc0,
    Finset.sum_congr rfl hterm, ← mul_assoc, hcan]

/-- The pieces `u_k` with `(p-1)! · u_k = ℓ^D · F(kα)`,
each an algebraic integer (for `k` in the summation
range). -/
theorem linU_exists (hα : IsAlgebraic ℚ α) (n p : ℕ) (hp : 1 ≤ p) :
    ∀ k : ℕ, ∃ u ∈ integralClosure ℤ ℂ,
      k ∈ Finset.range (n + 1) →
        ((Nat.factorial (p - 1) : ℕ) : ℂ) * u
          = (linL α : ℂ) ^ (linDeg α n p)
            * ((linF α n p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * α) := by
  intro k
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · refine ⟨(linL α : ℂ) ^ (linDeg α n p) * (linT0 α n p : ℂ), ?_, ?_⟩
      · apply (integralClosure ℤ ℂ).mul_mem
        · apply (integralClosure ℤ ℂ).pow_mem
          exact (integralClosure ℤ ℂ).algebraMap_mem _
        · exact (integralClosure ℤ ℂ).algebraMap_mem _
      · intro _
        subst hk0
        simp only [Nat.cast_zero, zero_mul]
        have e0 : ((linF α n p).map (Int.castRingHom ℂ)).eval 0
            = (((linF α n p).eval 0 : ℤ) : ℂ) := by
          simp [← coeff_zero_eq_eval_zero, coeff_map, eq_intCast]
        rw [e0, linF_eval_zero_eq]
        push_cast
        ring
    · have hkI : k ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        omega
      obtain ⟨w, hw, hweq⟩ := linNode_integral hα α (mem_roots_linM hα) n k hkI p hp
      refine ⟨(p : ℂ) * w, ?_, ?_⟩
      · apply (integralClosure ℤ ℂ).mul_mem
        · exact (integralClosure ℤ ℂ).algebraMap_mem _
        · exact hw
      · intro _
        have hcast : ((Nat.factorial (p - 1) : ℕ) : ℂ) * ((p : ℂ) * w)
            = ((p * Nat.factorial (p - 1) : ℕ) : ℂ) * w := by
          push_cast
          ring
        rw [hcast]
        exact hweq.symm
  · exact ⟨0, (integralClosure ℤ ℂ).zero_mem, fun h => absurd h hk⟩

/-- `S = S_α` is an algebraic integer. -/
theorem linVal_integral (hα : IsAlgebraic ℚ α)
    (p : ℕ) (hp : 1 ≤ p) :
    IsIntegral ℤ (linVal α β p α) := by
  classical
  obtain ⟨u, hu⟩ := Classical.skolem.mp (linU_exists hα (linD β) p hp)
  have humem : ∀ k : ℕ, u k ∈ integralClosure ℤ ℂ := fun k => (hu k).1
  have hueq : ∀ k : ℕ, k ∈ Finset.range (linD β + 1) →
      ((Nat.factorial (p - 1) : ℕ) : ℂ) * u k
        = (linL α : ℂ) ^ (linDeg α (linD β) p)
          * ((linF α (linD β) p).map (Int.castRingHom ℂ)).eval
              ((k : ℂ) * α) := fun k => (hu k).2
  have hsum : linVal α β p α
      = ∑ k ∈ Finset.range (linD β + 1), ((linM β).coeff k : ℂ) * u k := by
    apply mul_left_cancel₀ (a := ((Nat.factorial (p - 1) : ℕ) : ℂ))
    · exact_mod_cast (Nat.factorial_pos (p - 1)).ne'
    · rw [factorial_mul_linVal, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      calc (linL α : ℂ) ^ (linDeg α (linD β) p)
            * (((linM β).coeff k : ℂ)
              * ((linF α (linD β) p).map (Int.castRingHom ℂ)).eval
                  ((k : ℂ) * α))
          = ((linM β).coeff k : ℂ)
              * ((linL α : ℂ) ^ (linDeg α (linD β) p)
                * ((linF α (linD β) p).map (Int.castRingHom ℂ)).eval
                    ((k : ℂ) * α)) := by ring
        _ = ((linM β).coeff k : ℂ)
              * (((Nat.factorial (p - 1) : ℕ) : ℂ) * u k) := by
            rw [← hueq k hk]
        _ = ((Nat.factorial (p - 1) : ℕ) : ℂ)
              * (((linM β).coeff k : ℂ) * u k) := by ring
  have hmem : (∑ k ∈ Finset.range (linD β + 1),
        ((linM β).coeff k : ℂ) * u k) ∈ integralClosure ℤ ℂ := by
    apply (integralClosure ℤ ℂ).sum_mem
    intro k _
    apply (integralClosure ℤ ℂ).mul_mem
    · exact (integralClosure ℤ ℂ).algebraMap_mem _
    · exact humem k
  rw [← hsum] at hmem
  exact hmem

/-- At every root `z` of `M`, `S_z = c + p·W` with `W`
an algebraic integer, where `c = ℓ^D · b₀ · T₀ ∈ ℤ`. -/
theorem linVal_eq_add_mul (hα : IsAlgebraic ℚ α)
    (z : ℂ) (hz : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ W ∈ integralClosure ℤ ℂ,
      linVal α β p z
        = ((linL α : ℤ) ^ (linDeg α (linD β) p) * (linM β).coeff 0
            * linT0 α (linD β) p : ℂ)
          + (p : ℂ) * W := by
  classical
  set n := linD β
  set D := linDeg α n p
  have hfact : ((Nat.factorial (p - 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (p - 1)).ne'
  -- node witnesses at `z`, packaged non-dependently
  have hw : ∀ k : ℕ, ∃ w ∈ integralClosure ℤ ℂ,
      k ∈ Finset.Icc 1 n →
        (linL α : ℂ) ^ D
          * ((linF α n p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * z)
        = ((p * Nat.factorial (p - 1) : ℕ) : ℂ) * w := by
    intro k
    by_cases hk : k ∈ Finset.Icc 1 n
    · obtain ⟨w, hwm, hwe⟩ := linNode_integral hα z hz n k hk p hp
      exact ⟨w, hwm, fun _ => hwe⟩
    · exact ⟨0, (integralClosure ℤ ℂ).zero_mem, fun h => absurd h hk⟩
  obtain ⟨w, hw'⟩ := Classical.skolem.mp hw
  have hwmem : ∀ k : ℕ, w k ∈ integralClosure ℤ ℂ := fun k => (hw' k).1
  have hweq : ∀ k : ℕ, k ∈ Finset.Icc 1 n →
      (linL α : ℂ) ^ D
          * ((linF α n p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * z)
        = ((p * Nat.factorial (p - 1) : ℕ) : ℂ) * w k :=
    fun k => (hw' k).2
  refine ⟨∑ k ∈ Finset.Icc 1 n, ((linM β).coeff k : ℂ) * w k, ?_, ?_⟩
  · apply (integralClosure ℤ ℂ).sum_mem
    intro k _
    apply (integralClosure ℤ ℂ).mul_mem
    · exact (integralClosure ℤ ℂ).algebraMap_mem _
    · exact hwmem k
  · apply mul_left_cancel₀ hfact
    have hsplit : ∑ k ∈ Finset.range (n + 1),
          ((linM β).coeff k : ℂ)
            * ((linF α n p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * z)
        = ((linM β).coeff 0 : ℂ)
            * ((linF α n p).map (Int.castRingHom ℂ)).eval 0
          + ∑ k ∈ Finset.Icc 1 n, ((linM β).coeff k : ℂ)
              * ((linF α n p).map (Int.castRingHom ℂ)).eval ((k : ℂ) * z) := by
      have hset : Finset.range (n + 1) = {0} ∪ Finset.Icc 1 n := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_union, Finset.sum_singleton]
      · simp
      · rw [Finset.disjoint_singleton_left]
        simp
    have e0 : ((linF α n p).map (Int.castRingHom ℂ)).eval 0
        = (((linF α n p).eval 0 : ℤ) : ℂ) := by
      simp [← coeff_zero_eq_eval_zero, coeff_map, eq_intCast]
    have hpf : ((p * Nat.factorial (p - 1) : ℕ) : ℂ)
        = ((Nat.factorial (p - 1) : ℕ) : ℂ) * (p : ℂ) := by
      push_cast
      ring
    calc ((Nat.factorial (p - 1) : ℕ) : ℂ) * linVal α β p z
        = (linL α : ℂ) ^ D
            * ∑ k ∈ Finset.range (n + 1), ((linM β).coeff k : ℂ)
                * ((linF α n p).map (Int.castRingHom ℂ)).eval
                    ((k : ℂ) * z) := factorial_mul_linVal α β p z
      _ = (linL α : ℂ) ^ D
            * (((linM β).coeff 0 : ℂ)
                * ((linF α n p).map (Int.castRingHom ℂ)).eval 0
              + ∑ k ∈ Finset.Icc 1 n, ((linM β).coeff k : ℂ)
                  * ((linF α n p).map (Int.castRingHom ℂ)).eval
                      ((k : ℂ) * z)) := by rw [hsplit]
      _ = ((Nat.factorial (p - 1) : ℕ) : ℂ)
            * ((linL α : ℂ) ^ D * (linM β).coeff 0 * (linT0 α n p : ℂ))
          + ((Nat.factorial (p - 1) : ℕ) : ℂ)
              * ∑ k ∈ Finset.Icc 1 n, (p : ℂ)
                  * (((linM β).coeff k : ℂ) * w k) := by
          have h0 : (linL α : ℂ) ^ D
                * (((linM β).coeff 0 : ℂ)
                  * ((linF α n p).map (Int.castRingHom ℂ)).eval 0)
              = ((Nat.factorial (p - 1) : ℕ) : ℂ)
                  * ((linL α : ℂ) ^ D * (linM β).coeff 0
                    * (linT0 α n p : ℂ)) := by
            rw [e0, linF_eval_zero_eq]
            push_cast
            ring
          have hsum2 : (linL α : ℂ) ^ D
                * ∑ k ∈ Finset.Icc 1 n, ((linM β).coeff k : ℂ)
                    * ((linF α n p).map (Int.castRingHom ℂ)).eval
                        ((k : ℂ) * z)
              = ((Nat.factorial (p - 1) : ℕ) : ℂ)
                  * ∑ k ∈ Finset.Icc 1 n, (p : ℂ)
                      * (((linM β).coeff k : ℂ) * w k) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            have e := hweq k hk
            rw [hpf] at e
            calc (linL α : ℂ) ^ D
                  * (((linM β).coeff k : ℂ)
                    * ((linF α n p).map (Int.castRingHom ℂ)).eval
                        ((k : ℂ) * z))
                = ((linM β).coeff k : ℂ)
                    * ((linL α : ℂ) ^ D
                      * ((linF α n p).map (Int.castRingHom ℂ)).eval
                          ((k : ℂ) * z)) := by ring
              _ = ((linM β).coeff k : ℂ)
                    * ((((Nat.factorial (p - 1) : ℕ) : ℂ) * (p : ℂ))
                      * w k) := by rw [e]
              _ = ((Nat.factorial (p - 1) : ℕ) : ℂ)
                    * ((p : ℂ) * (((linM β).coeff k : ℂ) * w k)) := by ring
          rw [mul_add, h0, hsum2]
      _ = ((Nat.factorial (p - 1) : ℕ) : ℂ)
            * (((linL α : ℂ) ^ D * ((linM β).coeff 0 : ℂ)
                  * (linT0 α n p : ℂ))
                + (p : ℂ) * ∑ k ∈ Finset.Icc 1 n,
                    ((linM β).coeff k : ℂ) * w k) := by
          rw [← Finset.mul_sum]
          ring


/-- Products of `c + p·W` terms over a multiset:
the product is `c^(card) + p·W'`. -/
theorem prod_map_add_mul (s : Multiset ℂ) (c : ℤ) (p : ℕ)
    (W : ℂ → ℂ) (hW : ∀ z ∈ s, W z ∈ integralClosure ℤ ℂ)
    (val : ℂ → ℂ) (hval : ∀ z ∈ s, val z = (c : ℂ) + (p : ℂ) * W z) :
    ∃ W' ∈ integralClosure ℤ ℂ,
      (s.map val).prod = (c : ℂ) ^ (Multiset.card s) + (p : ℂ) * W' := by
  induction s using Multiset.induction with
  | empty =>
    exact ⟨0, (integralClosure ℤ ℂ).zero_mem, by simp⟩
  | cons a s ih =>
    obtain ⟨W', hW'mem, hW'⟩ := ih
      (fun z hz => hW z (Multiset.mem_cons_of_mem hz))
      (fun z hz => hval z (Multiset.mem_cons_of_mem hz))
    refine ⟨W a * (c : ℂ) ^ Multiset.card s + ((c : ℂ) + (p : ℂ) * W a) * W',
      ?_, ?_⟩
    · apply (integralClosure ℤ ℂ).add_mem
      · apply (integralClosure ℤ ℂ).mul_mem
        · exact hW a (Multiset.mem_cons_self a s)
        · apply (integralClosure ℤ ℂ).pow_mem
          exact (integralClosure ℤ ℂ).algebraMap_mem _
      · apply (integralClosure ℤ ℂ).mul_mem _ hW'mem
        apply (integralClosure ℤ ℂ).add_mem
        · exact (integralClosure ℤ ℂ).algebraMap_mem _
        · apply (integralClosure ℤ ℂ).mul_mem
          · exact (integralClosure ℤ ℂ).algebraMap_mem _
          · exact hW a (Multiset.mem_cons_self a s)
    · rw [Multiset.map_cons, Multiset.prod_cons,
        hval a (Multiset.mem_cons_self a s), hW', Multiset.card_cons, pow_succ]
      ring

/-- The norm package: an integer `N` casting to the
product of the `S_z` over the roots of `M`, with the
congruence `N ≡ c^d (mod p)` up to an algebraic-integer
error term. -/
theorem linNorm_exists (hα : IsAlgebraic ℚ α)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ N : ℤ, ((N : ℂ))
        = (((linM α).map (Int.castRingHom ℂ)).roots.map (linVal α β p)).prod
      ∧ ∃ W ∈ integralClosure ℤ ℂ, ((N : ℂ))
        = (((linL α ^ (linDeg α (linD β) p) * (linM β).coeff 0
            * linT0 α (linD β) p : ℤ) : ℂ)) ^ (linD α) + (p : ℂ) * W := by
  classical
  have hαint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
  set pb := IntermediateField.adjoin.powerBasis hαint
  haveI : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {α}) := pb.finite
  have hgen0 : aeval α (minpoly ℚ pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    exact minpoly.aeval ℚ α
  set σ₀ : ↥(IntermediateField.adjoin ℚ {α}) →ₐ[ℚ] ℂ := pb.lift α hgen0
  have hσ₀gen : σ₀ (IntermediateField.AdjoinSimple.gen ℚ α) = α := by
    have h := pb.lift_gen α hgen0
    rwa [IntermediateField.adjoin.powerBasis_gen] at h
  set S : ↥(IntermediateField.adjoin ℚ {α}) :=
    aeval (IntermediateField.AdjoinSimple.gen ℚ α) (linQ α β p) with hS
  have hσ₀S : σ₀ S = linVal α β p α := by
    show σ₀ S = aeval α (linQ α β p)
    rw [hS, ← Polynomial.aeval_algHom_apply, hσ₀gen]
  set σ₀ℤ : ↥(IntermediateField.adjoin ℚ {α}) →ₐ[ℤ] ℂ :=
    ⟨σ₀.toRingHom, fun r => by
      have e1 : algebraMap ℤ ↥(IntermediateField.adjoin ℚ {α}) r
          = (r : ↥(IntermediateField.adjoin ℚ {α})) := eq_intCast _ _
      have e2 : algebraMap ℤ ℂ r = (r : ℂ) := eq_intCast _ _
      rw [e1, e2]
      exact map_intCast σ₀ r⟩
  have hσ₀S' : σ₀ℤ S = linVal α β p α := by
    show σ₀ S = linVal α β p α
    exact hσ₀S
  have hSint : IsIntegral ℤ S :=
    (isIntegral_algHom_iff σ₀ℤ
      (fun x y h => σ₀.injective (show σ₀ x = σ₀ y from h))).mp
      (hσ₀S' ▸ linVal_integral hα p hp)
  have hnormint : IsIntegral ℤ (Algebra.norm ℚ S) :=
    Algebra.isIntegral_norm ℚ hSint
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnormint
  have haroots : (minpoly ℚ pb.gen).aroots ℂ
      = ((linM α).map (Int.castRingHom ℂ)).roots := by
    show ((minpoly ℚ pb.gen).map (algebraMap ℚ ℂ)).roots = _
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    obtain ⟨b, hb0, hb⟩ := linM_spec (α := α)
    have hcast : ∀ i : ℕ, ((linM α).coeff i : ℂ)
        = (b : ℂ) * ((minpoly ℚ α).coeff i : ℂ) := by
      intro i
      have h2 := congrArg (fun q : ℚ => (q : ℂ)) (hb i)
      simp only [Rat.cast_mul, Rat.cast_intCast] at h2
      exact h2
    have hMc : ((linM α).map (Int.castRingHom ℂ))
        = C (b : ℂ) * ((minpoly ℚ α).map (algebraMap ℚ ℂ)) := by
      apply Polynomial.ext
      intro i
      rw [coeff_map, coeff_C_mul, coeff_map, eq_intCast, hcast i]
      rfl
    rw [hMc, Polynomial.roots_C_mul _ (show (b : ℂ) ≠ 0 by exact_mod_cast hb0)]
  have hnodup : (((linM α).map (Int.castRingHom ℂ)).roots).Nodup := by
    rw [← haroots]
    show ((minpoly ℚ pb.gen).map (algebraMap ℚ ℂ)).roots.Nodup
    exact Polynomial.nodup_roots
      ((PerfectField.separable_of_irreducible
        (minpoly.irreducible pb.isIntegral_gen)).map)
  have hprod : ((N : ℂ))
      = (((linM α).map (Int.castRingHom ℂ)).roots.map (linVal α β p)).prod := by
    have hcast : ((N : ℂ)) = algebraMap ℚ ℂ (Algebra.norm ℚ S) := by
      have e : algebraMap ℚ ℂ (Algebra.norm ℚ S) = ((N : ℤ) : ℂ) := by
        rw [← hN, ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ]
        exact eq_intCast _ _
      exact e.symm
    have e1 : algebraMap ℚ ℂ (Algebra.norm ℚ S)
        = ∏ σ : ↥(IntermediateField.adjoin ℚ {α}) →ₐ[ℚ] ℂ,
            linVal α β p (σ pb.gen) := by
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ S]
      apply Finset.prod_congr rfl
      intro σ _
      show σ S = aeval (σ pb.gen) (linQ α β p)
      rw [hS, ← Polynomial.aeval_algHom_apply,
        IntermediateField.adjoin.powerBasis_gen]
    have e2 : ∏ σ : ↥(IntermediateField.adjoin ℚ {α}) →ₐ[ℚ] ℂ,
          linVal α β p (σ pb.gen)
        = ∏ y : {y // y ∈ (minpoly ℚ pb.gen).aroots ℂ}, linVal α β p y :=
      Fintype.prod_equiv pb.liftEquiv' _ _ (fun σ => rfl)
    have e3 : ∏ y : {y // y ∈ (minpoly ℚ pb.gen).aroots ℂ}, linVal α β p y
        = ∏ y : {y // y ∈ ((linM α).map (Int.castRingHom ℂ)).roots},
            linVal α β p y :=
      Fintype.prod_equiv (Equiv.subtypeEquivRight
        (fun y : ℂ => by rw [haroots])) _ _ (fun y => rfl)
    have e4 : ∏ y : {y // y ∈ ((linM α).map (Int.castRingHom ℂ)).roots},
          linVal α β p y
        = (((linM α).map (Int.castRingHom ℂ)).roots.map
            (linVal α β p)).prod := by
      have f1 : ∏ y : {y // y ∈ ((linM α).map (Int.castRingHom ℂ)).roots},
            linVal α β p y
          = ∏ y : ↥(((linM α).map (Int.castRingHom ℂ)).roots.toFinset),
              linVal α β p y :=
        Fintype.prod_equiv (Equiv.subtypeEquivRight
          (fun y : ℂ => (Multiset.mem_toFinset).symm)) _ _ (fun y => rfl)
      have f2 : ∏ y : ↥(((linM α).map (Int.castRingHom ℂ)).roots.toFinset),
            linVal α β p y
          = ∏ y ∈ ((linM α).map (Int.castRingHom ℂ)).roots.toFinset,
              linVal α β p y :=
        Finset.prod_attach _ _
      have f3 : ∏ y ∈ ((linM α).map (Int.castRingHom ℂ)).roots.toFinset,
            linVal α β p y
          = (((linM α).map (Int.castRingHom ℂ)).roots.map
              (linVal α β p)).prod := by
        rw [Finset.prod_multiset_map_count]
        apply Finset.prod_congr rfl
        intro m hm
        rw [Multiset.count_eq_one_of_mem hnodup
          (Multiset.mem_toFinset.mp hm), pow_one]
      rw [f1, f2, f3]
    rw [hcast, e1, e2, e3, e4]
  refine ⟨N, hprod, ?_⟩
  -- the congruence, via the multiset product lemma
  have hW2 : ∀ z : ℂ, ∃ W ∈ integralClosure ℤ ℂ,
      z ∈ ((linM α).map (Int.castRingHom ℂ)).roots →
        linVal α β p z
          = ((linL α : ℂ) ^ (linDeg α (linD β) p)
              * ((linM β).coeff 0 : ℂ) * (linT0 α (linD β) p : ℂ))
            + (p : ℂ) * W := by
    intro z
    by_cases hz : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots
    · obtain ⟨W, hWm, hWe⟩ := linVal_eq_add_mul hα z hz p hp
      exact ⟨W, hWm, fun _ => hWe⟩
    · exact ⟨0, (integralClosure ℤ ℂ).zero_mem, fun h => absurd h hz⟩
  obtain ⟨W, hW'⟩ := Classical.skolem.mp hW2
  have hWmem : ∀ z : ℂ, W z ∈ integralClosure ℤ ℂ := fun z => (hW' z).1
  have hWeq : ∀ z : ℂ, z ∈ ((linM α).map (Int.castRingHom ℂ)).roots →
      linVal α β p z
        = ((linL α : ℂ) ^ (linDeg α (linD β) p)
            * ((linM β).coeff 0 : ℂ) * (linT0 α (linD β) p : ℂ))
          + (p : ℂ) * W z := fun z => (hW' z).2
  have hcastc : (((linL α ^ (linDeg α (linD β) p) * (linM β).coeff 0
      * linT0 α (linD β) p : ℤ) : ℂ))
    = (linL α : ℂ) ^ (linDeg α (linD β) p)
        * ((linM β).coeff 0 : ℂ) * (linT0 α (linD β) p : ℂ) := by
    push_cast
    ring
  obtain ⟨W', hW'mem, hW'eq⟩ := prod_map_add_mul
    (((linM α).map (Int.castRingHom ℂ)).roots)
    (linL α ^ (linDeg α (linD β) p) * (linM β).coeff 0
      * linT0 α (linD β) p)
    p W (fun z _ => hWmem z) (linVal α β p)
    (fun z hz => by rw [hcastc]; exact hWeq z hz)
  refine ⟨W', hW'mem, ?_⟩
  rw [hprod, hW'eq, linM_card_roots]

open Classical in
/-- The norm `N(S) ∈ ℤ`, by choice from `linNorm_exists`
(`0` when the hypotheses fail). -/
noncomputable def linNorm (α β : ℂ) (p : ℕ) : ℤ :=
  if h : IsAlgebraic ℚ α ∧ IsAlgebraic ℚ β ∧ 1 ≤ p then
    Classical.choose (linNorm_exists (β := β) h.1 p h.2.2)
  else 0

/-- The two specs of `linNorm`. -/
theorem linNorm_spec (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (p : ℕ) (hp : 1 ≤ p) :
    ((linNorm α β p : ℂ))
        = (((linM α).map (Int.castRingHom ℂ)).roots.map (linVal α β p)).prod
      ∧ ∃ W ∈ integralClosure ℤ ℂ, ((linNorm α β p : ℂ))
        = (((linL α ^ (linDeg α (linD β) p) * (linM β).coeff 0
            * linT0 α (linD β) p : ℤ) : ℂ)) ^ (linD α) + (p : ℂ) * W := by
  have h := Classical.choose_spec (linNorm_exists (β := β) hα p hp)
  rw [linNorm, dif_pos ⟨hα, hβ, hp⟩]
  exact h

/-- `N(S) ≡ c^d (mod p)` in `ℤ`. -/
theorem linNorm_modEq (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (p : ℕ) (hp : 1 ≤ p) :
    (linNorm α β p : ℤ) ≡ ((linL α ^ (linDeg α (linD β) p)
        * (linM β).coeff 0 * linT0 α (linD β) p) ^ (linD α)) [ZMOD p] := by
  obtain ⟨_hprod, W, hWmem, hWeq⟩ := linNorm_spec hα hβ p hp
  set c : ℤ := linL α ^ (linDeg α (linD β) p) * (linM β).coeff 0
    * linT0 α (linD β) p with hc
  have h2 : (p : ℂ) * W = (((linNorm α β p - c ^ (linD α) : ℤ)) : ℂ) := by
    have hcc : ((c : ℂ)) ^ (linD α)
        = (((linL α ^ (linDeg α (linD β) p) * (linM β).coeff 0
            * linT0 α (linD β) p : ℤ) : ℂ)) ^ (linD α) := by
      rw [hc]
    rw [← hcc] at hWeq
    have e : (p : ℂ) * W
        = ((linNorm α β p : ℂ)) - ((c : ℂ)) ^ (linD α) := by
      rw [hWeq]
      ring
    rw [e]
    push_cast
    ring
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : p ≠ 0)
  set q : ℚ := ((linNorm α β p - c ^ (linD α) : ℤ) : ℚ) / (p : ℚ) with hq
  have hWq : W = ((q : ℚ) : ℂ) := by
    have e1 : ((q : ℚ) : ℂ)
        = (((linNorm α β p - c ^ (linD α) : ℤ)) : ℂ) / (p : ℂ) := by
      rw [hq]
      simp [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [e1, eq_div_iff hp0, mul_comm]
    exact h2
  have hW2 : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
    have e : algebraMap ℚ ℂ q = W := hWq.symm
    rw [e]
    exact hWmem
  have hqint : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (NoZeroSMulDivisors.algebraMap_injective ℚ ℂ)).mp
      hW2
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
  apply Int.modEq_iff_dvd.mpr
  have hm' : (m : ℚ) = q := hm
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have e : ((linNorm α β p - c ^ (linD α) : ℤ) : ℚ) = (p : ℚ) * (m : ℚ) := by
    have hmq : (m : ℚ) * (p : ℚ)
        = ((linNorm α β p - c ^ (linD α) : ℤ) : ℚ) :=
      (eq_div_iff hpq).mp (hm'.trans hq)
    rw [mul_comm] at hmq
    exact hmq.symm
  have e' : ((c ^ (linD α) - linNorm α β p : ℤ) : ℚ)
      = (p : ℚ) * ((-m : ℤ) : ℚ) := by
    have hneg : ((c ^ (linD α) - linNorm α β p : ℤ) : ℚ)
        = -(((linNorm α β p - c ^ (linD α) : ℤ)) : ℚ) := by
      push_cast
      ring
    rw [hneg, e]
    push_cast
    ring
  exact ⟨-m, by exact_mod_cast e'⟩

end Lindemann

