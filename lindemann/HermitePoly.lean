/-
HermitePoly.lean — Lindemann lane, Stage 1 (HERMITE), file 1.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
Hermite's polynomial over ℤ and the integrality package at 0.

g_p(x) = x^(p-1) · ∏_{k=1}^{d} (x − k)^p ∈ ℤ[x],  F = Σ_j g_p^[j]
(the sum of all derivatives). Everything integral: the (p−1)!
of the classical f = g/(p−1)! is carried as divisibility.
-/
import Mathlib

open Polynomial Finset

/-- Hermite's polynomial for degree bound `d` and parameter `p`, over ℤ. -/
noncomputable def hermiteG (d p : ℕ) : ℤ[X] :=
  X ^ (p - 1) * ∏ k ∈ Finset.Icc 1 d, (X - C (k : ℤ)) ^ p

/-- The sum-of-all-derivatives operator, truncated past the degree:
derivatives of `hermiteG d p` vanish beyond `(d+1) * p`. -/
noncomputable def hermiteF (d p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range ((d + 1) * p + 1), derivative^[j] (hermiteG d p)

/-- Evaluation of the `k`-th derivative at 0 is `k!` times the `k`-th
coefficient. (The ℤ form of the Niven lane's `eval_zero_iterate_derivative`.) -/
theorem eval_zero_iterate_derivative_int (q : ℤ[X]) (k : ℕ) :
    (derivative^[k] q).eval 0 = (Nat.factorial k : ℤ) * q.coeff k := by
  induction k generalizing q with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih (derivative q), coeff_derivative,
        Nat.factorial_succ]
      push_cast
      ring

/-- Coefficients of `hermiteG d p` vanish below `p - 1` (the `X^(p-1)` factor). -/
theorem hermiteG_coeff_eq_zero_of_lt (d p : ℕ) {j : ℕ} (hj : j < p - 1) :
    (hermiteG d p).coeff j = 0 := by
  unfold hermiteG
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, l⟩ hi
  rw [Finset.mem_antidiagonal] at hi
  have hii : i ≠ p - 1 := by omega
  simp [coeff_X_pow, hii]

/-- Every derivative of `hermiteG d p` at 0 is divisible by `(p-1)!`. -/
theorem fact_dvd_deriv_eval_zero (d p j : ℕ) :
    (Nat.factorial (p - 1) : ℤ) ∣ (derivative^[j] (hermiteG d p)).eval 0 := by
  rw [eval_zero_iterate_derivative_int]
  rcases lt_or_ge j (p - 1) with hj | hj
  · rw [hermiteG_coeff_eq_zero_of_lt d p hj]; simp
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hj
    use (c : ℤ) * (hermiteG d p).coeff j
    rw [hc]; push_cast; ring

/-- Hence `(p-1)!` divides `F(0)`. -/
theorem fact_dvd_hermiteF_eval_zero (d p : ℕ) :
    (Nat.factorial (p - 1) : ℤ) ∣ (hermiteF d p).eval 0 := by
  unfold hermiteF
  rw [eval_finset_sum]
  exact Finset.dvd_sum (fun j _ => fact_dvd_deriv_eval_zero d p j)

/-! ## Shifted package (appended 2026-12-07, Lindemann Stage 1 resume)

Values of the derivatives at `m ∈ [1, d]`, and the mod-`p`
congruence at `0`. Everything over ℤ; `(p-1)!` carried as
divisibility, exactly as in the core above. -/

/-- The shift `x ↦ x + m` commutes with iterated derivatives. -/
theorem iterate_derivative_comp_X_add_C (q : ℤ[X]) (m j : ℕ) :
    derivative^[j] (q.comp (X + C (m : ℤ)))
      = (derivative^[j] q).comp (X + C (m : ℤ)) := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      simp only [Function.iterate_succ_apply, derivative_comp, derivative_add, derivative_X,
        derivative_C, add_zero, one_mul]
      exact ih (derivative q)

/-- The `j`-th derivative at `m`, read off the shifted coefficients. -/
theorem eval_iterate_derivative_at (d p j m : ℕ) :
    (derivative^[j] (hermiteG d p)).eval (m : ℤ)
      = (Nat.factorial j : ℤ)
        * ((hermiteG d p).comp (X + C (m : ℤ))).coeff j := by
  have h := eval_zero_iterate_derivative_int ((hermiteG d p).comp (X + C (m : ℤ))) j
  rw [iterate_derivative_comp_X_add_C, eval_comp] at h
  simpa using h

/-- For `m ∈ [1, d]`, the shifted polynomial `g(x + m)` has an `X^p`
factor: the factor `(X - C m)^p` of `g` becomes `X^p`. -/
theorem hermiteG_comp_X_add_C_factor (d p : ℕ) {m : ℕ} (hm : m ∈ Finset.Icc 1 d) :
    ∃ r : ℤ[X], (hermiteG d p).comp (X + C (m : ℤ)) = X ^ p * r := by
  have hprod := Finset.prod_eq_mul_prod_diff_singleton hm
    (fun k : ℕ => (X + C (m : ℤ) - C (k : ℤ)) ^ p)
  refine ⟨(X + C (m : ℤ)) ^ (p - 1) * ∏ k ∈ Finset.Icc 1 d \ {m},
    (X + C (m : ℤ) - C (k : ℤ)) ^ p, ?_⟩
  have hcomp : (hermiteG d p).comp (X + C (m : ℤ))
      = (X + C (m : ℤ)) ^ (p - 1)
        * ∏ k ∈ Finset.Icc 1 d, (X + C (m : ℤ) - C (k : ℤ)) ^ p := by
    rw [← coe_compRingHom_apply, hermiteG, map_mul, map_pow, map_prod]
    congr 1
    · simp [coe_compRingHom_apply]
    · exact Finset.prod_congr rfl fun k _ => by simp [coe_compRingHom_apply]
  rw [hcomp, hprod]
  have hX : X + C (m : ℤ) - C (m : ℤ) = (X : ℤ[X]) := by simp
  rw [hX]
  ring

/-- Coefficients of the shifted polynomial vanish below `p`. -/
theorem hermiteG_shift_coeff_eq_zero_of_lt (d p : ℕ) {m : ℕ} (hm : m ∈ Finset.Icc 1 d)
    {j : ℕ} (hj : j < p) :
    ((hermiteG d p).comp (X + C (m : ℤ))).coeff j = 0 := by
  obtain ⟨r, hr⟩ := hermiteG_comp_X_add_C_factor d p hm
  rw [hr, coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, l⟩ hi
  rw [Finset.mem_antidiagonal] at hi
  have hii : i ≠ p := by omega
  simp [coeff_X_pow, hii]

/-- Derivatives of order `< p` vanish at every `m ∈ [1, d]`. -/
theorem eval_iterate_derivative_at_mem_eq_zero (d p j : ℕ) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 d) (hj : j < p) :
    (derivative^[j] (hermiteG d p)).eval (m : ℤ) = 0 := by
  rw [eval_iterate_derivative_at, hermiteG_shift_coeff_eq_zero_of_lt d p hm hj, mul_zero]

/-- Every derivative at `m ∈ [1, d]` is divisible by `p!`. -/
theorem fact_dvd_eval_iterate_derivative_at_mem (d p j : ℕ) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 d) :
    (Nat.factorial p : ℤ) ∣ (derivative^[j] (hermiteG d p)).eval (m : ℤ) := by
  rw [eval_iterate_derivative_at]
  rcases lt_or_ge j p with hj | hj
  · rw [hermiteG_shift_coeff_eq_zero_of_lt d p hm hj]; simp
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hj
    use (c : ℤ) * ((hermiteG d p).comp (X + C (m : ℤ))).coeff j
    rw [hc]; push_cast; ring

/-- Hence `p! ∣ F(m)` for `m ∈ [1, d]`. -/
theorem fact_dvd_hermiteF_eval_at_mem (d p : ℕ) {m : ℕ} (hm : m ∈ Finset.Icc 1 d) :
    (Nat.factorial p : ℤ) ∣ (hermiteF d p).eval (m : ℤ) := by
  unfold hermiteF
  rw [eval_finset_sum]
  exact Finset.dvd_sum (fun j _ => fact_dvd_eval_iterate_derivative_at_mem d p j hm)

/-- And `(p-1)! ∣ F(m)` for `m ∈ [1, d]`. -/
theorem fact_pred_dvd_hermiteF_eval_at_mem (d p : ℕ) {m : ℕ} (hm : m ∈ Finset.Icc 1 d) :
    (Nat.factorial (p - 1) : ℤ) ∣ (hermiteF d p).eval (m : ℤ) :=
  dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (Nat.sub_le p 1))
    (fact_dvd_hermiteF_eval_at_mem d p hm)

/-- The product of `1, …, d` over ℤ is `d!`. -/
theorem prod_Icc_one_eq_factorial (d : ℕ) :
    ∏ k ∈ Finset.Icc 1 d, (k : ℤ) = (Nat.factorial d : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1), ih, Nat.factorial_succ]
      push_cast
      ring

/-- The coefficient of `X^(p-1)` in `g`: `∏ (-k)^p = (-1)^(dp) (d!)^p`. -/
theorem hermiteG_coeff_pred (d p : ℕ) :
    (hermiteG d p).coeff (p - 1) = (-1) ^ (d * p) * (Nat.factorial d : ℤ) ^ p := by
  have hP : (∏ k ∈ Finset.Icc 1 d, (X - C (k : ℤ)) ^ p).coeff 0
      = (-1) ^ (d * p) * (Nat.factorial d : ℤ) ^ p := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    have h1 : ∀ k : ℕ, ((X - C (k : ℤ)) ^ p).eval 0 = (-1) ^ p * (k : ℤ) ^ p := by
      intro k
      have : ((X - C (k : ℤ)) ^ p).eval 0 = (-(k : ℤ)) ^ p := by simp
      rw [this, show (-(k : ℤ)) = (-1) * (k : ℤ) by ring, mul_pow]
    rw [Finset.prod_congr rfl (fun k _ => h1 k), Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, Finset.prod_pow, prod_Icc_one_eq_factorial,
      ← pow_mul, Nat.add_sub_cancel]
    congr 1
    rw [mul_comm]
  unfold hermiteG
  rw [coeff_mul, Finset.sum_eq_single (p - 1, 0)]
  · rw [hP]
    simp [coeff_X_pow]
  · rintro ⟨i, l⟩ hmem hne
    rw [Finset.mem_antidiagonal] at hmem
    by_cases hi : i = p - 1
    · exfalso
      exact hne (Prod.ext_iff.mpr ⟨hi, by omega⟩)
    · have h0 : (X ^ (p - 1) : ℤ[X]).coeff i = 0 := by
        simp [coeff_X_pow, hi]
      rw [h0, zero_mul]
  · intro hmem
    rw [Finset.mem_antidiagonal] at hmem
    simp at hmem

/-- `F(0) = (p-1)! · T₀` with `T₀ ≡ (-1)^(dp) (d!)^p (mod p)`. -/
theorem hermiteF_eval_zero_mod (d p : ℕ) (hp : 1 ≤ p) :
    ∃ T₀ : ℤ, (hermiteF d p).eval 0 = (Nat.factorial (p - 1) : ℤ) * T₀
      ∧ T₀ ≡ (-1) ^ (d * p) * (Nat.factorial d : ℤ) ^ p [ZMOD (p : ℤ)] := by
  obtain ⟨T₀, hT₀⟩ := fact_dvd_hermiteF_eval_zero d p
  refine ⟨T₀, hT₀, ?_⟩
  have hsum : (hermiteF d p).eval 0
      = ∑ j ∈ Finset.range ((d + 1) * p + 1),
        (Nat.factorial j : ℤ) * (hermiteG d p).coeff j := by
    unfold hermiteF
    rw [eval_finset_sum]
    exact Finset.sum_congr rfl fun j _ => eval_zero_iterate_derivative_int _ j
  have hmem : p - 1 ∈ Finset.range ((d + 1) * p + 1) := by
    have hle : p ≤ (d + 1) * p := Nat.le_mul_of_pos_left p (by omega)
    rw [Finset.mem_range]; omega
  have hkey : ∀ j : ℕ, ((p : ℤ) * (Nat.factorial (p - 1) : ℤ)) ∣
      ((Nat.factorial j : ℤ) * (hermiteG d p).coeff j
        - (if j = p - 1 then (Nat.factorial (p - 1) : ℤ) * (hermiteG d p).coeff (p - 1)
          else 0)) := by
    intro j
    rcases eq_or_ne j (p - 1) with rfl | hne
    · rw [if_pos rfl, sub_self]; exact dvd_zero _
    · rw [if_neg hne, sub_zero]
      rcases lt_or_ge j (p - 1) with hj | hj
      · rw [hermiteG_coeff_eq_zero_of_lt d p hj]; simp
      · have hjp : p ≤ j := by omega
        have hfact : (Nat.factorial p : ℤ) = (p : ℤ) * (Nat.factorial (p - 1) : ℤ) := by
          obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
          rw [hn]
          simp [Nat.factorial_succ]
        rw [← hfact]
        exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.factorial_dvd_factorial hjp) _
  have hif : ∑ j ∈ Finset.range ((d + 1) * p + 1),
      (if j = p - 1 then (Nat.factorial (p - 1) : ℤ) * (hermiteG d p).coeff (p - 1) else 0)
      = (Nat.factorial (p - 1) : ℤ) * (hermiteG d p).coeff (p - 1) := by
    rw [Finset.sum_ite_eq', if_pos hmem]
  have hdvd : ((p : ℤ) * (Nat.factorial (p - 1) : ℤ)) ∣
      ((hermiteF d p).eval 0
        - (Nat.factorial (p - 1) : ℤ) * (hermiteG d p).coeff (p - 1)) := by
    rw [hsum, ← hif, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => hkey j
  obtain ⟨u, hu⟩ := hdvd
  rw [hT₀] at hu
  have hne0 : (Nat.factorial (p - 1) : ℤ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos (p - 1))).ne'
  have hfac : (Nat.factorial (p - 1) : ℤ) * (T₀ - (hermiteG d p).coeff (p - 1))
      = (Nat.factorial (p - 1) : ℤ) * ((p : ℤ) * u) := by
    linear_combination hu
  have hcancel : (p : ℤ) ∣ (T₀ - (hermiteG d p).coeff (p - 1)) :=
    ⟨u, mul_left_cancel₀ hne0 hfac⟩
  have h3 : (p : ℤ) ∣ (T₀ - (-1) ^ (d * p) * (Nat.factorial d : ℤ) ^ p) := by
    rwa [hermiteG_coeff_pred] at hcancel
  rw [Int.modEq_iff_dvd,
    show (-1 : ℤ) ^ (d * p) * (Nat.factorial d : ℤ) ^ p - T₀
      = -(T₀ - (-1) ^ (d * p) * (Nat.factorial d : ℤ) ^ p) by ring]
  exact dvd_neg.mpr h3

/-! ## The `S` capstone (appended 2026-12-07, Lindemann Stage 1 resume)

The integer `S = ∑ a_k T_k` (with `F(k) = (p-1)! · T_k`) is
nonzero for a prime `p` dividing neither `a₀` nor `d!`. -/

/-- If `F(m) = (p-1)! · T m` at some `m ∈ [1, d]`, then `p ∣ T m`:
the quotient at a shifted point absorbs the extra factor `p`
from `p! ∣ F(m)`. -/
theorem dvd_T_at_mem (d p : ℕ) (hp : 1 ≤ p) {m : ℕ} (hm : m ∈ Finset.Icc 1 d)
    (T : ℕ → ℤ)
    (hTm : (hermiteF d p).eval (m : ℤ) = (Nat.factorial (p - 1) : ℤ) * T m) :
    (p : ℤ) ∣ T m := by
  obtain ⟨u, hu⟩ := fact_dvd_hermiteF_eval_at_mem d p hm
  have hfact : (Nat.factorial p : ℤ) = (Nat.factorial (p - 1) : ℤ) * (p : ℤ) := by
    have hN : Nat.factorial p = Nat.factorial (p - 1) * p := by
      obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
      subst hn
      simp only [Nat.add_sub_cancel]
      rw [Nat.factorial_succ, mul_comm]
    exact_mod_cast hN
  rw [hTm, hfact] at hu
  have hne0 : (Nat.factorial (p - 1) : ℤ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos (p - 1))).ne'
  have hfac : (Nat.factorial (p - 1) : ℤ) * T m
      = (Nat.factorial (p - 1) : ℤ) * ((p : ℤ) * u) := by
    linear_combination hu
  exact ⟨u, mul_left_cancel₀ hne0 hfac⟩

/-- **The integrality package.** Let `T k` be the exact quotients
`F(k) = (p-1)! · T k` for `k ≤ d`, and `S = ∑_{k=0}^{d} a_k T_k`.
For a prime `p` with `p ∤ a₀` and `p ∤ d!`, `S ≠ 0` — indeed
`S ≡ a₀ · (-1)^(dp) (d!)^p ≢ 0 (mod p)`. -/
theorem hermiteS_ne_zero (d p : ℕ) (hp : p.Prime) (a T : ℕ → ℤ)
    (hT : ∀ k ∈ Finset.Icc 0 d,
      (hermiteF d p).eval (k : ℤ) = (Nat.factorial (p - 1) : ℤ) * T k)
    (ha0 : ¬ (p : ℤ) ∣ a 0) (hd : ¬ (p : ℤ) ∣ (Nat.factorial d : ℤ)) :
    (∑ k ∈ Finset.range (d + 1), a k * T k) ≠ 0 := by
  have hp1 : 1 ≤ p := hp.pos
  have hne0 : (Nat.factorial (p - 1) : ℤ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos (p - 1))).ne'
  obtain ⟨T₀, hF0, hmod⟩ := hermiteF_eval_zero_mod d p hp1
  have hT0 := hT 0 (by simp [Finset.mem_Icc])
  have hT0eq : T 0 = T₀ := mul_left_cancel₀ hne0 (hT0.symm.trans hF0)
  have htail : (∑ k ∈ Finset.range (d + 1), a k * T k)
      = a 0 * T 0 + ∑ k ∈ Finset.range d, a (k + 1) * T (k + 1) := by
    rw [Finset.sum_range_succ']
    ring
  have hSmod : (∑ k ∈ Finset.range (d + 1), a k * T k)
      ≡ a 0 * T 0 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, htail]
    have hsub : a 0 * T 0 - (a 0 * T 0 + ∑ k ∈ Finset.range d, a (k + 1) * T (k + 1))
        = -∑ k ∈ Finset.range d, a (k + 1) * T (k + 1) := by ring
    rw [hsub]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro k hk
    have hk' : k < d := Finset.mem_range.mp hk
    apply dvd_mul_of_dvd_right _ (a (k + 1))
    exact dvd_T_at_mem d p hp1 (m := k + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) T
      (hT (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  by_contra hS0
  have hdvdS : (p : ℤ) ∣ a 0 * T 0 := by
    have h := hSmod.symm
    rw [hS0] at h
    exact Int.modEq_zero_iff_dvd.mp h
  rw [hT0eq] at hdvdS
  have hdvd2 : (p : ℤ) ∣ a 0 * ((-1) ^ (d * p) * (Nat.factorial d : ℤ) ^ p) := by
    have hm := Int.ModEq.mul_left (a 0) hmod
    have h : a 0 * ((-1) ^ (d * p) * (Nat.factorial d : ℤ) ^ p) ≡ 0 [ZMOD (p : ℤ)] :=
      hm.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvdS)
    exact Int.modEq_zero_iff_dvd.mp h
  obtain hprime : Prime (p : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    simpa using hp
  rcases hprime.dvd_mul.mp hdvd2 with h | h
  · exact ha0 h
  · rcases hprime.dvd_mul.mp h with h1 | h2
    · have h1' : (p : ℤ) ∣ (1 : ℤ) :=
        dvd_trans h1 ⟨(-1) ^ (d * p), by rw [← mul_pow]; simp⟩
      have hunit : IsUnit (p : ℤ) := isUnit_of_dvd_one h1'
      rw [Int.isUnit_iff] at hunit
      rcases hunit with h | h
      · have hpp : p = 1 := by exact_mod_cast h
        exact hp.ne_one hpp
      · have hge : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
        rw [h] at hge
        norm_num at hge
    · exact hd (hprime.dvd_of_dvd_pow h2)
