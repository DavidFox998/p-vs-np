/-
HermiteE.lean — Lindemann lane, Stage 1 (HERMITE), file 4.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
Assembly only: Files 1–3 are imported, not re-proved.

  File 1 (HermitePoly): integrality over ℤ — `(p-1)! ∣ F(k)`
  for `k ≤ d`, and `hermiteS_ne_zero`: `S = ∑ a_k T_k ≠ 0`
  for a prime `p` dividing neither `a₀` nor `d!`, where
  `F(k) = (p-1)! · T k`.
  File 2 (HermiteIntegral): over ℝ,
  `e^k F(0) = F(k) + ∫₀^k e^{k−t} g(t) dt`.
  File 3 (HermiteBound): through arbitrarily large primes,
  `|∑ a_k R_k| / (p-1)! < 1`.

Collision: if `∑_{k=0}^d a_k e^k = 0` with `a₀ ≠ 0`, the
combination identity gives `(p-1)! · S = −∑ a_k R_k` over ℝ,
hence `(p-1)! ≤ (p-1)! · |S| = |∑ a_k R_k| < (p-1)!` —
impossible. So no such integer relation exists; clearing
denominators, no nonzero rational polynomial vanishes at
`e` either: `e` is transcendental over ℚ.
-/
import Mathlib
import HermitePoly
import HermiteIntegral
import HermiteBound

open Polynomial Finset Filter Topology MeasureTheory

/-- Mapping an integer polynomial to `ℝ` commutes with
iterated derivatives. -/
theorem derivative_iterate_map_intCast (q : ℤ[X]) (j : ℕ) :
    derivative^[j] (q.map (Int.castRingHom ℝ))
      = (derivative^[j] q).map (Int.castRingHom ℝ) := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, Polynomial.derivative_map]

/-- **Bridge.** File 2's real `F` of File 3's real `g` is the
real image of File 1's integer `F`: the two truncations agree
because derivatives of `g` vanish past its degree, which is
at most `(d + 1) * p` (File 3). -/
theorem hermiteFReal_hermiteGReal (d p : ℕ) :
    hermiteFReal (hermiteGReal d p) = (hermiteF d p).map (Int.castRingHom ℝ) := by
  have hnd : (hermiteGReal d p).natDegree ≤ (d + 1) * p :=
    natDegree_hermiteGReal_le d p
  have hsum : (∑ j ∈ Finset.range ((hermiteGReal d p).natDegree + 1),
        derivative^[j] (hermiteGReal d p))
      = ∑ j ∈ Finset.range ((d + 1) * p + 1), derivative^[j] (hermiteGReal d p) := by
    apply Finset.sum_subset (Finset.range_subset.2 (by omega))
    intro j hj hjnot
    rw [Finset.mem_range] at hj hjnot
    exact iterate_derivative_eq_zero (by omega)
  unfold hermiteFReal hermiteF
  rw [hsum, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun j _ => derivative_iterate_map_intCast (hermiteG d p) j

/-- **Bridge, evaluated.** The real `F` at a natural point `k`
is the cast of File 1's integer `F` at `k`. -/
theorem hermiteFReal_eval_int (d p k : ℕ) :
    (hermiteFReal (hermiteGReal d p)).eval (k : ℝ)
      = Int.cast ((hermiteF d p).eval (k : ℤ)) := by
  rw [hermiteFReal_hermiteGReal, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval_eq_sum_range, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rfl

/-- **Bridge, remainder.** File 3's remainder is File 2's
interval integral. -/
theorem hermiteRemainder_eq_intervalIntegral (d p k : ℕ) :
    hermiteRemainder d p k
      = ∫ t in (0:ℝ)..(k:ℝ), Real.exp ((k:ℝ) - t) * (hermiteGReal d p).eval t :=
  (intervalIntegral.integral_of_le (Nat.cast_nonneg k)).symm

/-- **The collision.** An integer relation `∑ a_k e^k = 0`
with `a₀ ≠ 0` is impossible: at a large prime supplied by
File 3, File 1's nonzero integer `S` satisfies
`(p-1)! · S = −∑ a_k R_k`, forcing
`(p-1)! ≤ |∑ a_k R_k| < (p-1)!`. -/
theorem hermite_core (d : ℕ) (a : ℕ → ℤ) (ha0 : a 0 ≠ 0)
    (hrel : ∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp 1) ^ k = 0) :
    False := by
  obtain ⟨p, hpM, hpprime, hsmall⟩ :=
    exists_prime_sum_remainder_small d a (max (Int.natAbs (a 0)) d + 1)
  have hpgt1 : max (Int.natAbs (a 0)) d < p :=
    lt_of_lt_of_le (Nat.lt_succ_self _) hpM
  have hpgt_a0 : Int.natAbs (a 0) < p := lt_of_le_of_lt (le_max_left _ _) hpgt1
  have hpgt_d : d < p := lt_of_le_of_lt (le_max_right _ _) hpgt1
  have ha0' : ¬ (p : ℤ) ∣ a 0 := by
    intro h
    have h2 : p ∣ Int.natAbs (a 0) := by
      have h3 := Int.natAbs_dvd_natAbs.2 h
      simpa using h3
    have h4 : p ≤ Int.natAbs (a 0) :=
      Nat.le_of_dvd (Int.natAbs_pos.2 ha0) h2
    omega
  have hd' : ¬ (p : ℤ) ∣ (Nat.factorial d : ℤ) := by
    intro h
    have h2 : p ∣ Nat.factorial d := Int.natCast_dvd_natCast.1 h
    have h3 : p ≤ d := (Nat.Prime.dvd_factorial hpprime).1 h2
    omega
  set T : ℕ → ℤ := fun k => (hermiteF d p).eval (k : ℤ)
    / (Nat.factorial (p - 1) : ℤ)
  have hT : ∀ k ∈ Finset.Icc 0 d, (hermiteF d p).eval (k : ℤ)
      = (Nat.factorial (p - 1) : ℤ) * T k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hdvd : (Nat.factorial (p - 1) : ℤ) ∣ (hermiteF d p).eval (k : ℤ) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simpa using fact_dvd_hermiteF_eval_zero d p
      · exact fact_pred_dvd_hermiteF_eval_at_mem d p (Finset.mem_Icc.2 ⟨hk0, hk.2⟩)
    exact (Int.mul_ediv_cancel' hdvd).symm
  set S₀ : ℤ := ∑ k ∈ Finset.range (d + 1), a k * T k with hS₀def
  have hS : S₀ ≠ 0 := hermiteS_ne_zero d p hpprime a T hT ha0' hd'
  have hid : ∀ k : ℕ, (a k : ℝ) * (Real.exp (k : ℝ)
        * (hermiteFReal (hermiteGReal d p)).eval 0)
      = (a k : ℝ) * ((hermiteFReal (hermiteGReal d p)).eval (k : ℝ))
        + (a k : ℝ) * hermiteRemainder d p k := by
    intro k
    have h := exp_mul_hermiteFReal_eval_zero (hermiteGReal d p)
      (k := ((k : ℕ) : ℝ)) (Nat.cast_nonneg k)
    rw [← hermiteRemainder_eq_intervalIntegral d p k] at h
    rw [h]
    ring
  have hcomb : (∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp (k : ℝ)
        * (hermiteFReal (hermiteGReal d p)).eval 0))
      = (∑ k ∈ Finset.range (d + 1),
          (a k : ℝ) * (hermiteFReal (hermiteGReal d p)).eval (k : ℝ))
        + ∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hid k
  have hexp : ∀ k : ℕ, Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    intro k
    simp
  have hLHS : (∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp (k : ℝ)
        * (hermiteFReal (hermiteGReal d p)).eval 0)) = 0 := by
    have h1 : (∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp (k : ℝ)
          * (hermiteFReal (hermiteGReal d p)).eval 0))
        = (hermiteFReal (hermiteGReal d p)).eval 0
          * ∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp 1) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hexp k]; ring
    rw [h1, hrel, mul_zero]
  have hFS : (∑ k ∈ Finset.range (d + 1),
        (a k : ℝ) * (hermiteFReal (hermiteGReal d p)).eval (k : ℝ))
      = (Nat.factorial (p - 1) : ℝ) * (S₀ : ℝ) := by
    rw [hS₀def, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_range] at hk
      have hkT := hT k (Finset.mem_Icc.2 ⟨Nat.zero_le k, by omega⟩)
      rw [hermiteFReal_eval_int, hkT]
      push_cast
      ring
  rw [hLHS, hFS] at hcomb
  have hfact_pos : (0:ℝ) < (Nat.factorial (p - 1) : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hSeq : (Nat.factorial (p - 1) : ℝ) * (S₀ : ℝ)
      = - ∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k := by
    linarith [hcomb]
  have habs : (Nat.factorial (p - 1) : ℝ) * |(S₀ : ℝ)|
      = |∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k| := by
    have h1 : |(Nat.factorial (p - 1) : ℝ) * (S₀ : ℝ)|
        = |∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k| := by
      rw [hSeq, abs_neg]
    rwa [abs_mul, abs_of_nonneg hfact_pos.le] at h1
  have hS1 : (1:ℝ) ≤ |(S₀ : ℝ)| := by
    have h := Int.one_le_abs hS
    have h2 : ((|S₀| : ℤ) : ℝ) = |(S₀ : ℝ)| := Int.cast_abs
    rw [← h2]
    exact_mod_cast h
  have hlt : |∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k|
      < (Nat.factorial (p - 1) : ℝ) := (div_lt_one hfact_pos).1 hsmall
  have hle : (Nat.factorial (p - 1) : ℝ)
      ≤ (Nat.factorial (p - 1) : ℝ) * |(S₀ : ℝ)| := by
    have h := mul_le_mul_of_nonneg_left hS1 hfact_pos.le
    rwa [mul_one] at h
  rw [habs] at hle
  exact (lt_irrefl _) (hle.trans_lt hlt)

/-- **Reduction to `a₀ ≠ 0`.** Any integer relation has a
first nonzero coefficient; factoring out `e^m` (which is
nonzero) leaves a relation whose constant coefficient is
that first nonzero coefficient. -/
theorem hermite_relation_contradiction (d : ℕ) (a : ℕ → ℤ)
    (hrel : ∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp 1) ^ k = 0)
    (hne : ∃ k ∈ Finset.range (d + 1), a k ≠ 0) : False := by
  obtain ⟨k₀, hk₀, hak₀⟩ := hne
  rw [Finset.mem_range] at hk₀
  have hex : ∃ k, a k ≠ 0 ∧ k ≤ d := ⟨k₀, hak₀, by omega⟩
  set m := Nat.find hex
  have hspec := Nat.find_spec hex
  have ham : a m ≠ 0 := hspec.1
  have hmd : m ≤ d := hspec.2
  have hmin : ∀ k < m, a k = 0 := by
    intro k hk
    by_contra h
    have hle : m ≤ k := Nat.find_min' hex ⟨h, by omega⟩
    omega
  have hsplit : (∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp 1) ^ k)
      = (Real.exp 1) ^ m
        * ∑ j ∈ Finset.range (d - m + 1), (a (m + j) : ℝ) * (Real.exp 1) ^ j := by
    have h1 : ∑ k ∈ Finset.range (d + 1), (a k : ℝ) * (Real.exp 1) ^ k
        = ∑ k ∈ Finset.range m, (a k : ℝ) * (Real.exp 1) ^ k
          + ∑ k ∈ Finset.Ico m (d + 1), (a k : ℝ) * (Real.exp 1) ^ k :=
      (Finset.sum_range_add_sum_Ico _ (hmd.trans (Nat.le_succ d))).symm
    have h2 : ∑ k ∈ Finset.range m, (a k : ℝ) * (Real.exp 1) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_range] at hk
        rw [hmin k hk]
        simp
    have h3 : ∑ k ∈ Finset.Ico m (d + 1), (a k : ℝ) * (Real.exp 1) ^ k
        = ∑ j ∈ Finset.range (d + 1 - m), (a (m + j) : ℝ) * (Real.exp 1) ^ (m + j) :=
      Finset.sum_Ico_eq_sum_range _ _ _
    have h4 : d + 1 - m = d - m + 1 := by omega
    rw [h1, h2, h3, zero_add, h4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [hrel] at hsplit
  have hsum0 : ∑ j ∈ Finset.range (d - m + 1), (a (m + j) : ℝ) * (Real.exp 1) ^ j
      = 0 := by
    have hne0 : (Real.exp 1) ^ m ≠ 0 := pow_ne_zero m (Real.exp_ne_zero 1)
    exact (mul_eq_zero.1 hsplit.symm).resolve_left hne0
  exact hermite_core (d - m) (fun j => a (m + j)) (by simpa using ham) hsum0

/-- **Capstone: `e` is transcendental over `ℚ`** (Hermite
1873, rebuilt at the v4.12.0 pin from Files 1–3). A nonzero
rational polynomial vanishing at `e`, cleared of denominators
by the product of its coefficients' denominators, would be
an integer relation of the kind `hermite_core` forbids. -/
theorem transcendental_e_v4120 : Transcendental ℚ (Real.exp 1) := by
  rintro ⟨q, hq0, hroot⟩
  have hsum0 : ∑ k ∈ Finset.range (q.natDegree + 1),
      ((q.coeff k : ℚ) : ℝ) * (Real.exp 1) ^ k = 0 := by
    have h := hroot
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa using h
  set N : ℕ := ∏ k ∈ Finset.range (q.natDegree + 1), (q.coeff k).den
  have hNpos : 0 < N :=
    Finset.prod_pos fun k _ => Nat.pos_of_ne_zero (Rat.den_nz _)
  set a : ℕ → ℤ := fun k => (q.coeff k).num
    * (((N / (q.coeff k).den : ℕ)) : ℤ) with hadef
  have haeq : ∀ k ∈ Finset.range (q.natDegree + 1),
      ((a k : ℤ) : ℚ) = (N : ℚ) * q.coeff k := by
    intro k hk
    have hdvd : (q.coeff k).den ∣ N := Finset.dvd_prod_of_mem _ hk
    have hden0 : ((q.coeff k).den : ℚ) ≠ 0 := by
      exact_mod_cast (Rat.den_nz (q.coeff k))
    have hcast : ((a k : ℤ) : ℚ)
        = ((q.coeff k).num : ℚ) * ((N / (q.coeff k).den : ℕ) : ℚ) := by
      simp only [hadef, Int.cast_mul, Int.cast_natCast]
    have hnd : ((q.coeff k).num : ℚ) / ((q.coeff k).den : ℚ) = q.coeff k :=
      Rat.num_div_den _
    have key : (N : ℚ) * q.coeff k
        = ((q.coeff k).num : ℚ) * ((N : ℚ) / (q.coeff k).den) := by
      conv_lhs => rw [← hnd]
      rw [← mul_div_assoc, ← mul_div_assoc,
        mul_comm ((q.coeff k).num : ℚ) (N : ℚ)]
    rw [hcast, Nat.cast_div hdvd hden0]
    exact key.symm
  have haeqR : ∀ k ∈ Finset.range (q.natDegree + 1),
      (a k : ℝ) = (N : ℝ) * ((q.coeff k : ℚ) : ℝ) := by
    intro k hk
    have h := haeq k hk
    have h2 : (((a k : ℤ) : ℚ) : ℝ) = (((N : ℚ) * q.coeff k : ℚ) : ℝ) :=
      congrArg (fun r : ℚ => (r : ℝ)) h
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using h2
  have hrel : ∑ k ∈ Finset.range (q.natDegree + 1),
      (a k : ℝ) * (Real.exp 1) ^ k = 0 := by
    have h1 : (∑ k ∈ Finset.range (q.natDegree + 1), (a k : ℝ) * (Real.exp 1) ^ k)
        = (N : ℝ) * ∑ k ∈ Finset.range (q.natDegree + 1),
            ((q.coeff k : ℚ) : ℝ) * (Real.exp 1) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [haeqR k hk]; ring
    rw [h1, hsum0, mul_zero]
  have hne : ∃ k ∈ Finset.range (q.natDegree + 1), a k ≠ 0 := by
    refine ⟨q.natDegree, Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    have hc0 : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
    have hnum : (q.coeff q.natDegree).num ≠ 0 := by
      intro h
      apply hc0
      have hnd := Rat.num_div_den (q.coeff q.natDegree)
      rw [h, Int.cast_zero, zero_div] at hnd
      exact hnd.symm
    have hdvd : (q.coeff q.natDegree).den ∣ N :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self _))
    have hdiv : (N / (q.coeff q.natDegree).den : ℕ) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hNpos hdvd)
        (Nat.pos_of_ne_zero (Rat.den_nz _))).ne'
    have ha_d : a q.natDegree = (q.coeff q.natDegree).num
        * (((N / (q.coeff q.natDegree).den : ℕ)) : ℤ) := by
      simp only [hadef]
    rw [ha_d]
    exact mul_ne_zero hnum (by exact_mod_cast hdiv)
  exact hermite_relation_contradiction q.natDegree a hrel hne
