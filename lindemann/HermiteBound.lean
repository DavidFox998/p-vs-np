/-
HermiteBound.lean — Lindemann lane, Stage 1 (HERMITE), file 3.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
The analytic bounds: sup bounds on `[0, d]` for Hermite's
polynomial and its derivatives, the coefficient bound, and the
remainder estimate whose normalized form `C^p / (p-1)!` tends
to `0` through primes — the collision HermiteE assembles
against File 1's nonzero integer `S`. Working tree only; no
commit/push until all three stages bank.
-/
import Mathlib
import HermitePoly
import HermiteIntegral

open Polynomial Finset Filter Topology MeasureTheory

/-- The coefficient bound of a real polynomial: the `ℓ¹` norm
of its coefficient list. All bounds in this file are explicit
in terms of this quantity — no hidden `O`-notation. -/
noncomputable def coeffBound (q : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|

theorem coeffBound_nonneg (q : ℝ[X]) : 0 ≤ coeffBound q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Sum of `|coeff|` over any initial range is at most the
coefficient bound (terms past the degree vanish). -/
theorem sum_abs_coeff_le_coeffBound (q : ℝ[X]) (M : ℕ) :
    ∑ j ∈ Finset.range M, |q.coeff j| ≤ coeffBound q := by
  rcases le_total M (q.natDegree + 1) with hM | hM
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.2 hM)
      fun i _ _ => abs_nonneg _
  · have h : ∑ j ∈ Finset.range (q.natDegree + 1), |q.coeff j|
        = ∑ j ∈ Finset.range M, |q.coeff j| :=
      Finset.sum_subset (Finset.range_subset.2 hM) fun j _ hjM => by
        rw [Finset.mem_range] at hjM
        push_neg at hjM
        rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j), abs_zero]
    rw [coeffBound, h]

/-- The shifted coefficient sum is also at most the bound. -/
theorem sum_abs_coeff_succ_le_coeffBound (q : ℝ[X]) (M : ℕ) :
    ∑ i ∈ Finset.range M, |q.coeff (i + 1)| ≤ coeffBound q := by
  have h := sum_abs_coeff_le_coeffBound q (M + 1)
  rw [Finset.sum_range_succ'] at h
  have h0 : (0:ℝ) ≤ |q.coeff 0| := abs_nonneg _
  linarith

/-- Evaluation bound: on `|t| ≤ m` (with `1 ≤ m`), a polynomial
is bounded by its coefficient bound times `m ^ natDegree`. -/
theorem abs_eval_le_coeffBound (q : ℝ[X]) {t m : ℝ} (hm : 1 ≤ m) (ht : |t| ≤ m) :
    |q.eval t| ≤ coeffBound q * m ^ q.natDegree := by
  rw [eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * t ^ i|
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * m ^ q.natDegree := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (pow_le_pow_left (abs_nonneg t) ht i).trans ?_
        exact pow_le_pow_right hm (by omega : i ≤ q.natDegree)
    _ = coeffBound q * m ^ q.natDegree := by
        rw [coeffBound, Finset.sum_mul]

/-- One derivative costs at most a factor of the degree in the
coefficient bound. -/
theorem coeffBound_derivative_le (q : ℝ[X]) :
    coeffBound (derivative q) ≤ (q.natDegree : ℝ) * coeffBound q := by
  have hterm : ∀ i : ℕ, |(derivative q).coeff i|
      ≤ (q.natDegree : ℝ) * |q.coeff (i + 1)| := by
    intro i
    by_cases h : q.coeff (i + 1) = 0
    · have hz : (derivative q).coeff i = 0 := by rw [coeff_derivative, h]; simp
      rw [hz, abs_zero, h, abs_zero, mul_zero]
    · have hi : i + 1 ≤ q.natDegree := le_natDegree_of_ne_zero h
      rw [coeff_derivative, abs_mul,
        abs_of_nonneg (show (0:ℝ) ≤ (i : ℝ) + 1 by positivity)]
      calc |q.coeff (i + 1)| * ((i : ℝ) + 1)
          ≤ |q.coeff (i + 1)| * (q.natDegree : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (abs_nonneg _)
        _ = (q.natDegree : ℝ) * |q.coeff (i + 1)| := mul_comm _ _
  calc coeffBound (derivative q)
      ≤ ∑ i ∈ Finset.range ((derivative q).natDegree + 1),
          (q.natDegree : ℝ) * |q.coeff (i + 1)| :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (q.natDegree : ℝ) * ∑ i ∈ Finset.range ((derivative q).natDegree + 1),
          |q.coeff (i + 1)| := by
        rw [Finset.mul_sum]
    _ ≤ (q.natDegree : ℝ) * coeffBound q :=
        mul_le_mul_of_nonneg_left (sum_abs_coeff_succ_le_coeffBound q _)
          (Nat.cast_nonneg _)

theorem natDegree_iterate_derivative_le (q : ℝ[X]) (j : ℕ) :
    (derivative^[j] q).natDegree ≤ q.natDegree := by
  induction j generalizing q with
  | zero => exact le_refl _
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (ih q)

/-- Iterating: the `j`-th derivative costs at most `natDegree ^ j`
in the coefficient bound. -/
theorem coeffBound_iterate_derivative_le (q : ℝ[X]) (j : ℕ) :
    coeffBound (derivative^[j] q) ≤ (q.natDegree : ℝ) ^ j * coeffBound q := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      calc coeffBound (derivative (derivative^[j] q))
          ≤ ((derivative^[j] q).natDegree : ℝ) * coeffBound (derivative^[j] q) :=
            coeffBound_derivative_le _
        _ ≤ (q.natDegree : ℝ) * ((q.natDegree : ℝ) ^ j * coeffBound q) := by
            refine mul_le_mul (by exact_mod_cast natDegree_iterate_derivative_le q j)
              (ih q) (coeffBound_nonneg _) (Nat.cast_nonneg _)
        _ = (q.natDegree : ℝ) ^ (j + 1) * coeffBound q := by
            rw [pow_succ]; ring

/-- A single coefficient of a product is bounded by the product
of the coefficient bounds. -/
theorem abs_coeff_mul_le (q r : ℝ[X]) (n : ℕ) :
    |(q * r).coeff n| ≤ coeffBound q * coeffBound r := by
  rw [coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ x ∈ Finset.antidiagonal n, |q.coeff x.1 * r.coeff x.2|
      ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        |q.coeff i| * |r.coeff j| := by
    have hsub : Finset.antidiagonal n
        ⊆ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    have h2 : ∑ x ∈ Finset.antidiagonal n, |q.coeff x.1 * r.coeff x.2|
        ≤ ∑ x ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
          |q.coeff x.1 * r.coeff x.2| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => abs_nonneg _
    refine h2.trans ?_
    rw [Finset.sum_product]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      le_of_eq (abs_mul _ _)
  refine h1.trans ?_
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul (sum_abs_coeff_le_coeffBound q (n + 1))
    (sum_abs_coeff_le_coeffBound r (n + 1))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (coeffBound_nonneg q)

/-- The coefficient bound of a product, with the (absorbed)
degree factor made explicit. -/
theorem coeffBound_mul_le (q r : ℝ[X]) :
    coeffBound (q * r) ≤ ((q.natDegree : ℝ) + r.natDegree + 1)
      * (coeffBound q * coeffBound r) := by
  have hnd : (q * r).natDegree + 1 ≤ q.natDegree + r.natDegree + 1 := by
    have h := natDegree_mul_le (p := q) (q := r)
    omega
  calc coeffBound (q * r)
      ≤ ∑ n ∈ Finset.range (q.natDegree + r.natDegree + 1), |(q * r).coeff n| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.2 hnd)
          fun i _ _ => abs_nonneg _
    _ ≤ ∑ _n ∈ Finset.range (q.natDegree + r.natDegree + 1),
          (coeffBound q * coeffBound r) :=
        Finset.sum_le_sum fun n _ => abs_coeff_mul_le q r n
    _ = ((q.natDegree : ℝ) + r.natDegree + 1) * (coeffBound q * coeffBound r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- Multiplying by `X - C a` costs at most a factor `1 + |a|`
in the coefficient bound. -/
theorem coeffBound_mul_X_sub_C_le (a : ℝ) (q : ℝ[X]) :
    coeffBound ((X - C a) * q) ≤ (1 + |a|) * coeffBound q := by
  have hcoeff : ∀ n : ℕ, ((X - C a) * q).coeff n
      = (X * q).coeff n - a * q.coeff n := by
    intro n
    rw [sub_mul, coeff_sub, coeff_C_mul]
  have hXsum : ∀ M : ℕ, ∑ n ∈ Finset.range M, |(X * q).coeff n| ≤ coeffBound q := by
    intro M
    rcases Nat.eq_zero_or_pos M with hM | hM
    · rw [hM, Finset.range_zero, Finset.sum_empty]
      exact coeffBound_nonneg q
    · have hsplit : ∑ n ∈ Finset.range M, |(X * q).coeff n|
          = ∑ n ∈ Finset.range (M - 1), |(X * q).coeff (n + 1)| := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
        have h0 : (X * q).coeff 0 = 0 := by
          rw [coeff_zero_eq_eval_zero]; simp
        rw [h0, abs_zero, add_zero]
      rw [hsplit]
      refine (Finset.sum_le_sum fun n _ => ?_).trans
        (sum_abs_coeff_le_coeffBound q (M - 1))
      rw [coeff_X_mul]
  calc coeffBound ((X - C a) * q)
      ≤ ∑ n ∈ Finset.range (((X - C a) * q).natDegree + 1),
          (|(X * q).coeff n| + |a| * |q.coeff n|) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [hcoeff n]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
    _ = ∑ n ∈ Finset.range (((X - C a) * q).natDegree + 1), |(X * q).coeff n|
          + |a| * ∑ n ∈ Finset.range (((X - C a) * q).natDegree + 1), |q.coeff n| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ coeffBound q + |a| * coeffBound q :=
        add_le_add (hXsum _) (mul_le_mul_of_nonneg_left
          (sum_abs_coeff_le_coeffBound q _) (abs_nonneg _))
    _ = (1 + |a|) * coeffBound q := by ring

/-- Hence the sharp bound for a power of `X - C a`. -/
theorem coeffBound_X_sub_C_pow_le (a : ℝ) (p : ℕ) :
    coeffBound ((X - C a) ^ p) ≤ (1 + |a|) ^ p := by
  induction p with
  | zero =>
      simp [coeffBound]
  | succ p ih =>
      rw [pow_succ, mul_comm ((X - C a) ^ p) (X - C a)]
      refine ((coeffBound_mul_X_sub_C_le a _).trans ?_)
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih (by have h := abs_nonneg a; linarith)

/-- The coefficient bound of `X ^ m` is `1`. -/
theorem coeffBound_X_pow (m : ℕ) : coeffBound (X ^ m : ℝ[X]) = 1 := by
  rw [coeffBound, natDegree_X_pow]
  rw [Finset.sum_eq_single m]
  · rw [coeff_X_pow_self, abs_one]
  · intro i _ hi
    rw [coeff_X_pow, if_neg hi, abs_zero]
  · intro h
    rw [Finset.mem_range] at h
    omega

/-! ## Hermite's polynomial over ℝ -/

/-- Hermite's polynomial over ℝ: the real image of File 1's
integer polynomial `hermiteG d p`. -/
noncomputable def hermiteGReal (d p : ℕ) : ℝ[X] :=
  (hermiteG d p).map (Int.castRingHom ℝ)

theorem hermiteGReal_eq (d p : ℕ) : hermiteGReal d p
    = X ^ (p - 1) * ∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p := by
  have hfac : ∀ k : ℕ, ((X - C (k : ℤ)) ^ p).map (Int.castRingHom ℝ)
      = (X - C (k : ℝ)) ^ p := by
    intro k
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
  unfold hermiteGReal hermiteG
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun k _ => hfac k)

theorem natDegree_prod_factors_le (d p : ℕ) :
    (∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p).natDegree ≤ d * p := by
  refine le_trans (natDegree_prod_le (s := Finset.Icc 1 d)
    (f := fun k => (X - C (k : ℝ)) ^ p)) ?_
  show ∑ k ∈ Finset.Icc 1 d, ((X - C (k : ℝ)) ^ p).natDegree ≤ d * p
  have hstep : ∑ k ∈ Finset.Icc 1 d, ((X - C (k : ℝ)) ^ p).natDegree
      ≤ ∑ _k ∈ Finset.Icc 1 d, p := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact le_trans natDegree_pow_le (by rw [natDegree_X_sub_C]; exact (mul_one p).le)
  refine hstep.trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc]
  simp [smul_eq_mul]

theorem natDegree_hermiteGReal_le (d p : ℕ) :
    (hermiteGReal d p).natDegree ≤ (d + 1) * p := by
  rw [hermiteGReal_eq]
  have h1 : (X ^ (p - 1) : ℝ[X]).natDegree ≤ p - 1 := by
    refine natDegree_pow_le.trans ?_
    rw [natDegree_X, mul_one]
  have h3 : (d + 1) * p = d * p + p := by ring
  refine (natDegree_mul_le.trans
    (add_le_add h1 (natDegree_prod_factors_le d p))).trans ?_
  omega

/-- The coefficient bound of the product of Hermite factors,
by induction on `d`: each factor contributes its sharp
`(1 + k) ^ p ≤ (d + 2) ^ p`, and each multiplication
contributes one absorbed degree factor. -/
theorem coeffBound_prod_factors_le (d p : ℕ) :
    coeffBound (∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p)
      ≤ ((d : ℝ) * p + 1) ^ d * ((d + 2 : ℝ)) ^ (d * p) := by
  induction d with
  | zero => simp [coeffBound]
  | succ d ih =>
      have hfac_nd : ((X - C ((d + 1 : ℕ) : ℝ)) ^ p).natDegree ≤ p := by
        refine le_trans natDegree_pow_le ?_
        rw [natDegree_X_sub_C]
        exact (mul_one p).le
      have hfac_cb : coeffBound ((X - C ((d + 1 : ℕ) : ℝ)) ^ p)
          ≤ ((d : ℝ) + 2) ^ p := by
        have h := coeffBound_X_sub_C_pow_le ((d + 1 : ℕ) : ℝ) p
        have hcast : (1 : ℝ) + |((d + 1 : ℕ) : ℝ)| = (d : ℝ) + 2 := by
          rw [abs_of_nonneg (by positivity)]
          push_cast
          ring
        rwa [hcast] at h
      have hQ_nd : ((∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p).natDegree : ℝ)
          ≤ (d : ℝ) * p := by
        exact_mod_cast natDegree_prod_factors_le d p
      have hfac_nd' : (((X - C ((d + 1 : ℕ) : ℝ)) ^ p).natDegree : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast hfac_nd
      rw [Finset.prod_Icc_succ_top (show 1 ≤ d + 1 by omega)]
      calc coeffBound ((∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p)
              * (X - C ((d + 1 : ℕ) : ℝ)) ^ p)
          ≤ ((d : ℝ) * p + p + 1)
              * (coeffBound (∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p)
                * coeffBound ((X - C ((d + 1 : ℕ) : ℝ)) ^ p)) := by
            refine (coeffBound_mul_le _ _).trans ?_
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (coeffBound_nonneg _) (coeffBound_nonneg _))
            exact add_le_add (add_le_add hQ_nd hfac_nd') (le_refl 1)
        _ ≤ ((d : ℝ) * p + p + 1)
              * ((((d : ℝ) * p + 1) ^ d * ((d + 2 : ℝ)) ^ (d * p))
                * ((d : ℝ) + 2) ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul ih hfac_cb (coeffBound_nonneg _)
              (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _))
        _ = ((d : ℝ) * p + p + 1)
              * (((d : ℝ) * p + 1) ^ d
                * (((d + 2 : ℝ)) ^ (d * p) * ((d : ℝ) + 2) ^ p)) := by ring
        _ ≤ (((d : ℝ) + 1) * p + 1) ^ (d + 1) * ((d + 2 : ℝ)) ^ ((d + 1) * p) := by
            have g1 : ((d : ℝ) * p + 1) ^ d ≤ (((d : ℝ) + 1) * p + 1) ^ d := by
              refine pow_le_pow_left (by positivity) ?_ d
              linarith
            have g2 : ((d + 2 : ℝ)) ^ (d * p) * ((d + 2 : ℝ)) ^ p
                = ((d + 2 : ℝ)) ^ ((d + 1) * p) := by
              rw [← pow_add]
              congr 1
              ring
            have g0 : (d : ℝ) * p + p + 1 = ((d : ℝ) + 1) * p + 1 := by ring
            rw [g0]
            refine (mul_le_mul (le_refl _)
              (mul_le_mul g1 (le_of_eq g2)
                (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _))
                (pow_nonneg (by positivity) _))
              (mul_nonneg (pow_nonneg (by positivity) _)
                (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _)))
              (by positivity)).trans_eq ?_
            rw [pow_succ']
            ring
        _ ≤ (↑(d + 1) * (p : ℝ) + 1) ^ (d + 1) * (↑(d + 1) + 2) ^ ((d + 1) * p) := by
            have e1 : ((d : ℝ) + 1) = ↑(d + 1) := by rw [Nat.cast_add, Nat.cast_one]
            rw [← e1]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left (by positivity) (by linarith) _

/-- The coefficient bound of Hermite's polynomial, explicitly
in terms of `d` and `p`. -/
theorem coeffBound_hermiteGReal_le (d p : ℕ) :
    coeffBound (hermiteGReal d p)
      ≤ ((d + 1 : ℝ) * p + 1)
        * (((d : ℝ) * p + 1) ^ d * ((d + 2 : ℝ)) ^ (d * p)) := by
  rw [hermiteGReal_eq]
  have h1 : ((X ^ (p - 1) : ℝ[X]).natDegree : ℝ) ≤ (p : ℝ) := by
    rw [natDegree_X_pow]
    exact_mod_cast Nat.sub_le p 1
  have h2 : ((∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p).natDegree : ℝ)
      ≤ (d : ℝ) * p := by
    exact_mod_cast natDegree_prod_factors_le d p
  calc coeffBound (X ^ (p - 1) * ∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p)
      ≤ ((p : ℝ) + (d : ℝ) * p + 1)
          * (coeffBound (X ^ (p - 1) : ℝ[X])
            * coeffBound (∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p)) := by
        refine (coeffBound_mul_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (coeffBound_nonneg _) (coeffBound_nonneg _))
        linarith [h1, h2]
    _ = ((d + 1 : ℝ) * p + 1)
          * (1 * coeffBound (∏ k ∈ Finset.Icc 1 d, (X - C (k : ℝ)) ^ p)) := by
        rw [coeffBound_X_pow]
        congr 1
        ring
    _ ≤ ((d + 1 : ℝ) * p + 1)
          * (((d : ℝ) * p + 1) ^ d * ((d + 2 : ℝ)) ^ (d * p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [one_mul]
        exact coeffBound_prod_factors_le d p

/-! ## Sup bounds on `[0, d]` -/

/-- Sup bound for `g` itself on `[0, d]`, from the factor form:
every factor is at most `d + 1` in absolute value there. -/
theorem abs_eval_hermiteGReal_le (d p : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ (d : ℝ)) :
    |(hermiteGReal d p).eval t| ≤ ((d + 1 : ℝ)) ^ ((d + 1) * p) := by
  have hfac : ∀ k ∈ Finset.Icc 1 d, |t - (k : ℝ)| ≤ (d : ℝ) + 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk.2
    rw [abs_le]
    constructor <;> linarith
  have ht' : |t| ≤ (d : ℝ) + 1 := by
    rw [abs_of_nonneg ht0]; linarith
  rw [hermiteGReal_eq, eval_mul, eval_pow, eval_X, eval_prod]
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  rw [abs_mul, abs_pow, Finset.abs_prod]
  simp only [abs_pow]
  calc |t| ^ (p - 1) * ∏ k ∈ Finset.Icc 1 d, |t - (k : ℝ)| ^ p
      ≤ ((d + 1 : ℝ)) ^ (p - 1) * ∏ _k ∈ Finset.Icc 1 d, ((d + 1 : ℝ)) ^ p := by
        refine mul_le_mul (pow_le_pow_left (abs_nonneg t) ht' _) ?_
          (Finset.prod_nonneg fun k _ => pow_nonneg (abs_nonneg _) _)
          (pow_nonneg (by positivity) _)
        exact Finset.prod_le_prod (fun k _ => pow_nonneg (abs_nonneg _) _)
          fun k hk => pow_le_pow_left (abs_nonneg _) (hfac k hk) _
    _ = ((d + 1 : ℝ)) ^ ((p - 1) + p * d) := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul,
          ← pow_add]
    _ ≤ ((d + 1 : ℝ)) ^ ((d + 1) * p) := by
        refine pow_le_pow_right
          (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ (d : ℝ) + 1) ?_
        have hrw : (d + 1) * p = p * d + p := by ring
        omega

/-- Sup bound for every derivative of `g` on `[0, d]`, in terms
of the coefficient bound of `g`. -/
theorem abs_eval_iterate_derivative_hermiteGReal_le (d p j : ℕ)
    {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ (d : ℝ)) :
    |(derivative^[j] (hermiteGReal d p)).eval t|
      ≤ (((d + 1 : ℝ) * p) ^ j * coeffBound (hermiteGReal d p))
        * ((d + 1 : ℝ)) ^ ((d + 1) * p) := by
  have ht' : |t| ≤ (d : ℝ) + 1 := by
    rw [abs_of_nonneg ht0]; linarith
  have hnd : (derivative^[j] (hermiteGReal d p)).natDegree ≤ (d + 1) * p :=
    (natDegree_iterate_derivative_le _ _).trans (natDegree_hermiteGReal_le d p)
  calc |(derivative^[j] (hermiteGReal d p)).eval t|
      ≤ coeffBound (derivative^[j] (hermiteGReal d p))
          * ((d + 1 : ℝ)) ^ (derivative^[j] (hermiteGReal d p)).natDegree :=
        abs_eval_le_coeffBound _
          (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ (d : ℝ) + 1) ht'
    _ ≤ (((d + 1 : ℝ) * p) ^ j * coeffBound (hermiteGReal d p))
          * ((d + 1 : ℝ)) ^ ((d + 1) * p) := by
        refine mul_le_mul ?_ ?_ (pow_nonneg (by positivity) _)
          (mul_nonneg (pow_nonneg (by positivity) _) (coeffBound_nonneg _))
        · refine (coeffBound_iterate_derivative_le _ _).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (coeffBound_nonneg _)
          have hndg : ((hermiteGReal d p).natDegree : ℝ) ≤ (d + 1 : ℝ) * p := by
            exact_mod_cast natDegree_hermiteGReal_le d p
          exact pow_le_pow_left (Nat.cast_nonneg _) hndg j
        · exact pow_le_pow_right
            (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ (d : ℝ) + 1) hnd

/-- The bound on `F(t)` for `t ∈ [0, d]`, `F` the sum of all
derivatives of `g` (File 2's `hermiteFReal`), in terms of the
coefficient bound of `g`. -/
theorem abs_eval_hermiteFReal_le (d p : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ (d : ℝ)) :
    |(hermiteFReal (hermiteGReal d p)).eval t|
      ≤ ((d + 1 : ℝ) * p + 1)
        * ((((d + 1 : ℝ) * p + 1) ^ ((d + 1) * p) * coeffBound (hermiteGReal d p))
          * ((d + 1 : ℝ)) ^ ((d + 1) * p)) := by
  have hterm : ∀ j ∈ Finset.range ((hermiteGReal d p).natDegree + 1),
      |(derivative^[j] (hermiteGReal d p)).eval t|
        ≤ (((d + 1 : ℝ) * p + 1) ^ ((d + 1) * p) * coeffBound (hermiteGReal d p))
          * ((d + 1 : ℝ)) ^ ((d + 1) * p) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hd1 : (1:ℝ) ≤ (d + 1 : ℝ) * p + 1 := by
      have h0 : (0:ℝ) ≤ ((d : ℝ) + 1) * (p : ℝ) :=
        mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
          (Nat.cast_nonneg (α := ℝ) p)
      linarith
    refine (abs_eval_iterate_derivative_hermiteGReal_le d p j ht0 htd).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (by positivity) ((d + 1) * p))
    refine mul_le_mul_of_nonneg_right ?_ (coeffBound_nonneg _)
    refine (pow_le_pow_left (by positivity)
      (show ((d + 1 : ℝ) * p) ≤ (d + 1 : ℝ) * p + 1 by linarith) j).trans ?_
    refine pow_le_pow_right hd1 ?_
    exact (by omega : j ≤ (hermiteGReal d p).natDegree).trans
      (natDegree_hermiteGReal_le d p)
  have hndg : ((hermiteGReal d p).natDegree : ℝ) ≤ (d + 1 : ℝ) * p := by
    exact_mod_cast natDegree_hermiteGReal_le d p
  unfold hermiteFReal
  rw [eval_finset_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => hterm j hj).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (coeffBound_nonneg _))
      (pow_nonneg (by positivity) _))
  push_cast
  linarith

/-- The bound at a natural point `k ≤ d` — the form the
assembly consumes for `|F(k)|`. -/
theorem abs_eval_hermiteFReal_at_nat_le (d p k : ℕ) (hk : k ≤ d) :
    |(hermiteFReal (hermiteGReal d p)).eval (k : ℝ)|
      ≤ ((d + 1 : ℝ) * p + 1)
        * ((((d + 1 : ℝ) * p + 1) ^ ((d + 1) * p) * coeffBound (hermiteGReal d p))
          * ((d + 1 : ℝ)) ^ ((d + 1) * p)) :=
  abs_eval_hermiteFReal_le d p (by positivity) (by exact_mod_cast hk)

/-! ## The remainder -/

/-- The remainder in File 2's combination identity at a natural
point `k`: `e^k F(0) = F(k) + R`, with `q = g` over ℝ. -/
noncomputable def hermiteRemainder (d p k : ℕ) : ℝ :=
  ∫ t in Set.Ioc 0 (k : ℝ), Real.exp ((k : ℝ) - t) * (hermiteGReal d p).eval t

/-- The remainder bound: `|R_k| ≤ e^k · k · (d+1)^{(d+1)p}`. -/
theorem abs_hermiteRemainder_le (d p k : ℕ) (hk : k ≤ d) :
    |hermiteRemainder d p k|
      ≤ Real.exp (k : ℝ) * (k : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p) := by
  have hbound : ∀ t ∈ Set.Ioc 0 (k : ℝ),
      ‖Real.exp ((k : ℝ) - t) * (hermiteGReal d p).eval t‖
        ≤ Real.exp (k : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p) := by
    intro t ht
    rw [Set.mem_Ioc] at ht
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith : (k : ℝ) - t ≤ (k : ℝ)))
      (abs_eval_hermiteGReal_le d p ht.1.le
        (ht.2.trans (by exact_mod_cast hk))) (abs_nonneg _)
      (Real.exp_pos _).le
  have hμ : volume (Set.Ioc 0 (k : ℝ)) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae'' hμ
    measurableSet_Ioc (C := Real.exp (k : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p))
    (Filter.Eventually.of_forall fun t ht => hbound t ht)
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by rw [sub_zero]; exact Nat.cast_nonneg _)]
    at h
  simp only [sub_zero] at h
  have h2 : |hermiteRemainder d p k|
      ≤ Real.exp (k : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p) * (k : ℝ) := by
    rwa [Real.norm_eq_abs] at h
  refine h2.trans_eq ?_
  ring

/-- The assembled remainder sum against an integer coefficient
family `a`, in the shape of David's estimate:
`|Σ a_k R_k| ≤ (Σ |a_k| e^k) · d · (d+1)^{(d+1)p}`. -/
theorem abs_sum_hermiteRemainder_le (d p : ℕ) (a : ℕ → ℤ) :
    |∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k|
      ≤ (∑ k ∈ Finset.range (d + 1), |(a k : ℝ)| * Real.exp (k : ℝ))
        * ((d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)) := by
  have hsum : ∑ k ∈ Finset.range (d + 1), |(a k : ℝ) * hermiteRemainder d p k|
      ≤ ∑ k ∈ Finset.range (d + 1),
          (|(a k : ℝ)| * Real.exp (k : ℝ))
            * ((d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk' : k ≤ d := by omega
    calc |(a k : ℝ) * hermiteRemainder d p k|
        = |(a k : ℝ)| * |hermiteRemainder d p k| := abs_mul _ _
      _ ≤ |(a k : ℝ)| * (Real.exp (k : ℝ) * (k : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)) :=
          mul_le_mul_of_nonneg_left (abs_hermiteRemainder_le d p k hk') (abs_nonneg _)
      _ ≤ |(a k : ℝ)| * (Real.exp (k : ℝ) * ((d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk'
          have hSG : (0:ℝ) ≤ ((d + 1 : ℝ)) ^ ((d + 1) * p) := pow_nonneg (by positivity) _
          calc Real.exp (k : ℝ) * (k : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)
              ≤ Real.exp (k : ℝ) * (d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hkd (Real.exp_pos _).le) hSG
            _ = Real.exp (k : ℝ) * ((d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)) := by ring
      _ = (|(a k : ℝ)| * Real.exp (k : ℝ))
            * ((d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)) := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans_eq ?_)
  rw [Finset.sum_mul]

/-- The normalized bound tends to `0`: the `1 / (p-1)!` factor
drives it, against the fixed exponential `(d+1)^{(d+1)p}`. -/
theorem tendsto_remainder_ratio (d : ℕ) :
    Tendsto (fun p : ℕ => (d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)
      / (Nat.factorial (p - 1) : ℝ)) atTop (𝓝 0) := by
  set C : ℝ := ((d + 1 : ℝ)) ^ (d + 1) with hC
  have hC0 : (0:ℝ) ≤ C := pow_nonneg (by positivity) _
  have hfun : (fun p : ℕ => (d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)
        / (Nat.factorial (p - 1) : ℝ))
      = (fun p : ℕ => (d : ℝ) * C ^ p / (Nat.factorial (p - 1) : ℝ)) := by
    funext p
    rw [hC, ← pow_mul]
  rw [hfun]
  have hg : Tendsto (fun p : ℕ => (d : ℝ) * ((2 * C) ^ p / (Nat.factorial p : ℝ)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_div_factorial_atTop (2 * C)).const_mul (d : ℝ)
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun p => ?_)
    (eventually_atTop.2 ⟨1, fun p hp => ?_⟩) hg
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC0 _))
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
    have hAp : C ^ p * (p : ℝ) ≤ (2 : ℝ) ^ p * C ^ p := by
      rw [mul_comm ((2 : ℝ) ^ p) (C ^ p)]
      exact mul_le_mul_of_nonneg_left h2p (pow_nonneg hC0 _)
    rw [← mul_div_assoc,
      div_le_div_iff (Nat.cast_pos.2 (Nat.factorial_pos _))
      (Nat.cast_pos.2 (Nat.factorial_pos _))]
    rw [hfact, mul_pow]
    have e1 : (d : ℝ) * C ^ p * ((p : ℝ) * (Nat.factorial (p - 1) : ℝ))
        = ((d : ℝ) * (Nat.factorial (p - 1) : ℝ)) * (C ^ p * (p : ℝ)) := by ring
    have e2 : (d : ℝ) * ((2 : ℝ) ^ p * C ^ p) * (Nat.factorial (p - 1) : ℝ)
        = ((d : ℝ) * (Nat.factorial (p - 1) : ℝ)) * ((2 : ℝ) ^ p * C ^ p) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hAp
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Through primes: arbitrarily large primes make the
normalized bound smaller than any prescribed `ε`. -/
theorem exists_prime_remainder_small (d : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ p ≥ M, p.Prime ∧ (d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)
      / (Nat.factorial (p - 1) : ℝ) < ε := by
  have hev : ∀ᶠ p in atTop, (d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)
      / (Nat.factorial (p - 1) : ℝ) < ε :=
    (tendsto_remainder_ratio d).eventually (Iio_mem_nhds hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  obtain ⟨p, hpM, hpprime⟩ := Nat.exists_infinite_primes (max N₀ M)
  exact ⟨p, (le_max_right N₀ M).trans hpM,
    hpprime, hN₀ p ((le_max_left N₀ M).trans hpM)⟩

/-- The assembly corollary: for any integer coefficient family
`a` there are arbitrarily large primes at which the normalized
assembled remainder is `< 1` in absolute value — against
File 1's `S`, a nonzero integer, whose absolute value is
`≥ 1`. That collision is HermiteE's to assemble. -/
theorem exists_prime_sum_remainder_small (d : ℕ) (a : ℕ → ℤ) (M : ℕ) :
    ∃ p ≥ M, p.Prime
      ∧ |∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k|
        / (Nat.factorial (p - 1) : ℝ) < 1 := by
  set S₁ : ℝ := ∑ k ∈ Finset.range (d + 1), |(a k : ℝ)| * Real.exp (k : ℝ)
  have hS₁0 : 0 ≤ S₁ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨p, hpM, hpprime, hsmall⟩ :=
    exists_prime_remainder_small d (show (0:ℝ) < 1 / (S₁ + 1) from
      div_pos zero_lt_one (by linarith)) M
  refine ⟨p, hpM, hpprime, ?_⟩
  have hF : (0:ℝ) < (Nat.factorial (p - 1) : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hstep : |∑ k ∈ Finset.range (d + 1), (a k : ℝ) * hermiteRemainder d p k|
        / (Nat.factorial (p - 1) : ℝ)
      ≤ S₁ * ((d : ℝ) * ((d + 1 : ℝ)) ^ ((d + 1) * p)
        / (Nat.factorial (p - 1) : ℝ)) := by
    refine ((div_le_div_right hF).2 (abs_sum_hermiteRemainder_le d p a)).trans_eq ?_
    rw [mul_div_assoc]
  refine lt_of_le_of_lt hstep ?_
  rcases eq_or_lt_of_le hS₁0 with h0 | h0
  · rw [← h0]
    simp
  · refine (mul_lt_mul_of_pos_left hsmall h0).trans ?_
    rw [mul_one_div]
    exact (div_lt_one (by linarith : (0:ℝ) < S₁ + 1)).2 (lt_add_one S₁)
