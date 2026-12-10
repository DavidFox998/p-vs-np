import Mathlib
import LindemannSymInteger
import LindemannExp

/-!
# S-4 — the rebuilt assembly over the support `S`

The closing file of the symmetrized Lindemann build (Stage 2
of the Lindemann lane). From the S-1/S-2/S-3 data over the
support `S` it proves:

* `lindemann_exp` — a nonzero algebraic exponent with
  algebraic exponential value is impossible;
* `transcendental_pi_v4120` — `π` is transcendental over `ℚ`
  at the v4.12.0 pin, via Files 2A/2B.

R2 (verified on paper before this file was written, per the
re-scope plan): for `q = linAuxL α β p γ₀`, the factored form
`q = (ℓX - ℓγ₀)^(p-1) * ∏_{γ ∈ S∖{γ₀}} (ℓX - ℓγ)^p` gives
`coeffBoundC q ≤ C₂ ^ D'` with
`C₂ = |ℓ| * (1 + Σ_{γ ∈ S} ‖γ‖)`, proved below as
`coeffBoundC_linAuxL`; with 2C-4's `norm_linRem_le` the
normalized values `Ã(γ₀)` are then
`≤ K * C₃ ^ (card S * p) / (p - 1)!`, a shape 2C-4's limit
lemmas drive below `1` at a large prime, while the S-3
congruence keeps the norm `N ≢ 0 (mod p)`.
-/

namespace Lindemann

open Polynomial

/-- The root bound `M = Σ_{γ ∈ S} ‖γ‖`: every support
point has norm at most `M`. -/
noncomputable def linRootBound (α β : ℂ) : ℝ :=
  ∑ γ ∈ linSupport α β, ‖γ‖

theorem linRootBound_nonneg (α β : ℂ) : 0 ≤ linRootBound α β :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_linRootBound (α β : ℂ) {γ : ℂ}
    (hγ : γ ∈ linSupport α β) : ‖γ‖ ≤ linRootBound α β := by
  unfold linRootBound
  exact Finset.single_le_sum (f := fun γ : ℂ => ‖γ‖) (fun i _ => norm_nonneg _) hγ

theorem coeffBoundC_one : coeffBoundC (1 : ℂ[X]) = 1 := by
  simp [coeffBoundC]

/-- One linear factor step for the coefficient bound:
multiplying by `C a * X - C b` costs a factor
`‖a‖ + ‖b‖`. This is the induction step behind the
factored-form bound (R2). -/
theorem coeffBoundC_mul_linear (q : ℂ[X]) (a b : ℂ) :
    coeffBoundC (q * (C a * X - C b))
      ≤ coeffBoundC q * (‖a‖ + ‖b‖) := by
  have hdeg : (q * (C a * X - C b)).natDegree ≤ q.natDegree + 1 := by
    have h1 : (C a * X - C b : ℂ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      have hCa : (C a * X : ℂ[X]).natDegree ≤ 1 := by
        refine natDegree_mul_le.trans ?_
        have hCX : (X : ℂ[X]).natDegree = 1 := natDegree_X
        have hCC : (C a : ℂ[X]).natDegree ≤ 0 := (natDegree_C a).le
        omega
      have hCb : (C b : ℂ[X]).natDegree ≤ 0 := (natDegree_C b).le
      exact max_le hCa (le_trans hCb zero_le_one)
    exact natDegree_mul_le.trans (Nat.add_le_add_left h1 _)
  have hcoeff0 : (q * (C a * X - C b)).coeff 0 = -b * q.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_mul,
      eval_C, eval_X, eval_C, coeff_zero_eq_eval_zero]
    ring
  have hcoeffsucc : ∀ n : ℕ, (q * (C a * X - C b)).coeff (n + 1)
      = a * q.coeff n - b * q.coeff (n + 1) := by
    intro n
    have e1 : q * (C a * X) = (q * C a) * X := by ring
    rw [mul_sub, coeff_sub, e1, coeff_mul_X, coeff_mul_C,
      coeff_mul_C]
    ring
  have hterm : ∀ n : ℕ, ‖(q * (C a * X - C b)).coeff n‖
      ≤ ‖a‖ * ‖(q * X).coeff n‖ + ‖b‖ * ‖q.coeff n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hX0 : (q * X).coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero, eval_mul, eval_X]
        simp
      rw [hcoeff0, hX0, norm_zero, mul_zero, zero_add, norm_mul,
        norm_neg]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.pos_iff_ne_zero.mp hn)
      rw [hcoeffsucc, coeff_mul_X]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
  have hsumX : ∑ n ∈ Finset.range (q.natDegree + 2), ‖(q * X).coeff n‖
      = coeffBoundC q := by
    rw [Finset.sum_range_succ']
    have h0 : ‖(q * X).coeff 0‖ = 0 := by
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_X]
      simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_mul_X]
  calc coeffBoundC (q * (C a * X - C b))
      ≤ ∑ n ∈ Finset.range (q.natDegree + 2),
          ‖(q * (C a * X - C b)).coeff n‖ := by
        rw [coeffBoundC]
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset.2 (by omega)) fun i _ _ => norm_nonneg _
    _ ≤ ∑ n ∈ Finset.range (q.natDegree + 2),
          (‖a‖ * ‖(q * X).coeff n‖ + ‖b‖ * ‖q.coeff n‖) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = ‖a‖ * (∑ n ∈ Finset.range (q.natDegree + 2),
          ‖(q * X).coeff n‖)
        + ‖b‖ * (∑ n ∈ Finset.range (q.natDegree + 2),
          ‖q.coeff n‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ‖a‖ * coeffBoundC q + ‖b‖ * coeffBoundC q := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (le_of_eq hsumX) (norm_nonneg _)) ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact sum_norm_coeff_le_coeffBoundC q _
    _ = coeffBoundC q * (‖a‖ + ‖b‖) := by ring

/-- Iterating the linear factor step: a power of one
linear factor costs `(‖a‖ + ‖b‖) ^ e`. -/
theorem coeffBoundC_mul_linear_pow (q : ℂ[X]) (a b : ℂ) (e : ℕ) :
    coeffBoundC (q * (C a * X - C b) ^ e)
      ≤ coeffBoundC q * (‖a‖ + ‖b‖) ^ e := by
  induction e generalizing q with
  | zero => simp
  | succ e ih =>
    have hrw : q * (C a * X - C b) ^ (e + 1)
        = (q * (C a * X - C b) ^ e) * (C a * X - C b) := by
      rw [pow_succ]
      ring
    rw [hrw]
    refine (coeffBoundC_mul_linear _ a b).trans ?_
    refine (mul_le_mul_of_nonneg_right (ih q)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [pow_succ, mul_assoc]

/-- The factored product step: a product of powered
linear factors over a finset of roots, each factor bounded
by the constant `C`, costs `C ^ (card * e)`. -/
theorem coeffBoundC_prod_linear_pow (a : ℂ) (t : Finset ℂ)
    (e : ℕ) (B : ℝ) (hC : ∀ γ ∈ t, ‖a‖ + ‖a * γ‖ ≤ B) (q : ℂ[X]) :
    coeffBoundC (q * ∏ γ ∈ t, (C a * X - C (a * γ)) ^ e)
      ≤ coeffBoundC q * B ^ (t.card * e) := by
  induction t using Finset.induction generalizing q with
  | empty => simp
  | @insert γ t hγ ih =>
    have hCt : ∀ γ' ∈ t, ‖a‖ + ‖a * γ'‖ ≤ B :=
      fun γ' hγ' => hC γ' (Finset.mem_insert_of_mem hγ')
    have hC0 : 0 ≤ B :=
      le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (hC γ (Finset.mem_insert_self γ t))
    rw [Finset.prod_insert hγ, ← mul_assoc]
    refine (ih hCt (q * (C a * X - C (a * γ)) ^ e)).trans ?_
    have hstep : coeffBoundC (q * (C a * X - C (a * γ)) ^ e)
        ≤ coeffBoundC q * B ^ e :=
      (coeffBoundC_mul_linear_pow q a (a * γ) e).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left (add_nonneg (norm_nonneg _)
            (norm_nonneg _)) (hC γ (Finset.mem_insert_self γ t)) e)
          (coeffBoundC_nonneg q))
    refine (mul_le_mul_of_nonneg_right hstep
      (pow_nonneg hC0 _)).trans ?_
    have hexp : (insert γ t).card * e = e + t.card * e := by
      rw [Finset.card_insert_of_not_mem hγ]
      ring
    rw [hexp, pow_add]
    exact le_of_eq (mul_assoc _ _ _)

/-- **The R2 factored-form bound.** For `γ₀ ∈ S`, the
coefficient bound of the scaled auxiliary polynomial is at
most `C₂ ^ D'`, where `C₂ = |ℓ| * (1 + M)`, `M` is the root
bound, and `D' = (p - 1) + |S ∖ {γ₀}| * p` is its degree. -/
theorem coeffBoundC_linAuxL (α β : ℂ) (p : ℕ)
    {γ₀ : ℂ} (hγ₀ : γ₀ ∈ linSupport α β) :
    coeffBoundC (linAuxL α β p γ₀)
      ≤ (((|linL α| : ℤ) : ℝ) * (1 + linRootBound α β))
        ^ ((p - 1) + ((linSupport α β).erase γ₀).card * p) := by
  set C₂ : ℝ := ((|linL α| : ℤ) : ℝ) * (1 + linRootBound α β)
    with hC₂
  have hLnorm : ‖(linL α : ℂ)‖ = ((|linL α| : ℤ) : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
  have hfac : ∀ γ ∈ linSupport α β,
      ‖(linL α : ℂ)‖ + ‖(linL α : ℂ) * γ‖ ≤ C₂ := by
    intro γ hγ
    have hγM : ‖γ‖ ≤ linRootBound α β :=
      norm_le_linRootBound α β hγ
    have hL0 : (0:ℝ) ≤ ‖(linL α : ℂ)‖ := norm_nonneg _
    calc ‖(linL α : ℂ)‖ + ‖(linL α : ℂ) * γ‖
        = ‖(linL α : ℂ)‖ * (1 + ‖γ‖) := by
          rw [norm_mul]; ring
      _ ≤ ‖(linL α : ℂ)‖ * (1 + linRootBound α β) :=
          mul_le_mul_of_nonneg_left (by linarith) hL0
      _ = C₂ := by rw [hC₂, hLnorm]
  have h1 : coeffBoundC (linAuxL α β p γ₀)
      ≤ coeffBoundC ((C (linL α : ℂ) * X - C ((linL α : ℂ) * γ₀))
          ^ (p - 1)) * C₂ ^ (((linSupport α β).erase γ₀).card * p) := by
    show coeffBoundC ((C (linL α : ℂ) * X
        - C ((linL α : ℂ) * γ₀)) ^ (p - 1)
        * ∏ γ ∈ (linSupport α β).erase γ₀,
          (C (linL α : ℂ) * X - C ((linL α : ℂ) * γ)) ^ p) ≤ _
    refine coeffBoundC_prod_linear_pow (linL α : ℂ)
      ((linSupport α β).erase γ₀) p C₂ ?_
      ((C (linL α : ℂ) * X - C ((linL α : ℂ) * γ₀)) ^ (p - 1))
    intro γ hγ
    exact hfac γ (Finset.mem_of_mem_erase hγ)
  refine h1.trans ?_
  have h2 : coeffBoundC ((C (linL α : ℂ) * X
        - C ((linL α : ℂ) * γ₀)) ^ (p - 1)) ≤ C₂ ^ (p - 1) := by
    have h := coeffBoundC_mul_linear_pow (1 : ℂ[X]) (linL α : ℂ)
      ((linL α : ℂ) * γ₀) (p - 1)
    rw [one_mul, coeffBoundC_one, one_mul] at h
    exact h.trans (pow_le_pow_left (add_nonneg (norm_nonneg _)
      (norm_nonneg _)) (hfac γ₀ hγ₀) (p - 1))
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]
    refine mul_nonneg ?_ (by linarith [linRootBound_nonneg α β])
    exact_mod_cast (abs_nonneg (linL α) : (0:ℤ) ≤ |linL α|)
  refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hC₂0 _)).trans ?_
  rw [← pow_add]

/-- Roots of the integer-normalized minimal polynomial
are nonzero when `α ≠ 0` (its constant coefficient is
nonzero). -/
theorem ne_zero_of_mem_linRoots (α : ℂ) (hα : IsAlgebraic ℚ α)
    (hα0 : α ≠ 0) {z : ℂ} (hz : z ∈ linRoots α) : z ≠ 0 := by
  intro hzz
  rw [mem_linRoots] at hz
  have hne : (linM α).map (Int.castRingHom ℂ) ≠ 0 :=
    linM_map_ne_zero hα
  have hev : ((linM α).map (Int.castRingHom ℂ)).eval z = 0 :=
    (Polynomial.mem_roots hne).mp hz
  rw [hzz, ← coeff_zero_eq_eval_zero, coeff_map] at hev
  exact (Int.cast_ne_zero.mpr (linM_coeff_zero_ne_zero hα hα0)) hev

/-- The extremal tuple: at each root, take the top
coefficient index `linD β` where the direction `c` is
positive, and the index `k` (to be instantiated with the
least nonzero coefficient index) where it is not. -/
noncomputable def linTupleStar (α β : ℂ) (c : ℂ) (k : ℕ)
    (hk : k ≤ linD β) : linTuple α β :=
  fun z => if 0 < ((z : ℂ) * c).re
    then ⟨linD β, Nat.lt_succ_self _⟩
    else ⟨k, Nat.lt_succ_of_le hk⟩

theorem linTupleStar_val (α β : ℂ) (c : ℂ) (k : ℕ)
    (hk : k ≤ linD β) (z : linRoots α) :
    (linTupleStar α β c k hk z : ℕ)
      = if 0 < ((z : ℂ) * c).re then linD β else k := by
  dsimp only [linTupleStar]
  by_cases h : 0 < ((z : ℂ) * c).re
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- **The support is nonempty.** Extremal-functional
argument: choose a direction `c` with `(z * c).re ≠ 0` at
every root `z` of `M_α`; the tuple `κ*` maximizing
`Re(γ(κ) * c)` termwise (top coefficient `d` where the
direction is positive, the least nonzero coefficient
index `kmin` where it is negative) is then the unique
tuple over its own exponent value with nonzero weight,
so `δ(γ(κ*)) = δtuple(κ*) ≠ 0`. -/
theorem linSupport_nonempty (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hα0 : α ≠ 0) (hβ : IsAlgebraic ℚ β) :
    (linSupport α β).Nonempty := by
  have hDne : (linM β).coeff (linD β) ≠ 0 := by
    have hℓc : (linM β).coeff (linD β) = linL β := by
      rw [linL, leadingCoeff, linM_natDegree hβ]
    rw [hℓc]
    exact linL_ne_zero hβ
  have hex : ∃ n : ℕ, (linM β).coeff n ≠ 0 := ⟨linD β, hDne⟩
  set kmin : ℕ := Nat.find hex
  have hkmin0 : (linM β).coeff kmin ≠ 0 := Nat.find_spec hex
  have hkminmin : ∀ k < kmin, (linM β).coeff k = 0 := by
    intro k hk
    exact not_not.mp (Nat.find_min hex hk)
  have hkminle : kmin ≤ linD β := Nat.find_min' hex hDne
  set B : Finset ℝ := (linRoots α).image (fun z => z.re / z.im)
  obtain ⟨t, -, htB⟩ := Set.Infinite.exists_not_mem_finset
    Set.infinite_univ B
  set c : ℂ := 1 + (t : ℂ) * Complex.I with hcdef
  have hre : ∀ z : ℂ, (z * c).re = z.re - t * z.im := by
    intro z
    simp [hcdef, Complex.mul_re, Complex.mul_im]
    ring
  have hφ : ∀ z ∈ linRoots α, (z * c).re ≠ 0 := by
    intro z hz hzero
    rw [hre] at hzero
    by_cases him : z.im = 0
    · have hre0 : z.re ≠ 0 := by
        intro hre0
        exact ne_zero_of_mem_linRoots α hα hα0 hz
          (Complex.ext hre0 him)
      rw [him, mul_zero, sub_zero] at hzero
      exact hre0 hzero
    · have hteq : t = z.re / z.im := by
        have h2 : t * z.im = z.re := by linarith
        rw [eq_div_iff him]
        exact h2
      exact htB (hteq ▸ Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  set κstar : linTuple α β := linTupleStar α β c kmin hkminle
  have hκval : ∀ z : linRoots α, (κstar z : ℕ)
      = if 0 < ((z : ℂ) * c).re then linD β else kmin :=
    fun z => linTupleStar_val α β c kmin hkminle z
  set γstar : ℂ := linGamma α β κstar with hγdef
  have hδκ : linDeltaTuple α β κstar ≠ 0 := by
    have h : (∏ z : linRoots α, (linM β).coeff (κstar z)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro z _
      rw [hκval z]
      by_cases hpos : 0 < ((z : ℂ) * c).re
      · rw [if_pos hpos]
        exact hDne
      · rw [if_neg hpos]
        exact hkmin0
    exact h
  have hφsum : ∀ κ : linTuple α β, (linGamma α β κ * c).re
      = ∑ z : linRoots α, ((κ z : ℕ) : ℝ) * ((z : ℂ) * c).re := by
    intro κ
    have e1 : linGamma α β κ * c
        = ∑ z : linRoots α, ((κ z : ℕ) : ℂ) * ((z : ℂ) * c) := by
      rw [linGamma, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [nsmul_eq_mul, mul_assoc]
    calc (linGamma α β κ * c).re
        = ∑ z : linRoots α,
            (((κ z : ℕ) : ℂ) * ((z : ℂ) * c)).re := by
          rw [e1]
          exact map_sum Complex.reAddGroupHom _ _
      _ = ∑ z : linRoots α, ((κ z : ℕ) : ℝ) * ((z : ℂ) * c).re := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have e3 : ((κ z : ℕ) : ℂ) = (((κ z : ℕ) : ℝ) : ℂ) := by
            rw [Complex.ofReal_natCast]
          rw [e3]
          simp [Complex.mul_re]
  have hfib : ∀ κ : linTuple α β, linGamma α β κ = γstar →
      linDeltaTuple α β κ ≠ 0 → κ = κstar := by
    intro κ hγ hδ
    have hle : ∀ z : linRoots α, ((κ z : ℕ) : ℝ) * ((z : ℂ) * c).re
        ≤ ((κstar z : ℕ) : ℝ) * ((z : ℂ) * c).re := by
      intro z
      by_cases hpos : 0 < ((z : ℂ) * c).re
      · rw [hκval z, if_pos hpos]
        refine mul_le_mul_of_nonneg_right ?_ hpos.le
        have hκle : (κ z : ℕ) ≤ linD β :=
          Nat.lt_succ_iff.mp (κ z).isLt
        exact_mod_cast hκle
      · have hneg : ((z : ℂ) * c).re < 0 :=
          lt_of_le_of_ne (le_of_not_lt hpos) (hφ z z.property)
        rw [hκval z, if_neg hpos]
        refine mul_le_mul_of_nonpos_right ?_ hneg.le
        have hkκ : kmin ≤ (κ z : ℕ) := by
          by_contra hlt
          push_neg at hlt
          exact hδ (Finset.prod_eq_zero (Finset.mem_univ z)
            (hkminmin _ hlt))
        exact_mod_cast hkκ
    have hsum : ∑ z : linRoots α, ((κ z : ℕ) : ℝ) * ((z : ℂ) * c).re
        = ∑ z : linRoots α,
          ((κstar z : ℕ) : ℝ) * ((z : ℂ) * c).re := by
      rw [← hφsum κ, ← hφsum κstar, hγ, hγdef]
    have heq : ∀ z : linRoots α,
        ((κ z : ℕ) : ℝ) * ((z : ℂ) * c).re
          = ((κstar z : ℕ) : ℝ) * ((z : ℂ) * c).re := by
      intro z
      exact (Finset.sum_eq_sum_iff_of_le
        (fun z _ => hle z)).mp hsum z (Finset.mem_univ z)
    funext z
    have hz := heq z
    have hφz : ((z : ℂ) * c).re ≠ 0 := hφ z z.property
    have hcast : ((κ z : ℕ) : ℝ) = ((κstar z : ℕ) : ℝ) :=
      mul_right_cancel₀ hφz hz
    have hval : (κ z : ℕ) = (κstar z : ℕ) := by exact_mod_cast hcast
    exact Fin.ext hval
  have hδγ : linDelta α β γstar ≠ 0 := by
    have hsum : (∑ κ ∈ Finset.univ.filter
        (fun κ => linGamma α β κ = γstar), linDeltaTuple α β κ)
        = linDeltaTuple α β κstar := by
      refine Finset.sum_eq_single κstar ?_ ?_
      · intro κ hκ hne
        rw [Finset.mem_filter] at hκ
        by_contra hδ0
        exact hne (hfib κ hκ.2 hδ0)
      · intro hκnot
        exact absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_univ κstar, hγdef.symm⟩) hκnot
    rw [show linDelta α β γstar = ∑ κ ∈ Finset.univ.filter
      (fun κ => linGamma α β κ = γstar), linDeltaTuple α β κ
      from rfl, hsum]
    exact hδκ
  exact ⟨γstar, (mem_linSupport α β).mpr ⟨hδγ, κstar, hγdef.symm⟩⟩

/-- The Hermite identity at every support point, summed
against the weights: since `Σ_{γ ∈ S} δ(γ) e^γ = 0`, the
auxiliary value is the normalized remainder average. -/
theorem linAuxVal_eq_remainder (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (h : Complex.exp α = β) (p : ℕ)
    (γ₀ : ℂ) :
    linAuxVal α β p γ₀
      = (∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ)
          * linRem (linAuxL α β p γ₀) γ)
        / (Nat.factorial (p - 1) : ℂ) := by
  have hF0 : ((Nat.factorial (p - 1) : ℂ)) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (p - 1)).ne'
  have hF : ∀ γ : ℂ, (linFC (linAuxL α β p γ₀)).eval γ
      = Complex.exp γ * (linFC (linAuxL α β p γ₀)).eval 0
        - linRem (linAuxL α β p γ₀) γ := by
    intro γ
    have hh := exp_mul_linFC_eval_zero (linAuxL α β p γ₀) γ
    exact eq_sub_iff_add_eq.mpr hh.symm
  have hsum : ∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ)
        * ((linFC (linAuxL α β p γ₀)).eval γ
          / (Nat.factorial (p - 1) : ℂ))
      = -((∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ)
          * linRem (linAuxL α β p γ₀) γ)
          / (Nat.factorial (p - 1) : ℂ)) := by
    have hterm : ∀ γ ∈ linSupport α β, (linDelta α β γ : ℂ)
          * ((linFC (linAuxL α β p γ₀)).eval γ
            / (Nat.factorial (p - 1) : ℂ))
        = ((linDelta α β γ : ℂ) * Complex.exp γ)
            * ((linFC (linAuxL α β p γ₀)).eval 0
              / (Nat.factorial (p - 1) : ℂ))
          - ((linDelta α β γ : ℂ)
              * linRem (linAuxL α β p γ₀) γ)
            * (1 / (Nat.factorial (p - 1) : ℂ)) := by
      intro γ _
      rw [hF γ]
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul,
      expEval_eq_zero α β hα hβ h, zero_mul, zero_sub, mul_one_div]
  unfold linAuxVal
  rw [hsum, neg_neg]

/-- **Smallness of the auxiliary values.** With
`R = 1 + M`, `C₂ = |ℓ| * R` and `C₃ = C₂ * R`, every
`Ã(γ₀)` is at most
`K * C₃ ^ (card S * p) / (p - 1)!` where
`K = (Σ_{γ ∈ S} ‖δ(γ)‖) * (R * e^R)` — the shape the
factorial kills as `p → ∞` through primes. -/
theorem norm_linAuxVal_le (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (h : Complex.exp α = β) (p : ℕ)
    (hp : 1 ≤ p) {γ₀ : ℂ} (hγ₀ : γ₀ ∈ linSupport α β) :
    ‖linAuxVal α β p γ₀‖
      ≤ (∑ γ ∈ linSupport α β, ‖(linDelta α β γ : ℂ)‖)
        * ((1 + linRootBound α β)
          * Real.exp (1 + linRootBound α β))
        * ((((|linL α| : ℤ) : ℝ) * (1 + linRootBound α β))
            * (1 + linRootBound α β))
          ^ ((linSupport α β).card * p)
        / (Nat.factorial (p - 1) : ℝ) := by
  set R : ℝ := 1 + linRootBound α β with hRdef
  set C₂ : ℝ := ((|linL α| : ℤ) : ℝ) * R with hC₂def
  have hM0 : 0 ≤ linRootBound α β := linRootBound_nonneg α β
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hC₂1 : 1 ≤ C₂ := by
    rw [hC₂def, hRdef]
    have hL1 : (1:ℝ) ≤ ((|linL α| : ℤ) : ℝ) := by
      have hLne : linL α ≠ 0 := linL_ne_zero hα
      have h1 := Int.one_le_abs hLne
      calc (1:ℝ) = ((1:ℤ) : ℝ) := by norm_num
        _ ≤ ((|linL α| : ℤ) : ℝ) := by exact_mod_cast h1
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ ((|linL α| : ℤ) : ℝ) * (1 + linRootBound α β) :=
        mul_le_mul hL1 (by linarith) (by norm_num) (by linarith)
  have hC₂0 : 0 ≤ C₂ := le_trans zero_le_one hC₂1
  have hdeg : (p - 1) + ((linSupport α β).erase γ₀).card * p
      ≤ (linSupport α β).card * p := by
    rw [Finset.card_erase_of_mem hγ₀]
    have hc : 1 ≤ (linSupport α β).card :=
      Finset.card_pos.mpr ⟨γ₀, hγ₀⟩
    have e : (linSupport α β).card * p
        = ((linSupport α β).card - 1) * p + p := by
      conv_lhs => rw [← Nat.sub_add_cancel hc]
      rw [Nat.add_mul, one_mul]
    rw [e]
    omega
  have hCB : coeffBoundC (linAuxL α β p γ₀)
      ≤ C₂ ^ ((linSupport α β).card * p) :=
    (coeffBoundC_linAuxL α β p hγ₀).trans
      (pow_le_pow_right hC₂1 hdeg)
  have hRem : ∀ γ ∈ linSupport α β,
      ‖linRem (linAuxL α β p γ₀) γ‖
        ≤ (R * Real.exp R)
          * (C₂ * R) ^ ((linSupport α β).card * p) := by
    intro γ hγ
    have hγR : ‖γ‖ ≤ R :=
      le_trans (norm_le_linRootBound α β hγ)
        (by rw [hRdef]; linarith)
    have h3 : R ^ (linAuxL α β p γ₀).natDegree
        ≤ R ^ ((linSupport α β).card * p) := by
      refine pow_le_pow_right hR1 ?_
      rw [linAuxL_natDegree α β hα p hγ₀]
      exact hdeg
    have hAB : ‖γ‖ * Real.exp R * coeffBoundC (linAuxL α β p γ₀)
        ≤ R * Real.exp R * C₂ ^ ((linSupport α β).card * p) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hγR
          (Real.exp_nonneg _)) hCB (coeffBoundC_nonneg _)
        (mul_nonneg hR0 (Real.exp_nonneg _))
    refine (norm_linRem_le (linAuxL α β p γ₀) γ hR1 hγR).trans ?_
    refine (mul_le_mul hAB h3 (pow_nonneg hR0 _)
      (mul_nonneg (mul_nonneg hR0 (Real.exp_nonneg _))
        (pow_nonneg hC₂0 _))).trans ?_
    have hpow : (C₂ * R) ^ ((linSupport α β).card * p)
        = C₂ ^ ((linSupport α β).card * p)
          * R ^ ((linSupport α β).card * p) := mul_pow _ _ _
    rw [hpow, mul_assoc]
  rw [linAuxVal_eq_remainder α β hα hβ h p γ₀, norm_div]
  have hFnorm : ‖((Nat.factorial (p - 1) : ℂ))‖
      = (Nat.factorial (p - 1) : ℝ) := by
    have e : ((Nat.factorial (p - 1) : ℂ))
        = (((Nat.factorial (p - 1) : ℤ)) : ℂ) := by
      rw [Int.cast_natCast]
    rw [e, Complex.norm_intCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hFnorm]
  refine (div_le_div_right
    (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr ?_
  calc ‖∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ)
          * linRem (linAuxL α β p γ₀) γ‖
      ≤ ∑ γ ∈ linSupport α β, ‖(linDelta α β γ : ℂ)
          * linRem (linAuxL α β p γ₀) γ‖ := norm_sum_le _ _
    _ ≤ ∑ γ ∈ linSupport α β, ‖(linDelta α β γ : ℂ)‖
          * ((R * Real.exp R)
            * (C₂ * R) ^ ((linSupport α β).card * p)) := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hRem γ hγ) (norm_nonneg _)
    _ = (∑ γ ∈ linSupport α β, ‖(linDelta α β γ : ℂ)‖)
          * ((R * Real.exp R)
            * (C₂ * R) ^ ((linSupport α β).card * p)) := by
        rw [Finset.sum_mul]
    _ = (∑ γ ∈ linSupport α β, ‖(linDelta α β γ : ℂ)‖)
          * (R * Real.exp R)
          * (C₂ * R) ^ ((linSupport α β).card * p) :=
        (mul_assoc _ _ _).symm

/-- A prime larger than the absolute value of a nonzero
integer does not divide it. -/
theorem prime_not_dvd_of_natAbs_lt {p : ℕ} (_hp : p.Prime)
    {n : ℤ} (hn : n ≠ 0) (h : n.natAbs < p) : ¬ (p : ℤ) ∣ n := by
  intro hdvd
  have h1 : p ∣ n.natAbs := by
    have hh := (Int.natAbs_dvd_natAbs).mpr hdvd
    simpa using hh
  have h2 : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h1
  omega

/-- **Lindemann (single exponent).** If `α ≠ 0` is
algebraic over `ℚ` and `e^α` is algebraic over `ℚ`, a
contradiction: at a large prime `p` the norm `N` of the
auxiliary values is an integer of norm `< 1`, hence `0`,
but the S-3 congruence puts
`N ≡ (-1)^s (∏ δ) ℓ^{(p-1)s} d^p \not\equiv 0 (mod p)`
with every factor nonzero mod `p`. -/
theorem lindemann_exp (α : ℂ) (hα : IsAlgebraic ℚ α)
    (hα0 : α ≠ 0) (hβ : IsAlgebraic ℚ (Complex.exp α)) :
    False := by
  set β : ℂ := Complex.exp α with hβdef
  obtain ⟨γstar, hγstar⟩ := linSupport_nonempty α β hα hα0 hβ
  obtain ⟨d, hdC, hd0⟩ := linDisc_mem_int α β hα
  set Pδ : ℤ := ∏ γ₀ ∈ linSupport α β, linDelta α β γ₀ with hPδdef
  have hPδ0 : Pδ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun γ₀ hγ₀ =>
      linDelta_ne_zero_of_mem_support α β hγ₀
  have hL0 : linL α ≠ 0 := linL_ne_zero hα
  set R : ℝ := 1 + linRootBound α β with hRdef
  set C₂ : ℝ := ((|linL α| : ℤ) : ℝ) * R with hC₂def
  set C₃ : ℝ := C₂ * R with hC₃def
  set K : ℝ := (∑ γ ∈ linSupport α β, ‖(linDelta α β γ : ℂ)‖)
    * (R * Real.exp R) with hKdef
  have hM0 : 0 ≤ linRootBound α β := linRootBound_nonneg α β
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hC₂1 : 1 ≤ C₂ := by
    rw [hC₂def, hRdef]
    have hL1 : (1:ℝ) ≤ ((|linL α| : ℤ) : ℝ) := by
      have h1 := Int.one_le_abs hL0
      calc (1:ℝ) = ((1:ℤ) : ℝ) := by norm_num
        _ ≤ ((|linL α| : ℤ) : ℝ) := by exact_mod_cast h1
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ ((|linL α| : ℤ) : ℝ) * (1 + linRootBound α β) :=
        mul_le_mul hL1 (by linarith) (by norm_num) (by linarith)
  have hC₃1 : 1 ≤ C₃ := by
    rw [hC₃def]
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ C₂ * R := mul_le_mul hC₂1 hR1 (by norm_num) (by linarith)
  have hC₃0 : 0 ≤ C₃ := le_trans zero_le_one hC₃1
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg hR0 (Real.exp_nonneg _))
  have hKpos : 0 < K := by
    rw [hKdef]
    refine mul_pos ?_ (mul_pos (by linarith) (Real.exp_pos _))
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun i _ => norm_nonneg _) hγstar)
    rw [norm_pos_iff]
    exact_mod_cast (linDelta_ne_zero_of_mem_support α β hγstar)
  set M₀ : ℕ := max (max (linL α).natAbs Pδ.natAbs) d.natAbs + 1
    with hM₀def
  obtain ⟨p, hpM, hpprime, hsmall⟩ :=
    exists_prime_pow_div_factorial_pred_small
      (C₃ ^ (linSupport α β).card)
      (show (0:ℝ) < 1 / (K + 1) by positivity) M₀
  have hp1 : 1 ≤ p := by
    have h1 : 1 ≤ M₀ := by rw [hM₀def]; omega
    omega
  have hpL : ¬ (p : ℤ) ∣ linL α :=
    prime_not_dvd_of_natAbs_lt hpprime hL0 (by
      have hle : (linL α).natAbs
          ≤ max (max (linL α).natAbs Pδ.natAbs) d.natAbs :=
        le_max_of_le_left (le_max_left _ _)
      omega)
  have hpPδ : ¬ (p : ℤ) ∣ Pδ :=
    prime_not_dvd_of_natAbs_lt hpprime hPδ0 (by
      have hle : Pδ.natAbs
          ≤ max (max (linL α).natAbs Pδ.natAbs) d.natAbs :=
        le_max_of_le_left (le_max_right _ _)
      omega)
  have hpd : ¬ (p : ℤ) ∣ d :=
    prime_not_dvd_of_natAbs_lt hpprime hd0 (by
      have hle : d.natAbs
          ≤ max (max (linL α).natAbs Pδ.natAbs) d.natAbs :=
        le_max_right _ _
      omega)
  obtain ⟨nN, hnN⟩ := linNormVal_mem_int α β hα hβ p hp1
  obtain ⟨W, hWint, d₂, hd₂C, hcongr⟩ :=
    linNormVal_congr α β hα hβ p hpprime hp1
  have hd₂ : d₂ = d := by
    have he : (d₂ : ℂ) = (d : ℂ) := by rw [hd₂C, hdC]
    exact_mod_cast he
  rw [hd₂] at hcongr
  set nRHS : ℤ := (-1) ^ (linSupport α β).card * Pδ
    * (linL α) ^ ((p - 1) * (linSupport α β).card) * d ^ p
    with hnRHSdef
  have hcongrC : (nN : ℂ) = (nRHS : ℂ) + (p : ℂ) * W := by
    rw [hnN, hcongr, hnRHSdef, hPδdef]
    push_cast
    ring
  have hdvd : (p : ℤ) ∣ (nN - nRHS) := by
    have hWC : ((nN - nRHS : ℤ) : ℂ) = (p : ℂ) * W := by
      push_cast
      linear_combination hcongrC
    set qW : ℚ := ((nN - nRHS : ℚ)) / (p : ℚ) with hqWdef
    have hpC : (p : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : p ≠ 0)
    have hqWC : (qW : ℂ) = W := by
      have e : (qW : ℂ) = ((nN - nRHS : ℤ) : ℂ) / (p : ℂ) := by
        rw [hqWdef]
        push_cast
        ring
      rw [e]
      exact (div_eq_iff hpC).mpr (by rw [hWC, mul_comm])
    have hWintQ : IsIntegral ℤ qW := by
      rw [← hqWC] at hWint
      exact hWint.tower_bot_of_field
    obtain ⟨w₀, hw₀⟩ := int_of_isIntegral_rat qW hWintQ
    have hpQ : (p : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : p ≠ 0)
    have hpw : (p : ℚ) * (w₀ : ℚ) = ((nN - nRHS : ℤ) : ℚ) := by
      have hcast : ((nN - nRHS : ℤ) : ℚ) = (nN : ℚ) - (nRHS : ℚ) :=
        Int.cast_sub _ _
      rw [hcast, hw₀, hqWdef, mul_div_cancel₀ _ hpQ]
    have hpwZ : (p : ℤ) * w₀ = nN - nRHS := by
      have h2 : (((p : ℤ) * w₀ : ℤ) : ℚ)
          = ((nN - nRHS : ℤ) : ℚ) := by
        push_cast
        push_cast at hpw
        exact hpw
      exact_mod_cast h2
    exact ⟨w₀, hpwZ.symm⟩
  have hsmall' : C₃ ^ ((linSupport α β).card * p)
      / (Nat.factorial (p - 1) : ℝ) < 1 / (K + 1) := by
    have h := hsmall
    rw [abs_of_nonneg (pow_nonneg hC₃0 _), ← pow_mul] at h
    exact h
  have hfac : ∀ γ₀ ∈ linSupport α β, ‖linAuxVal α β p γ₀‖
      ≤ K * C₃ ^ ((linSupport α β).card * p)
        / (Nat.factorial (p - 1) : ℝ) := by
    intro γ₀ hγ₀
    have h := norm_linAuxVal_le α β hα hβ hβdef.symm p hp1 hγ₀
    rw [← hRdef, ← hC₂def, ← hKdef, ← hC₃def] at h
    exact h
  have hbound : K * C₃ ^ ((linSupport α β).card * p)
      / (Nat.factorial (p - 1) : ℝ) < 1 := by
    calc K * C₃ ^ ((linSupport α β).card * p)
          / (Nat.factorial (p - 1) : ℝ)
        = K * (C₃ ^ ((linSupport α β).card * p)
          / (Nat.factorial (p - 1) : ℝ)) := by
          rw [mul_div_assoc]
      _ < K * (1 / (K + 1)) :=
          mul_lt_mul_of_pos_left hsmall' hKpos
      _ = K / (K + 1) := by rw [mul_one_div]
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hNsmall : ‖(nN : ℂ)‖ < 1 := by
    have hprod : ‖linNormVal α β p‖
        ≤ ∏ γ₀ ∈ linSupport α β, ‖linAuxVal α β p γ₀‖ := by
      unfold linNormVal
      exact Finset.norm_prod_le _ _
    have hle : ∏ γ₀ ∈ linSupport α β, ‖linAuxVal α β p γ₀‖
        ≤ ∏ _γ₀ ∈ linSupport α β,
          (K * C₃ ^ ((linSupport α β).card * p)
            / (Nat.factorial (p - 1) : ℝ)) :=
      Finset.prod_le_prod (fun _γ₀ _ => norm_nonneg _)
        (fun γ₀ hγ₀ => hfac γ₀ hγ₀)
    have hconst : ∏ _γ₀ ∈ linSupport α β,
          (K * C₃ ^ ((linSupport α β).card * p)
            / (Nat.factorial (p - 1) : ℝ))
        = (K * C₃ ^ ((linSupport α β).card * p)
            / (Nat.factorial (p - 1) : ℝ)) ^ (linSupport α β).card :=
      Finset.prod_const _
    have hNle : ‖(nN : ℂ)‖ ≤ (K * C₃ ^ ((linSupport α β).card * p)
        / (Nat.factorial (p - 1) : ℝ)) ^ (linSupport α β).card := by
      have h := hprod.trans hle
      rw [hconst] at h
      rw [← hnN] at h
      exact h
    refine hNle.trans_lt ?_
    have hx0 : 0 ≤ K * C₃ ^ ((linSupport α β).card * p)
        / (Nat.factorial (p - 1) : ℝ) :=
      div_nonneg (mul_nonneg hK0 (pow_nonneg hC₃0 _))
        (Nat.cast_nonneg _)
    have hcard1 : 1 ≤ (linSupport α β).card :=
      Finset.card_pos.mpr ⟨γstar, hγstar⟩
    calc (K * C₃ ^ ((linSupport α β).card * p)
          / (Nat.factorial (p - 1) : ℝ)) ^ (linSupport α β).card
        ≤ (K * C₃ ^ ((linSupport α β).card * p)
          / (Nat.factorial (p - 1) : ℝ)) ^ 1 :=
          pow_le_pow_of_le_one hx0 hbound.le hcard1
      _ < 1 := by rw [pow_one]; exact hbound
  have hnN0 : nN = 0 := by
    by_contra hne
    have h1 : (1:ℝ) ≤ |(nN : ℝ)| := by
      have h := Int.one_le_abs hne
      calc (1:ℝ) = ((1:ℤ) : ℝ) := by norm_num
        _ ≤ ((|nN| : ℤ) : ℝ) := by exact_mod_cast h
        _ = |(nN : ℝ)| := by rw [Int.cast_abs]
    have h2 : ‖(nN : ℂ)‖ = |(nN : ℝ)| := Complex.norm_intCast nN
    linarith
  haveI : Fact p.Prime := ⟨hpprime⟩
  have hcast : (nN : ZMod p) = (nRHS : ZMod p) := by
    have h0 : ((nN - nRHS : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (nN - nRHS) p).mpr hdvd
    rw [Int.cast_sub] at h0
    exact sub_eq_zero.mp h0
  have hnRHSne : (nRHS : ZMod p) ≠ 0 := by
    rw [hnRHSdef]
    push_cast
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hpPδ
    · exact pow_ne_zero _ (by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hpL)
    · exact pow_ne_zero _ (by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hpd)
  rw [hnN0, Int.cast_zero] at hcast
  exact hnRHSne hcast.symm

/-- **Capstone: `π` is transcendental over `ℚ`** at the
v4.12.0 pin. If `π` were algebraic, File 2A would make
`I * π` algebraic and nonzero, File 2B gives
`exp (I * π) = -1` algebraic, and `lindemann_exp` closes
the contradiction. -/
theorem transcendental_pi_v4120 : Transcendental ℚ Real.pi := by
  intro hπ
  obtain ⟨hexp, halg, hne, _⟩ := LindemannStage2.stage2B hπ
  refine lindemann_exp (Complex.I * (Real.pi : ℂ)) halg hne ?_
  rw [hexp]
  exact LindemannStage2.isAlgebraic_neg_one

end Lindemann
