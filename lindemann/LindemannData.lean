/-
LindemannData.lean — Lindemann lane, Stage 2, file 2C-1.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
The data package for the Lindemann build (STAGE2C-PLAN.md):
for `α : ℂ` algebraic over `ℚ`, the primitive integer
multiple `M` of `minpoly ℚ α`, its leading coefficient
`ℓ` and degree `d`; the basic facts — `M ≠ 0`, `M(α) = 0`
over `ℂ`, `ℓ ≠ 0`, `natDegree M = d`, `M.coeff 0 ≠ 0`,
the roots of `M` in `ℂ` number `d`, and `ℓ • α` is an
algebraic integer. Working tree only; no commit, no push.
-/
import Mathlib

open Polynomial

namespace Lindemann

/-- The primitive integer multiple of `minpoly ℚ α`:
`M ∈ ℤ[X]` with `M.map (algebraMap ℤ ℚ) = b • minpoly ℚ α`
for a nonzero integer `b` (the `integerNormalization`
spec). -/
noncomputable def linM (α : ℂ) : ℤ[X] :=
  IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)

/-- The degree `d` of `α` over `ℚ`. -/
noncomputable def linD (α : ℂ) : ℕ := (minpoly ℚ α).natDegree

/-- The leading coefficient `ℓ` of `M`. -/
noncomputable def linL (α : ℂ) : ℤ := (linM α).leadingCoeff

section

variable {α : ℂ}

private lemma hαint (hα : IsAlgebraic ℚ α) : IsIntegral ℚ α :=
  isAlgebraic_iff_isIntegral.mp hα

private lemma hmonic (hα : IsAlgebraic ℚ α) : (minpoly ℚ α).coeff (linD α) = 1 :=
  minpoly.monic (hαint hα)

/-- The scalar in the normalization spec: a nonzero
integer `b` with `(M.coeff i : ℚ) = b * (minpoly.coeff i)`
for every `i`. -/
theorem linM_spec : ∃ b : ℤ, b ≠ 0 ∧ ∀ i : ℕ,
    ((linM α).coeff i : ℚ) = (b : ℚ) * (minpoly ℚ α).coeff i := by
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (minpoly ℚ α)
  refine ⟨(b : ℤ), mem_nonZeroDivisors_iff_ne_zero.mp b.property, fun i => ?_⟩
  have h := hb i
  rw [algebraMap_int_eq, zsmul_eq_mul] at h
  exact h

/-- `M` kills `α` over `ℂ`. -/
theorem linM_aeval_eq_zero : aeval α (linM α) = 0 :=
  IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _ (minpoly.aeval ℚ α)

/-- `M ≠ 0`. -/
theorem linM_ne_zero (hα : IsAlgebraic ℚ α) : linM α ≠ 0 := by
  obtain ⟨b, hb0, hb⟩ := linM_spec
  intro hM
  have h1 : ((linM α).coeff (linD α) : ℚ) = 0 := by rw [hM]; simp
  rw [hb, hmonic hα, mul_one] at h1
  exact hb0 (by exact_mod_cast h1)

/-- `natDegree M = d`. -/
theorem linM_natDegree (hα : IsAlgebraic ℚ α) : (linM α).natDegree = linD α := by
  obtain ⟨b, hb0, hb⟩ := linM_spec
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have h1 : ((linM α).coeff j : ℚ) = (b : ℚ) * (minpoly ℚ α).coeff j := hb j
    have h2 : (minpoly ℚ α).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (show (minpoly ℚ α).natDegree < j from hj)
    rw [h2, mul_zero] at h1
    exact_mod_cast h1
  · apply le_natDegree_of_ne_zero
    have h1 : ((linM α).coeff (linD α) : ℚ) = (b : ℚ) * (minpoly ℚ α).coeff (linD α) :=
      hb _
    rw [hmonic hα, mul_one] at h1
    intro h0
    rw [h0] at h1
    simp at h1
    exact hb0 (by exact_mod_cast h1.symm)

/-- `ℓ ≠ 0`: indeed `(ℓ : ℚ) = b`, the spec's scalar. -/
theorem linL_ne_zero (hα : IsAlgebraic ℚ α) : linL α ≠ 0 := by
  obtain ⟨b, hb0, hb⟩ := linM_spec
  have h1 : ((linM α).coeff (linD α) : ℚ) = (b : ℚ) * (minpoly ℚ α).coeff (linD α) :=
    hb _
  rw [hmonic hα, mul_one] at h1
  have hℓ : linL α = b := by
    have h2 : (linM α).coeff (linM α).natDegree = b := by
      rw [linM_natDegree hα]
      exact_mod_cast h1
    rw [linL, leadingCoeff]
    exact h2
  rw [hℓ]
  exact hb0

/-- `d ≥ 1`. -/
theorem linD_pos (hα : IsAlgebraic ℚ α) : 0 < linD α :=
  minpoly.natDegree_pos (hαint hα)

/-- `M.coeff 0 ≠ 0` when `α ≠ 0`: no conjugate of `α` is
`0`. -/
theorem linM_coeff_zero_ne_zero (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    (linM α).coeff 0 ≠ 0 := by
  obtain ⟨b, hb0, hb⟩ := linM_spec
  have h1 : ((linM α).coeff 0 : ℚ) = (b : ℚ) * (minpoly ℚ α).coeff 0 := hb 0
  intro h0
  have h2 : (b : ℚ) * (minpoly ℚ α).coeff 0 = 0 := by
    rw [← h1, h0]
    simp
  have hm0 : (minpoly ℚ α).coeff 0 = 0 := by
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    exact (mul_eq_zero.mp h2).resolve_left hbq
  rw [← X_dvd_iff] at hm0
  obtain ⟨s, hs⟩ := hm0
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact minpoly.ne_zero (hαint hα) hs
  have hsa : aeval α s = 0 := by
    have h := minpoly.aeval ℚ α
    rw [hs] at h
    simp only [map_mul, aeval_X] at h
    exact (mul_eq_zero.mp h).resolve_left hα0
  have hdvd : minpoly ℚ α ∣ s := minpoly.dvd (A := ℚ) (x := α) hsa
  have hdeg : (minpoly ℚ α).natDegree ≤ s.natDegree := natDegree_le_of_dvd hdvd hs0
  have hdeg2 : s.natDegree < (minpoly ℚ α).natDegree := by
    have h3 : (minpoly ℚ α).natDegree = s.natDegree + 1 := by
      rw [hs, natDegree_mul X_ne_zero hs0, natDegree_X, add_comm]
    omega
  omega

/-- The roots of `M` in `ℂ` number exactly `d`. -/
theorem linM_card_roots :
    Multiset.card ((linM α).map (Int.castRingHom ℂ)).roots = linD α := by
  obtain ⟨b, hb0, hb⟩ := linM_spec
  have hmap : (linM α).map (Int.castRingHom ℂ)
      = C (b : ℂ) * (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
    apply Polynomial.ext
    intro i
    rw [coeff_map, coeff_C_mul, coeff_map]
    have hbi := hb i
    have hcast : ((linM α).coeff i : ℂ) = (b : ℂ) * ((minpoly ℚ α).coeff i : ℂ) := by
      have h := congrArg (fun q : ℚ => (q : ℂ)) hbi
      simpa using h
    exact hcast
  rw [hmap]
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
  rw [roots_C_mul _ hbC]
  exact (natDegree_eq_card_roots (IsAlgClosed.splits_codomain _)).symm

/-- The monic integer polynomial killing `ℓα`:
`X^d + Σ_{j<d} (M.coeff j · ℓ^{d-1-j}) X^j`. -/
noncomputable def linP (α : ℂ) : ℤ[X] :=
  X ^ (linD α) + ∑ j ∈ Finset.range (linD α),
    C ((linM α).coeff j * (linL α) ^ ((linD α) - 1 - j)) * X ^ j

/-- `ℓ • α` is an algebraic integer: `linP` is monic and
its value at `ℓα` is `ℓ^{d-1} · M(α) = 0`. -/
theorem linL_mul_isIntegral (hα : IsAlgebraic ℚ α) :
    IsIntegral ℤ ((linL α : ℂ) * α) := by
  have hd : 0 < linD α := linD_pos hα
  have hℓc : (linM α).coeff (linD α) = linL α := by
    rw [linL, leadingCoeff, linM_natDegree hα]
  -- the lower-degree part `q` of `linP`
  have hq : (∑ j ∈ Finset.range (linD α),
      C ((linM α).coeff j * (linL α) ^ ((linD α) - 1 - j)) * X ^ j).natDegree
      ≤ (linD α) - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [coeff_C_mul_X_pow, if_neg (by omega : ¬ m = j)]
  have hq' : (∑ j ∈ Finset.range (linD α),
      C ((linM α).coeff j * (linL α) ^ ((linD α) - 1 - j)) * X ^ j).natDegree
      < linD α := by omega
  have hlt : (∑ j ∈ Finset.range (linD α),
      C ((linM α).coeff j * (linL α) ^ ((linD α) - 1 - j)) * X ^ j).natDegree
      < ((X : ℤ[X]) ^ (linD α)).natDegree := by
    rw [natDegree_X_pow]
    exact hq'
  have hqd : (∑ j ∈ Finset.range (linD α),
      C ((linM α).coeff j * (linL α) ^ ((linD α) - 1 - j)) * X ^ j).coeff
        (linD α) = 0 := by
    rw [finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    rw [coeff_C_mul_X_pow]
    simp only [Finset.mem_range] at hj
    rw [if_neg (by omega : ¬ (linD α) = j)]
  have hcoeffd : (linP α).coeff (linD α) = 1 := by
    rw [linP, coeff_add, coeff_X_pow, if_pos rfl, hqd]
    simp
  have hPd : (linP α).natDegree = linD α := by
    rw [linP, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  refine ⟨linP α, ?_, ?_⟩
  · -- `linP` is monic
    show (linP α).coeff (linP α).natDegree = 1
    rw [hPd, linP, coeff_add, coeff_X_pow, if_pos rfl, hqd]
    simp
  · -- `aeval (ℓα) (linP α) = 0`: the sum is `ℓ^{d-1} • M(α)`
    have hsum' : (∑ i ∈ Finset.range (linD α + 1),
        ((linM α).coeff i : ℂ) * α ^ i) = 0 := by
      have h := linM_aeval_eq_zero (α := α)
      rw [aeval_eq_sum_range, linM_natDegree hα] at h
      simpa only [zsmul_eq_mul] using h
    have hterm : ∀ i ∈ Finset.range (linD α),
        (linP α).coeff i • ((linL α : ℂ) * α) ^ i
          = (linL α : ℂ) ^ ((linD α) - 1) * (((linM α).coeff i : ℂ) * α ^ i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hcoeff : (linP α).coeff i
          = (linM α).coeff i * (linL α) ^ ((linD α) - 1 - i) := by
        rw [linP, coeff_add, coeff_X_pow, if_neg (by omega : ¬ i = linD α),
          finset_sum_coeff]
        rw [Finset.sum_eq_single i]
        · rw [coeff_C_mul_X_pow, if_pos rfl, zero_add]
        · intro j _ hji
          rw [coeff_C_mul_X_pow, if_neg (by omega : ¬ i = j)]
        · intro hi'
          exact absurd hi' (by simp [Finset.mem_range, hi])
      have hpow : (linL α : ℂ) ^ ((linD α) - 1 - i) * (linL α : ℂ) ^ i
          = (linL α : ℂ) ^ ((linD α) - 1) := by
        rw [← pow_add, show (linD α) - 1 - i + i = (linD α) - 1 by omega]
      rw [zsmul_eq_mul, hcoeff]
      push_cast
      rw [mul_pow]
      linear_combination (↑((linM α).coeff i) * α ^ i) * hpow
    have htop : (linP α).coeff (linD α) • ((linL α : ℂ) * α) ^ (linD α)
        = (linL α : ℂ) ^ ((linD α) - 1)
          * (((linM α).coeff (linD α) : ℂ) * α ^ (linD α)) := by
      have hℓc' : ((linM α).coeff (linD α) : ℂ) = (linL α : ℂ) := by
        exact_mod_cast hℓc
      have hpowd : (linL α : ℂ) ^ (linD α)
          = (linL α : ℂ) ^ ((linD α) - 1) * (linL α : ℂ) := by
        conv_lhs => rw [show (linD α) = ((linD α) - 1) + 1 by omega]
        rw [pow_succ]
      rw [hcoeffd, one_zsmul, mul_pow, hℓc', hpowd]
      ring
    show aeval ((linL α : ℂ) * α) (linP α) = 0
    rw [aeval_eq_sum_range, hPd, Finset.sum_range_succ]
    rw [show (∑ i ∈ Finset.range (linD α), (linP α).coeff i
          • ((linL α : ℂ) * α) ^ i)
        = (linL α : ℂ) ^ ((linD α) - 1)
          * ∑ i ∈ Finset.range (linD α), ((linM α).coeff i : ℂ) * α ^ i from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hterm]
    rw [htop, ← mul_add, ← Finset.sum_range_succ, hsum']
    simp

end

end Lindemann
