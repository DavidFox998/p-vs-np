import Mathlib
import LindemannSymPsi

open Polynomial

set_option synthInstance.maxHeartbeats 400000

/-!
# Stage 2, File S-3 — `LindemannSymInteger.lean`

The integer package over the support `S` for the
symmetrized Lindemann route (re-scope plan
`STAGE2C-RESCOPE-PLAN.md`, David's decision
2026-12-09, Option A).

Contents, in order:

* §K: the field `K = linK α`, the splitting field of
  `minpoly ℚ α` inside `ℂ`, proved Galois over `ℚ`,
  and the R1 lemma: an element of `K` fixed by every
  `ℚ`-embedding `K →ₐ[ℚ] ℂ` is rational
  (`exists_rat_of_forall_embed_fixed`). This was the
  R1 verification, passed via Route A on 2026-12-09
  (see `STAGE2-PROGRESS.md`).
* §data: the `ℓ`-scaled auxiliary polynomial
  `linAuxL` and its transported S-2 facts.
* §integrality: the coefficient engine and the
  integrality of the aux values `linAuxVal`.
* §congruence: `linAuxVal γ₀ ≡ -δ(γ₀) · ℓ^{D'} ·
  ∏ (γ₀ - γ)^p (mod p)`.
* §conjugation: embeddings permute `S`, preserve
  `δ`, and conjugate the aux values.
* §norm: the norm `N = ∏_{γ₀ ∈ S} linAuxVal γ₀` is
  a nonzero-mod-`p` integer: `N ∈ ℤ` and
  `N ≡ (-1)^{|S|} (∏ δ) ℓ^{(p-1)|S|} D₁ (mod p)`
  with `D₁ = ∏∏ ℓ(γ₀ - γ) ∈ ℤ`, `D₁ ≠ 0`.

Working tree only.
-/

namespace Lindemann

/-! ## §K — the splitting field and the R1 lemma -/

/-- The field `K`: the splitting field of `minpoly ℚ α`
inside `ℂ`, as the adjoin of its root set. -/
noncomputable def linK (α : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((minpoly ℚ α).rootSet ℂ)

theorem linK_finiteDimensional (α : ℂ) (hα : IsAlgebraic ℚ α) :
    FiniteDimensional ℚ (linK α) := by
  have hαint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  rw [Polynomial.mem_rootSet] at hx
  exact ⟨minpoly ℚ α, minpoly.monic hαint, hx.2⟩

theorem linK_normal (α : ℂ) : Normal ℚ (linK α) := by
  haveI : IsSplittingField ℚ (linK α) (minpoly ℚ α) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)
  exact Normal.of_isSplittingField (minpoly ℚ α)

theorem linK_isGalois (α : ℂ) (hα : IsAlgebraic ℚ α) : IsGalois ℚ (linK α) := by
  haveI := linK_finiteDimensional α hα
  haveI := linK_normal α
  rw [isGalois_iff]
  constructor
  · haveI : Algebra.IsIntegral ℚ (linK α) := Algebra.IsIntegral.of_finite ℚ _
    infer_instance
  · infer_instance

/-- The fixing subgroup of the bottom field is the
whole Galois group: automorphisms fix the base field
pointwise. -/
theorem fixingSubgroup_bot (K : Type*) [Field K] [Algebra ℚ K] :
    IntermediateField.fixingSubgroup (⊥ : IntermediateField ℚ K) = ⊤ := by
  apply top_unique
  intro σ _
  intro y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 y.2
  rw [← hq]
  exact AlgEquiv.commutes σ q

/-- **R1 (Route A).** An element of `K = linK α` fixed
by every `ℚ`-embedding `K →ₐ[ℚ] ℂ` is rational. -/
theorem exists_rat_of_forall_embed_fixed (α : ℂ) (hα : IsAlgebraic ℚ α)
    {x : ℂ} (hx : x ∈ linK α)
    (hfix : ∀ τ : (linK α) →ₐ[ℚ] ℂ, τ ⟨x, hx⟩ = x) :
    ∃ q : ℚ, (q : ℂ) = x := by
  haveI := linK_finiteDimensional α hα
  haveI := linK_isGalois α hα
  have hmem : (⟨x, hx⟩ : linK α) ∈ IntermediateField.fixedField
      (⊤ : Subgroup ((linK α) ≃ₐ[ℚ] (linK α))) := by
    intro g
    have h := hfix ((IntermediateField.val (linK α)).comp (g.1).toAlgHom)
    have h2 : g • ⟨x, hx⟩ = g.1 ⟨x, hx⟩ := rfl
    apply Subtype.ext
    rw [h2]
    exact h
  have hff : IntermediateField.fixedField
      (⊤ : Subgroup ((linK α) ≃ₐ[ℚ] (linK α))) = ⊥ := by
    have h1 : IntermediateField.fixingSubgroup
        (⊥ : IntermediateField ℚ (linK α)) = ⊤ := fixingSubgroup_bot _
    rw [← h1]
    exact IsGalois.fixedField_fixingSubgroup
      (K := (⊥ : IntermediateField ℚ (linK α)))
  rw [hff] at hmem
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hmem
  refine ⟨q, ?_⟩
  have h2 := congrArg (fun y : linK α => (y : ℂ)) hq
  simpa using h2

/-- Every embedding maps `K` into itself (proved by
adjoin induction; the conjugation section uses it). -/
theorem linK_map_le (α : ℂ) (hα : IsAlgebraic ℚ α) (τ : (linK α) →ₐ[ℚ] ℂ)
    (y : linK α) : τ y ∈ linK α := by
  have hαint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
  have hne : minpoly ℚ α ≠ 0 := minpoly.ne_zero hαint
  have hy : (y : ℂ) ∈ IntermediateField.adjoin ℚ ((minpoly ℚ α).rootSet ℂ) := y.2
  have key := IntermediateField.adjoin_induction
    (p := fun z => z ∈ linK α ∧ ∀ hz : z ∈ linK α, τ ⟨z, hz⟩ ∈ linK α) hy
    (mem := by
      intro z hzroot
      refine ⟨IntermediateField.subset_adjoin ℚ _ hzroot, fun hz => ?_⟩
      have hzroot' : (aeval z) (minpoly ℚ α) = 0 :=
        (Polynomial.mem_rootSet.1 hzroot).2
      have hroot : τ ⟨z, hz⟩ ∈ (minpoly ℚ α).rootSet ℂ := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hne, ?_⟩
        have h1 : (aeval (⟨z, hz⟩ : linK α) (minpoly ℚ α)) = 0 := by
          apply Subtype.ext
          have h3 : ((aeval (⟨z, hz⟩ : linK α) (minpoly ℚ α) : linK α) : ℂ)
              = aeval z (minpoly ℚ α) :=
            (Polynomial.aeval_algHom_apply (IntermediateField.val (linK α))
              (⟨z, hz⟩ : linK α) (minpoly ℚ α)).symm
          rw [h3]
          exact hzroot'
        have h4 : (aeval (τ ⟨z, hz⟩)) (minpoly ℚ α)
            = τ ((aeval ⟨z, hz⟩) (minpoly ℚ α)) :=
          Polynomial.aeval_algHom_apply τ (⟨z, hz⟩ : linK α) (minpoly ℚ α)
        rw [h4, h1, map_zero]
      exact IntermediateField.subset_adjoin ℚ _ hroot)
    (algebraMap := by
      intro q
      refine ⟨IntermediateField.algebraMap_mem _ q, fun hz => ?_⟩
      have heq : (⟨algebraMap ℚ ℂ q, hz⟩ : linK α) = algebraMap ℚ (linK α) q := by
        apply Subtype.ext
        exact (IntermediateField.coe_algebraMap_apply (linK α) q).symm
      rw [heq, AlgHom.commutes]
      exact IntermediateField.algebraMap_mem _ q)
    (add := by
      intro z w ihz ihw
      refine ⟨add_mem ihz.1 ihw.1, fun hz => ?_⟩
      have heq : (⟨z + w, hz⟩ : linK α) = ⟨z, ihz.1⟩ + ⟨w, ihw.1⟩ := rfl
      rw [heq, map_add]
      exact add_mem (ihz.2 _) (ihw.2 _))
    (neg := by
      intro z ihz
      refine ⟨neg_mem ihz.1, fun hz => ?_⟩
      have heq : (⟨-z, hz⟩ : linK α) = -⟨z, ihz.1⟩ := rfl
      rw [heq, map_neg]
      exact neg_mem (ihz.2 _))
    (inv := by
      intro z ihz
      refine ⟨inv_mem ihz.1, fun hz => ?_⟩
      have heq : (⟨z⁻¹, hz⟩ : linK α) = (⟨z, ihz.1⟩)⁻¹ := rfl
      rw [heq, map_inv₀]
      exact inv_mem (ihz.2 _))
    (mul := by
      intro z w ihz ihw
      refine ⟨mul_mem ihz.1 ihw.1, fun hz => ?_⟩
      have heq : (⟨z * w, hz⟩ : linK α) = ⟨z, ihz.1⟩ * ⟨w, ihw.1⟩ := rfl
      rw [heq, map_mul]
      exact mul_mem (ihz.2 _) (ihw.2 _))
  exact key.2 y.2

theorem self_mem_linK (α : ℂ) (hα : IsAlgebraic ℚ α) : α ∈ linK α := by
  have hαint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
  apply IntermediateField.subset_adjoin ℚ _
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero hαint, minpoly.aeval ℚ α⟩

/-! ## §data — roots and exponents inside `K`; the
`ℓ`-scaled auxiliary polynomial -/

/-- Roots of `M` are roots of the minimal polynomial:
the coefficient-wise spec (`linM_spec`) identifies the
two evaluations up to the nonzero scalar `b`. -/
theorem aeval_eq_zero_of_mem_linRoots (α : ℂ) (hα : IsAlgebraic ℚ α)
    {z : ℂ} (hz : z ∈ linRoots α) : aeval z (minpoly ℚ α) = 0 := by
  have hαint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
  obtain ⟨b, hb0, hb⟩ := linM_spec (α := α)
  have hMp : ((linM α).map (Int.castRingHom ℂ)) ≠ 0 := by
    intro h0
    have hd := linM_map_natDegree hα
    rw [h0, natDegree_zero] at hd
    have hpos := linD_pos hα
    omega
  have hroot : ((linM α).map (Int.castRingHom ℂ)).eval z = 0 := by
    have hz2 : z ∈ ((linM α).map (Int.castRingHom ℂ)).roots := by
      rwa [mem_linRoots] at hz
    exact (Polynomial.mem_roots hMp).1 hz2
  have hcoeff : ∀ i : ℕ, ((linM α).coeff i : ℂ)
      = (b : ℂ) * algebraMap ℚ ℂ ((minpoly ℚ α).coeff i) := by
    intro i
    have h3 := congrArg (algebraMap ℚ ℂ) (hb i)
    rwa [map_mul, map_intCast] at h3
  have hsum : ((linM α).map (Int.castRingHom ℂ)).eval z
      = (b : ℂ) * aeval z (minpoly ℚ α) := by
    have h1 : ((linM α).map (Int.castRingHom ℂ)).natDegree < linD α + 1 := by
      rw [linM_map_natDegree hα]; exact Nat.lt_succ_self _
    have h2 : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).natDegree
        < linD α + 1 :=
      lt_of_le_of_lt (natDegree_map_le _ _) (Nat.lt_succ_self _)
    rw [aeval_def, eval₂_eq_eval_map,
      Polynomial.eval_eq_sum_range' h1,
      Polynomial.eval_eq_sum_range' h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_map, eq_intCast, hcoeff, coeff_map]
    ring
  rw [hroot] at hsum
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
  exact (mul_eq_zero.1 hsum.symm).resolve_left hbC

/-- Every root of `M` lies in `K`. -/
theorem mem_linK_of_mem_linRoots (α : ℂ) (hα : IsAlgebraic ℚ α)
    {z : ℂ} (hz : z ∈ linRoots α) : z ∈ linK α := by
  apply IntermediateField.subset_adjoin ℚ _
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp hα),
    aeval_eq_zero_of_mem_linRoots α hα hz⟩

/-- Every exponent in the support lies in `K`. -/
theorem mem_linK_of_mem_support (α β : ℂ) (hα : IsAlgebraic ℚ α)
    {γ : ℂ} (hγ : γ ∈ linSupport α β) : γ ∈ linK α := by
  obtain ⟨-, κ, hκ⟩ := (mem_linSupport α β).1 hγ
  rw [← hκ]
  unfold linGamma
  apply sum_mem
  intro z _
  rw [nsmul_eq_mul]
  apply mul_mem
  · have h1 : ((κ z : ℕ) : ℂ) = algebraMap ℚ ℂ ((κ z : ℕ) : ℚ) := by
      rw [← Rat.cast_natCast]
      rfl
    rw [h1]
    exact IntermediateField.algebraMap_mem _ _
  · exact mem_linK_of_mem_linRoots α hα z.2

/-- The scaled factor identity:
`ℓX - ℓγ = ℓ • (X - γ)` in `C`-form. -/
theorem C_mul_X_sub_C_mul (L γ : ℂ) :
    C L * X - C (L * γ) = C L * (X - C γ) := by
  rw [map_mul, ← mul_sub]

/-- The `ℓ`-scaled auxiliary polynomial: the S-2
auxiliary with every factor `X - γ` replaced by
`ℓX - ℓγ`. Its coefficients are integral after the
`ℓ^k` normalization (the §integrality engine). -/
noncomputable def linAuxL (α β : ℂ) (p : ℕ) (γ₀ : ℂ) : ℂ[X] :=
  (C (linL α : ℂ) * X - C ((linL α : ℂ) * γ₀)) ^ (p - 1)
    * ∏ γ ∈ (linSupport α β).erase γ₀,
      (C (linL α : ℂ) * X - C ((linL α : ℂ) * γ)) ^ p

/-- `linAuxL` is the scalar `ℓ^{D'}` times the S-2
auxiliary, where `D' = (p - 1) + |S ∖ {γ₀}| · p`. -/
theorem linAuxL_eq (α β : ℂ) (p : ℕ) (γ₀ : ℂ) :
    linAuxL α β p γ₀
      = C ((linL α : ℂ) ^ ((p - 1) + ((linSupport α β).erase γ₀).card * p))
        * linAux α β p γ₀ := by
  have hprod : ∏ γ ∈ (linSupport α β).erase γ₀,
        (C (linL α : ℂ) * X - C ((linL α : ℂ) * γ)) ^ p
      = ∏ γ ∈ (linSupport α β).erase γ₀,
        (C (linL α : ℂ) * (X - C γ)) ^ p :=
    Finset.prod_congr rfl fun γ _ => by rw [C_mul_X_sub_C_mul]
  unfold linAuxL linAux
  rw [C_mul_X_sub_C_mul, hprod]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul', map_pow,
    pow_add]
  ring

/-- Iterated derivative of a constant multiple. -/
theorem iterate_derivative_C_mul (c : ℂ) (g : ℂ[X]) (j : ℕ) :
    derivative^[j] (C c * g) = C c * derivative^[j] g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply' (f := derivative) (n := j)
        (x := C c * g),
      Function.iterate_succ_apply' (f := derivative) (n := j) (x := g),
      ih, derivative_mul, derivative_C, zero_mul, zero_add]

theorem linAuxL_derivative_eval_eq_zero_self (α β : ℂ) (p : ℕ) (γ₀ : ℂ)
    {j : ℕ} (hj : j < p - 1) :
    (derivative^[j] (linAuxL α β p γ₀)).eval γ₀ = 0 := by
  rw [linAuxL_eq, iterate_derivative_C_mul, eval_mul,
    linAux_derivative_eval_eq_zero_self α β p γ₀ j hj, mul_zero]

theorem linAuxL_derivative_eval_eq_zero_of_ne (α β : ℂ) (p : ℕ)
    {γ₀ γ : ℂ} (hγ : γ ∈ linSupport α β) (hγ₀ : γ ≠ γ₀) {j : ℕ}
    (hj : j < p) :
    (derivative^[j] (linAuxL α β p γ₀)).eval γ = 0 := by
  rw [linAuxL_eq, iterate_derivative_C_mul, eval_mul,
    linAux_derivative_eval_eq_zero_of_ne α β p γ₀ γ hγ hγ₀ j hj, mul_zero]

/-- The residue value of the scaled auxiliary at
`γ₀`: `ℓ^{D'} · (p-1)! · ∏_{γ ≠ γ₀} (γ₀ - γ)^p`. -/
theorem linAuxL_iterate_derivative_eval_self (α β : ℂ) (p : ℕ)
    (hp : 1 ≤ p) (γ₀ : ℂ) :
    (derivative^[p - 1] (linAuxL α β p γ₀)).eval γ₀
      = ((linL α : ℂ) ^ ((p - 1) + ((linSupport α β).erase γ₀).card * p)
          * ((Nat.factorial (p - 1) : ℕ) : ℂ))
        * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p := by
  rw [linAuxL_eq, iterate_derivative_C_mul, eval_mul, eval_C,
    linAux_iterate_derivative_eval_self α β p γ₀ hp, mul_assoc]

/-! ## §integrality — the coefficient engine -/

theorem isIntegral_intCastC (z : ℤ) : IsIntegral ℤ (z : ℂ) := by
  rw [← eq_intCast (algebraMap ℤ ℂ) z]; exact isIntegral_algebraMap

theorem isIntegral_natCastC (k : ℕ) : IsIntegral ℤ (k : ℂ) := by
  rw [← Int.cast_natCast, ← eq_intCast (algebraMap ℤ ℂ) (k : ℤ)]
  exact isIntegral_algebraMap

/-- The coefficient condition `(E1)` is closed under
multiplication. -/
theorem coeffCond_mul (α : ℂ) {g h : ℂ[X]}
    (hg : ∀ k, ∃ c, IsIntegral ℤ c ∧ g.coeff k = (linL α : ℂ) ^ k * c)
    (hh : ∀ k, ∃ c, IsIntegral ℤ c ∧ h.coeff k = (linL α : ℂ) ^ k * c) :
    ∀ k, ∃ c, IsIntegral ℤ c ∧ (g * h).coeff k
      = (linL α : ℂ) ^ k * c := by
  choose cg hcg using hg
  choose ch hch using hh
  intro k
  refine ⟨∑ x ∈ Finset.antidiagonal k, cg x.1 * ch x.2, ?_, ?_⟩
  · apply IsIntegral.sum
    intro x _
    exact (hcg x.1).1.mul (hch x.2).1
  · rw [coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hpow : (linL α : ℂ) ^ x.1 * (linL α : ℂ) ^ x.2
        = (linL α : ℂ) ^ k := by
      rw [← pow_add, hx]
    calc g.coeff x.1 * h.coeff x.2
        = ((linL α : ℂ) ^ x.1 * (linL α : ℂ) ^ x.2)
          * (cg x.1 * ch x.2) := by
          rw [(hcg x.1).2, (hch x.2).2]; ring
      _ = (linL α : ℂ) ^ k * (cg x.1 * ch x.2) := by rw [hpow]

theorem coeffCond_one (α : ℂ) :
    ∀ k, ∃ c, IsIntegral ℤ c ∧ (1 : ℂ[X]).coeff k
      = (linL α : ℂ) ^ k * c := by
  intro k
  by_cases hk : k = 0
  · subst hk
    exact ⟨1, isIntegral_one, by simp⟩
  · exact ⟨0, isIntegral_zero, by simp [coeff_one, hk]⟩

/-- Coefficients of a scaled linear factor, computed
once and for all. -/
theorem coeff_linear_eq (L w : ℂ) (k : ℕ) :
    (C L * X - C (L * w)).coeff k
      = (if k = 1 then L else 0) - (if k = 0 then L * w else 0) := by
  rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
  by_cases h1 : k = 1
  · subst h1; norm_num
  · by_cases h0 : k = 0
    · subst h0; norm_num
    · rw [if_neg h1, if_neg h0, if_neg (Ne.symm h1)]
      simp

/-- `(E1)` for one scaled linear factor `ℓX - ℓw`. -/
theorem coeffCond_linear (α : ℂ) (w : ℂ)
    (hw : IsIntegral ℤ ((linL α : ℂ) * w)) :
    ∀ k, ∃ c, IsIntegral ℤ c ∧
      (C (linL α : ℂ) * X - C ((linL α : ℂ) * w)).coeff k
        = (linL α : ℂ) ^ k * c := by
  intro k
  rw [coeff_linear_eq]
  rcases k with _ | _ | k
  · exact ⟨-((linL α : ℂ) * w), hw.neg, by simp⟩
  · exact ⟨1, isIntegral_one, by simp⟩
  · exact ⟨0, isIntegral_zero, by
      rw [if_neg (by omega : ¬((k + 2 : ℕ) = 1)),
        if_neg (by omega : ¬((k + 2 : ℕ) = 0))]
      simp⟩

theorem coeffCond_pow (α : ℂ) (w : ℂ)
    (hw : IsIntegral ℤ ((linL α : ℂ) * w)) (e : ℕ) :
    ∀ k, ∃ c, IsIntegral ℤ c ∧
      ((C (linL α : ℂ) * X - C ((linL α : ℂ) * w)) ^ e).coeff k
        = (linL α : ℂ) ^ k * c := by
  induction e with
  | zero => simpa using coeffCond_one α
  | succ e ih =>
    rw [pow_succ]
    exact coeffCond_mul α ih (coeffCond_linear α w hw)

/-- **(E1).** Every coefficient of an `ℓ`-product
`∏_{w ∈ s} (ℓX - ℓw)^{e w}` with all `ℓw` integral is
`ℓ^k` times an integral element. -/
theorem coeffCond_prod (α : ℂ) (s : Finset ℂ) (e : ℂ → ℕ)
    (hw : ∀ w ∈ s, IsIntegral ℤ ((linL α : ℂ) * w)) :
    ∀ k, ∃ c, IsIntegral ℤ c ∧
      (∏ w ∈ s, (C (linL α : ℂ) * X - C ((linL α : ℂ) * w)) ^ (e w)).coeff k
        = (linL α : ℂ) ^ k * c := by
  induction s using Finset.induction with
  | empty => simpa using coeffCond_one α
  | insert has ih =>
    rename_i a s
    rw [Finset.prod_insert has]
    apply coeffCond_mul α
    · exact coeffCond_pow α a (hw a (Finset.mem_insert_self a s)) (e a)
    · exact ih (fun w hw' => hw w (Finset.mem_insert_of_mem hw'))

/-- The scaled auxiliary in product-over-`S` form
(for `γ₀ ∈ S`). -/
theorem linAuxL_eq_prod (α β : ℂ) (p : ℕ) {γ₀ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) :
    linAuxL α β p γ₀
      = ∏ w ∈ linSupport α β,
        (C (linL α : ℂ) * X - C ((linL α : ℂ) * w))
          ^ (if w = γ₀ then p - 1 else p) := by
  unfold linAuxL
  rw [← Finset.mul_prod_erase (linSupport α β)
    (fun w => (C (linL α : ℂ) * X - C ((linL α : ℂ) * w))
      ^ (if w = γ₀ then p - 1 else p)) hγ₀]
  congr 1
  · rw [if_pos rfl]
  · apply Finset.prod_congr rfl
    intro w hw
    rw [if_neg (Finset.mem_erase.1 hw).1]

/-- The coefficient formula for iterated derivatives:
`(g^{(m)}).coeff n = (n+m)_(m) · g.coeff (n+m)`,
with `(_)_` the descending factorial. -/
theorem coeff_iterate_derivative (g : ℂ[X]) (m n : ℕ) :
    (derivative^[m] g).coeff n
      = ((n + m).descFactorial m : ℂ) * g.coeff (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hnm : n + (m + 1) = n + m + 1 := by omega
    have hnm2 : n + 1 + m = n + m + 1 := by omega
    have hsub : n + m + 1 - m = n + 1 := by omega
    rw [Function.iterate_succ_apply' (f := derivative) (n := m) (x := g),
      coeff_derivative, ih, hnm, hnm2, Nat.descFactorial_succ, hsub]
    push_cast
    ring

/-- **(E2').** For `g` satisfying `(E1)` and `ℓγ`
integral, `g^{(m)}(γ) = m! · (integral)`. -/
theorem exists_isIntegral_derivative_eval (α : ℂ) (g : ℂ[X])
    (hg : ∀ k, ∃ c, IsIntegral ℤ c ∧ g.coeff k = (linL α : ℂ) ^ k * c)
    (γ : ℂ) (hγ : IsIntegral ℤ ((linL α : ℂ) * γ)) (m : ℕ) :
    ∃ c, IsIntegral ℤ c ∧ (derivative^[m] g).eval γ
      = (Nat.factorial m : ℂ) * c := by
  choose cg hcg using hg
  have hbound : (derivative^[m] g).natDegree < g.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_iterate_derivative_le_C g m)
      (Nat.lt_succ_self _)
  refine ⟨∑ n ∈ Finset.range (g.natDegree + 1),
      ((n + m).choose m : ℂ) * cg (n + m) * (linL α : ℂ) ^ m
        * ((linL α : ℂ) * γ) ^ n, ?_, ?_⟩
  · apply IsIntegral.sum
    intro n _
    exact ((isIntegral_natCastC _).mul (hcg (n + m)).1).mul
      ((isIntegral_intCastC _).pow m) |>.mul (hγ.pow n)
  · rw [eval_eq_sum_range' hbound, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [coeff_iterate_derivative, (hcg (n + m)).2]
    have hdesc : ((n + m).descFactorial m : ℂ)
        = (Nat.factorial m : ℂ) * ((n + m).choose m : ℂ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    have hpow : (linL α : ℂ) ^ (n + m) * γ ^ n
        = (linL α : ℂ) ^ m * ((linL α : ℂ) * γ) ^ n := by
      rw [pow_add, mul_pow]; ring
    rw [hdesc]
    have htmp : ((Nat.factorial m : ℂ) * ((n + m).choose m : ℂ))
        * ((linL α : ℂ) ^ (n + m) * cg (n + m)) * γ ^ n
        = (Nat.factorial m : ℂ) * (((n + m).choose m : ℂ) * cg (n + m)
          * ((linL α : ℂ) ^ (n + m) * γ ^ n)) := by ring
    rw [htmp, hpow]; ring

/-- The divided `F`-value `(linFC fL)(γ) / (p-1)!` is
integral, for `γ₀, γ ∈ S`. -/
theorem linFC_eval_div_integral (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (_hβ : IsAlgebraic ℚ β) (p : ℕ) (hp : 1 ≤ p) {γ₀ γ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) (hγ : γ ∈ linSupport α β) :
    IsIntegral ℤ ((linFC (linAuxL α β p γ₀)).eval γ
      / (Nat.factorial (p - 1) : ℂ)) := by
  have hcond : ∀ k, ∃ c, IsIntegral ℤ c ∧ (linAuxL α β p γ₀).coeff k
      = (linL α : ℂ) ^ k * c := by
    rw [linAuxL_eq_prod α β p hγ₀]
    apply coeffCond_prod α _ _
    intro w hw
    exact linL_mul_isIntegral_of_mem_support α β hα hw
  have hterm : ∀ j : ℕ, IsIntegral ℤ
      ((derivative^[j] (linAuxL α β p γ₀)).eval γ
        / (Nat.factorial (p - 1) : ℂ)) := by
    intro j
    by_cases hcase : (γ = γ₀ ∧ j < p - 1) ∨ (γ ≠ γ₀ ∧ j < p)
    · rcases hcase with ⟨hγγ, hj⟩ | ⟨hne, hj⟩
      · rw [hγγ, linAuxL_derivative_eval_eq_zero_self α β p γ₀ hj,
          zero_div]
        exact isIntegral_zero
      · rw [linAuxL_derivative_eval_eq_zero_of_ne α β p hγ hne hj,
          zero_div]
        exact isIntegral_zero
    · push_neg at hcase
      have hjp : p - 1 ≤ j := by
        by_cases hγγ : γ = γ₀
        · have := hcase.1 hγγ; omega
        · have := hcase.2 hγγ; omega
      obtain ⟨c, hc, hcA⟩ := exists_isIntegral_derivative_eval α
        (linAuxL α β p γ₀) hcond γ
        (linL_mul_isIntegral_of_mem_support α β hα hγ) j
      have hdiv : (Nat.factorial j : ℂ)
          = ((Nat.factorial j / Nat.factorial (p - 1) : ℕ) : ℂ)
            * (Nat.factorial (p - 1) : ℂ) := by
        have h := (Nat.div_mul_cancel
          (Nat.factorial_dvd_factorial hjp)).symm
        exact_mod_cast h
      have hF : (Nat.factorial (p - 1) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hterm : (derivative^[j] (linAuxL α β p γ₀)).eval γ
            / (Nat.factorial (p - 1) : ℂ)
          = ((Nat.factorial j / Nat.factorial (p - 1) : ℕ) : ℂ) * c := by
        rw [hcA, hdiv]
        field_simp [hF]
        ring
      rw [hterm]
      exact (isIntegral_natCastC _).mul hc
  unfold linFC
  rw [eval_finset_sum, Finset.sum_div]
  apply IsIntegral.sum
  intro j _
  exact hterm j

/-- The auxiliary value
`Ã(γ₀) = -Σ_{γ ∈ S} δ(γ) · F_{fL(γ₀)}(γ) / (p-1)!`. -/
noncomputable def linAuxVal (α β : ℂ) (p : ℕ) (γ₀ : ℂ) : ℂ :=
  -∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ)
    * ((linFC (linAuxL α β p γ₀)).eval γ / (Nat.factorial (p - 1) : ℂ))

/-- `Ã(γ₀)` is an algebraic integer (for `γ₀ ∈ S`). -/
theorem linAuxVal_integral (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (p : ℕ) (hp : 1 ≤ p) {γ₀ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) :
    IsIntegral ℤ (linAuxVal α β p γ₀) := by
  unfold linAuxVal
  apply IsIntegral.neg
  apply IsIntegral.sum
  intro γ hγ
  exact (isIntegral_intCastC _).mul
    (linFC_eval_div_integral α β hα hβ p hp hγ₀ hγ)

/-! ## §integrality in `K` — coefficients of `fL`
lie in `linK α` -/

theorem linL_mem_linK (α : ℂ) : (linL α : ℂ) ∈ linK α := by
  have hL : (linL α : ℂ) = algebraMap ℚ ℂ ((linL α : ℤ) : ℚ) :=
    (map_intCast (algebraMap ℚ ℂ) (linL α)).symm
  rw [hL]
  exact IntermediateField.algebraMap_mem _ _

theorem natCast_mem_linK (α : ℂ) (k : ℕ) : (k : ℂ) ∈ linK α := by
  have h1 : (k : ℂ) = algebraMap ℚ ℂ (k : ℚ) :=
    (map_natCast (algebraMap ℚ ℂ) k).symm
  rw [h1]
  exact IntermediateField.algebraMap_mem _ _

theorem intCast_mem_linK (α : ℂ) (z : ℤ) : (z : ℂ) ∈ linK α := by
  have h1 : (z : ℂ) = algebraMap ℚ ℂ (z : ℚ) :=
    (map_intCast (algebraMap ℚ ℂ) z).symm
  rw [h1]
  exact IntermediateField.algebraMap_mem _ _

theorem coeff_mem_linK_one (α : ℂ) (k : ℕ) :
    (1 : ℂ[X]).coeff k ∈ linK α := by
  have h1 : (1 : ℂ[X]).coeff k = if k = 0 then 1 else 0 := coeff_one
  rw [h1]
  split_ifs with hk
  · exact one_mem _
  · exact zero_mem _

theorem coeff_mem_linK_linear (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (w : ℂ) (hw : w ∈ linSupport α β) (k : ℕ) :
    (C (linL α : ℂ) * X - C ((linL α : ℂ) * w)).coeff k ∈ linK α := by
  have hLK : (linL α : ℂ) ∈ linK α := linL_mem_linK α
  have hwK : w ∈ linK α := mem_linK_of_mem_support α β hα hw
  have hLwK : (linL α : ℂ) * w ∈ linK α := mul_mem hLK hwK
  rw [coeff_linear_eq]
  rcases k with _ | _ | k
  · have h1 : (if (0 : ℕ) = 1 then (linL α : ℂ) else 0)
        - (if (0 : ℕ) = 0 then (linL α : ℂ) * w else 0)
        = -((linL α : ℂ) * w) := by
      rw [if_neg (by norm_num), if_pos rfl, zero_sub]
    rw [h1]; exact neg_mem hLwK
  · have h1 : (if (1 : ℕ) = 1 then (linL α : ℂ) else 0)
        - (if (1 : ℕ) = 0 then (linL α : ℂ) * w else 0)
        = (linL α : ℂ) := by
      rw [if_pos rfl, if_neg (by norm_num), sub_zero]
    rw [h1]; exact hLK
  · have h1 : (if (k + 2 : ℕ) = 1 then (linL α : ℂ) else 0)
        - (if (k + 2 : ℕ) = 0 then (linL α : ℂ) * w else 0)
        = 0 := by
      rw [if_neg (by omega), if_neg (by omega), sub_zero]
    rw [h1]; exact zero_mem _

theorem coeff_mem_linK_mul (α : ℂ) {g h : ℂ[X]}
    (hg : ∀ k, g.coeff k ∈ linK α) (hh : ∀ k, h.coeff k ∈ linK α)
    (k : ℕ) :
    (g * h).coeff k ∈ linK α := by
  rw [coeff_mul]
  apply sum_mem
  intro x _
  exact mul_mem (hg x.1) (hh x.2)

theorem coeff_mem_linK_pow (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (w : ℂ) (hw : w ∈ linSupport α β) (e : ℕ) :
    ∀ k, ((C (linL α : ℂ) * X - C ((linL α : ℂ) * w)) ^ e).coeff k
      ∈ linK α := by
  induction e with
  | zero => intro k; simpa using coeff_mem_linK_one α k
  | succ e ih =>
    intro k
    rw [pow_succ]
    exact coeff_mem_linK_mul α ih
      (fun k => coeff_mem_linK_linear α β hα w hw k) k

theorem coeff_mem_linK_prod (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (s : Finset ℂ) (e : ℂ → ℕ) (hw : ∀ w ∈ s, w ∈ linSupport α β) :
    ∀ k, (∏ w ∈ s, (C (linL α : ℂ) * X - C ((linL α : ℂ) * w))
      ^ (e w)).coeff k ∈ linK α := by
  induction s using Finset.induction with
  | empty => intro k; simpa using coeff_mem_linK_one α k
  | insert has ih =>
    rename_i a s
    intro k
    rw [Finset.prod_insert has]
    exact coeff_mem_linK_mul α
      (coeff_mem_linK_pow α β hα a (hw a (Finset.mem_insert_self a s)) (e a))
      (ih (fun w hw' => hw w (Finset.mem_insert_of_mem hw'))) k

theorem eval_mem_linK (α : ℂ) (g : ℂ[X])
    (hg : ∀ k, g.coeff k ∈ linK α) (γ : ℂ) (hγ : γ ∈ linK α) :
    g.eval γ ∈ linK α := by
  rw [eval_eq_sum_range' (Nat.lt_succ_self _)]
  apply sum_mem
  intro n _
  exact mul_mem (hg n) (pow_mem hγ _)

theorem coeff_mem_linK_iterate_derivative (α : ℂ) (g : ℂ[X])
    (hg : ∀ k, g.coeff k ∈ linK α) (m n : ℕ) :
    (derivative^[m] g).coeff n ∈ linK α := by
  rw [coeff_iterate_derivative]
  exact mul_mem (natCast_mem_linK α _) (hg _)

/-- `Ã(γ₀) ∈ K` (for `γ₀ ∈ S`). -/
theorem linAuxVal_mem (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (_hβ : IsAlgebraic ℚ β) (p : ℕ) {γ₀ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) :
    linAuxVal α β p γ₀ ∈ linK α := by
  have hcondK : ∀ k, (linAuxL α β p γ₀).coeff k ∈ linK α := by
    rw [linAuxL_eq_prod α β p hγ₀]
    exact coeff_mem_linK_prod α β hα _ _ (fun w hw => hw)
  unfold linAuxVal
  apply neg_mem
  apply sum_mem
  intro γ hγ
  apply mul_mem (intCast_mem_linK α _)
  rw [div_eq_mul_inv]
  apply mul_mem
  · unfold linFC
    rw [eval_finset_sum]
    apply sum_mem
    intro j _
    exact eval_mem_linK α _
      (fun n => coeff_mem_linK_iterate_derivative α _ hcondK j n) γ
      (mem_linK_of_mem_support α β hα hγ)
  · exact inv_mem (natCast_mem_linK α _)

/-! ## §congruence — `Ã(γ₀) ≡ -δ(γ₀) · ℓ^{D'} ·
∏ (γ₀ - γ)^p (mod p)` -/

/-- For prime `p` and `p ≤ j`, `p` divides the
factorial ratio `j! / (p-1)!` in `ℕ`. -/
theorem prime_dvd_factorial_div (p : ℕ) (hp : p.Prime) (j : ℕ)
    (hj : p ≤ j) :
    p ∣ Nat.factorial j / Nat.factorial (p - 1) := by
  have hcop : Nat.Coprime p (Nat.factorial (p - 1)) := by
    have h2 := hp.two_le
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  apply hcop.dvd_of_dvd_mul_right
  rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial
    (by omega : p - 1 ≤ j))]
  exact hp.dvd_factorial.mpr hj

/-- For `j ≥ p`, the divided derivative value
`(fL^{(j)})(γ) / (p-1)!` is `p` times an algebraic
integer. -/
theorem linAuxL_derivative_eval_div_prime_mul (α β : ℂ)
    (hα : IsAlgebraic ℚ α) (p : ℕ) (hp : p.Prime) {γ₀ γ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) (hγ : γ ∈ linSupport α β)
    (j : ℕ) (hj : p ≤ j) :
    ∃ w, IsIntegral ℤ w ∧ (derivative^[j] (linAuxL α β p γ₀)).eval γ
        / (Nat.factorial (p - 1) : ℂ) = (p : ℂ) * w := by
  have hcond : ∀ k, ∃ c, IsIntegral ℤ c ∧ (linAuxL α β p γ₀).coeff k
      = (linL α : ℂ) ^ k * c := by
    rw [linAuxL_eq_prod α β p hγ₀]
    apply coeffCond_prod α _ _
    intro w hw
    exact linL_mul_isIntegral_of_mem_support α β hα hw
  obtain ⟨c, hc, hcA⟩ := exists_isIntegral_derivative_eval α
    (linAuxL α β p γ₀) hcond γ
    (linL_mul_isIntegral_of_mem_support α β hα hγ) j
  obtain ⟨t, ht⟩ := prime_dvd_factorial_div p hp j hj
  refine ⟨(t : ℂ) * c, (isIntegral_natCastC t).mul hc, ?_⟩
  have hdiv : (Nat.factorial j : ℂ)
      = ((Nat.factorial j / Nat.factorial (p - 1) : ℕ) : ℂ)
        * (Nat.factorial (p - 1) : ℂ) := by
    have h := (Nat.div_mul_cancel
      (Nat.factorial_dvd_factorial (by omega : p - 1 ≤ j))).symm
    exact_mod_cast h
  have hF : (Nat.factorial (p - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hcA, hdiv, ht]
  push_cast
  field_simp [hF]
  ring

/-- The divided `F`-value at a support point
`γ ≠ γ₀` is `p` times an algebraic integer. -/
theorem linFC_eval_div_prime_mul (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) (hp : p.Prime) {γ₀ γ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) (hγ : γ ∈ linSupport α β)
    (hne : γ ≠ γ₀) :
    ∃ w, IsIntegral ℤ w ∧ (linFC (linAuxL α β p γ₀)).eval γ
        / (Nat.factorial (p - 1) : ℂ) = (p : ℂ) * w := by
  have hju : ∀ j : ℕ, ∃ w, IsIntegral ℤ w ∧
      (derivative^[j] (linAuxL α β p γ₀)).eval γ
        / (Nat.factorial (p - 1) : ℂ) = (p : ℂ) * w := by
    intro j
    by_cases hj : j < p
    · exact ⟨0, isIntegral_zero, by
        rw [linAuxL_derivative_eval_eq_zero_of_ne α β p hγ hne hj,
          zero_div, mul_zero]⟩
    · exact linAuxL_derivative_eval_div_prime_mul α β hα p hp
        hγ₀ hγ j (by omega)
  choose w hwint hwj using hju
  refine ⟨∑ j ∈ Finset.range ((linAuxL α β p γ₀).natDegree + 1), w j,
    ?_, ?_⟩
  · apply IsIntegral.sum
    intro j _
    exact hwint j
  · have hT : (linFC (linAuxL α β p γ₀)).eval γ
          / (Nat.factorial (p - 1) : ℂ)
        = ∑ j ∈ Finset.range ((linAuxL α β p γ₀).natDegree + 1),
          (derivative^[j] (linAuxL α β p γ₀)).eval γ
            / (Nat.factorial (p - 1) : ℂ) := by
      unfold linFC
      rw [eval_finset_sum, Finset.sum_div]
    rw [hT, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hwj j)

/-- The divided `F`-value at `γ₀` itself: the
residue term plus `p` times an algebraic integer. -/
theorem linFC_eval_div_self (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) (hp : p.Prime) (hp1 : 1 ≤ p) {γ₀ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) :
    ∃ w, IsIntegral ℤ w ∧ (linFC (linAuxL α β p γ₀)).eval γ₀
        / (Nat.factorial (p - 1) : ℂ)
      = (linL α : ℂ) ^ ((p - 1) + ((linSupport α β).erase γ₀).card * p)
          * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p
        + (p : ℂ) * w := by
  have hF : (Nat.factorial (p - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hL : (linL α : ℂ) ≠ 0 := by exact_mod_cast linL_ne_zero hα
  have hju : ∀ j : ℕ, ∃ w, IsIntegral ℤ w ∧ (j = p - 1 ∨
      (derivative^[j] (linAuxL α β p γ₀)).eval γ₀
        / (Nat.factorial (p - 1) : ℂ) = (p : ℂ) * w) := by
    intro j
    by_cases hj1 : j = p - 1
    · exact ⟨0, isIntegral_zero, Or.inl hj1⟩
    · by_cases hj2 : j < p - 1
      · refine ⟨0, isIntegral_zero, Or.inr ?_⟩
        rw [linAuxL_derivative_eval_eq_zero_self α β p γ₀ hj2,
          zero_div, mul_zero]
      · obtain ⟨w, hw, hwe⟩ :=
          linAuxL_derivative_eval_div_prime_mul α β hα p hp
            hγ₀ hγ₀ j (by omega)
        exact ⟨w, hw, Or.inr hwe⟩
  choose w hwint hwj using hju
  have hmid : (derivative^[p - 1] (linAuxL α β p γ₀)).eval γ₀
        / (Nat.factorial (p - 1) : ℂ)
      = (linL α : ℂ) ^ ((p - 1) + ((linSupport α β).erase γ₀).card * p)
        * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p := by
    rw [linAuxL_iterate_derivative_eval_self α β p hp1 γ₀]
    field_simp [hF]
    ring
  have hD : p - 1 ≤ (linAuxL α β p γ₀).natDegree := by
    have hprod : ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro γ hγ
      exact pow_ne_zero p (sub_ne_zero.mpr
        (Ne.symm (Finset.mem_erase.1 hγ).1))
    have hne : derivative^[p - 1] (linAuxL α β p γ₀) ≠ 0 := by
      intro h0
      have hres := linAuxL_iterate_derivative_eval_self α β p hp1 γ₀
      rw [h0, eval_zero] at hres
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hL)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hprod
        hres.symm
    by_contra hlt
    push_neg at hlt
    apply hne
    ext n
    rw [coeff_iterate_derivative, coeff_zero]
    have hcoeff : (linAuxL α β p γ₀).coeff (n + (p - 1)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt
        (by omega : p - 1 ≤ n + (p - 1)))
    rw [hcoeff, mul_zero]
  refine ⟨∑ j ∈ (Finset.range ((linAuxL α β p γ₀).natDegree + 1)).erase
      (p - 1), w j, ?_, ?_⟩
  · apply IsIntegral.sum
    intro j _
    exact hwint j
  · have hT : (linFC (linAuxL α β p γ₀)).eval γ₀
          / (Nat.factorial (p - 1) : ℂ)
        = ∑ j ∈ Finset.range ((linAuxL α β p γ₀).natDegree + 1),
          (derivative^[j] (linAuxL α β p γ₀)).eval γ₀
            / (Nat.factorial (p - 1) : ℂ) := by
      unfold linFC
      rw [eval_finset_sum, Finset.sum_div]
    rw [hT, ← Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (by omega : p - 1
        < (linAuxL α β p γ₀).natDegree + 1)), hmid, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact (hwj j).resolve_left (Finset.mem_erase.1 hj).1

/-- **The congruence.** For prime `p`,
`Ã(γ₀) = -δ(γ₀) · ℓ^{D'} · ∏_{γ ≠ γ₀} (γ₀ - γ)^p
+ p · (algebraic integer)`. -/
theorem linAuxVal_congr (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (_hβ : IsAlgebraic ℚ β) (p : ℕ) (hp : p.Prime) (hp1 : 1 ≤ p)
    {γ₀ : ℂ} (hγ₀ : γ₀ ∈ linSupport α β) :
    ∃ w, IsIntegral ℤ w ∧ linAuxVal α β p γ₀
      = (-(linDelta α β γ₀ : ℂ))
          * ((linL α : ℂ)
              ^ ((p - 1) + ((linSupport α β).erase γ₀).card * p)
            * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p)
        + (p : ℂ) * w := by
  obtain ⟨w₀, hw₀, hT₀⟩ := linFC_eval_div_self α β hα p hp hp1 hγ₀
  have herase : ∀ γ : ℂ, ∃ w, IsIntegral ℤ w
      ∧ (γ ∈ (linSupport α β).erase γ₀ →
        (linFC (linAuxL α β p γ₀)).eval γ
          / (Nat.factorial (p - 1) : ℂ) = (p : ℂ) * w) := by
    intro γ
    by_cases hγ : γ ∈ (linSupport α β).erase γ₀
    · obtain ⟨w, hw, hwe⟩ := linFC_eval_div_prime_mul α β hα p hp
        hγ₀ (Finset.mem_of_mem_erase hγ) (Finset.mem_erase.1 hγ).1
      exact ⟨w, hw, fun _ => hwe⟩
    · exact ⟨0, isIntegral_zero, fun h => absurd h hγ⟩
  choose wγ hwγint hwγ using herase
  refine ⟨-((linDelta α β γ₀ : ℂ) * w₀
      + ∑ γ ∈ (linSupport α β).erase γ₀,
        (linDelta α β γ : ℂ) * wγ γ), ?_, ?_⟩
  · apply IsIntegral.neg
    apply IsIntegral.add
    · exact (isIntegral_intCastC _).mul hw₀
    · apply IsIntegral.sum
      intro γ _
      exact (isIntegral_intCastC _).mul (hwγint γ)
  · have hsum : ∑ γ ∈ (linSupport α β).erase γ₀,
          (linDelta α β γ : ℂ) * ((linFC (linAuxL α β p γ₀)).eval γ
            / (Nat.factorial (p - 1) : ℂ))
        = ∑ γ ∈ (linSupport α β).erase γ₀,
          (linDelta α β γ : ℂ) * ((p : ℂ) * wγ γ) :=
      Finset.sum_congr rfl (fun γ hγ => by rw [hwγ γ hγ])
    have hsum2 : ∑ γ ∈ (linSupport α β).erase γ₀,
          (linDelta α β γ : ℂ) * ((p : ℂ) * wγ γ)
        = (p : ℂ) * ∑ γ ∈ (linSupport α β).erase γ₀,
          (linDelta α β γ : ℂ) * wγ γ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ _
      ring
    unfold linAuxVal
    rw [← Finset.add_sum_erase (linSupport α β)
      (fun γ => (linDelta α β γ : ℂ)
        * ((linFC (linAuxL α β p γ₀)).eval γ
          / (Nat.factorial (p - 1) : ℂ))) hγ₀, hT₀, hsum, hsum2]
    ring

/-! ## §conjugation — embeddings permute `S` and
preserve `δ` -/

/-- Reverse root bridge: vanishing of the `aeval`
puts `z` among the roots of `M`. -/
theorem mem_linRoots_of_aeval_eq_zero (α : ℂ)
    (hα : IsAlgebraic ℚ α) {z : ℂ}
    (hz : aeval z (minpoly ℚ α) = 0) : z ∈ linRoots α := by
  obtain ⟨b, _hb0, hb⟩ := linM_spec (α := α)
  have hMp : ((linM α).map (Int.castRingHom ℂ)) ≠ 0 := by
    intro h0
    have hd := linM_map_natDegree hα
    rw [h0, natDegree_zero] at hd
    have hpos := linD_pos hα
    omega
  have hcoeff : ∀ i : ℕ, ((linM α).coeff i : ℂ)
      = (b : ℂ) * algebraMap ℚ ℂ ((minpoly ℚ α).coeff i) := by
    intro i
    have h3 := congrArg (algebraMap ℚ ℂ) (hb i)
    rwa [map_mul, map_intCast] at h3
  have hsum : ((linM α).map (Int.castRingHom ℂ)).eval z
      = (b : ℂ) * aeval z (minpoly ℚ α) := by
    have h1 : ((linM α).map (Int.castRingHom ℂ)).natDegree
        < linD α + 1 := by
      rw [linM_map_natDegree hα]; exact Nat.lt_succ_self _
    have h2 : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).natDegree
        < linD α + 1 :=
      lt_of_le_of_lt (natDegree_map_le _ _)
        (Nat.lt_succ_self _)
    rw [aeval_def, eval₂_eq_eval_map,
      Polynomial.eval_eq_sum_range' h1,
      Polynomial.eval_eq_sum_range' h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_map, eq_intCast, hcoeff, coeff_map]
    ring
  rw [hz, mul_zero] at hsum
  rw [mem_linRoots]
  exact (Polynomial.mem_roots hMp).2 hsum

/-- Embeddings map roots of the minimal polynomial
to roots. -/
theorem aeval_tau_eq_zero (α : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) {z : ℂ} (hz : z ∈ linRoots α) :
    aeval (τ ⟨z, mem_linK_of_mem_linRoots α hα hz⟩)
        (minpoly ℚ α) = 0 := by
  have hzroot : aeval z (minpoly ℚ α) = 0 :=
    aeval_eq_zero_of_mem_linRoots α hα hz
  have h1 : (aeval (⟨z, mem_linK_of_mem_linRoots α hα hz⟩
        : linK α) (minpoly ℚ α)) = 0 := by
    apply Subtype.ext
    have h3 : ((aeval (⟨z, mem_linK_of_mem_linRoots α hα hz⟩
          : linK α) (minpoly ℚ α) : linK α) : ℂ)
        = aeval z (minpoly ℚ α) :=
      (Polynomial.aeval_algHom_apply
        (IntermediateField.val (linK α)) _ (minpoly ℚ α)).symm
    rw [h3]; exact hzroot
  have h4 : aeval (τ ⟨z, mem_linK_of_mem_linRoots α hα hz⟩)
        (minpoly ℚ α)
      = τ (aeval (⟨z, mem_linK_of_mem_linRoots α hα hz⟩
          : linK α) (minpoly ℚ α)) :=
    Polynomial.aeval_algHom_apply τ _ (minpoly ℚ α)
  rw [h4, h1, map_zero]

/-- The permutation of the root set induced by an
embedding. -/
noncomputable def linRootsMap (α : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) : linRoots α → linRoots α :=
  fun z => ⟨τ ⟨z, mem_linK_of_mem_linRoots α hα z.2⟩,
    mem_linRoots_of_aeval_eq_zero α hα
      (aeval_tau_eq_zero α hα τ z.2)⟩

theorem linRootsMap_injective (α : ℂ)
    (hα : IsAlgebraic ℚ α) (τ : (linK α) →ₐ[ℚ] ℂ) :
    Function.Injective (linRootsMap α hα τ) := by
  intro z₁ z₂ h
  have hval : τ ⟨z₁, mem_linK_of_mem_linRoots α hα z₁.2⟩
      = τ ⟨z₂, mem_linK_of_mem_linRoots α hα z₂.2⟩ :=
    congrArg Subtype.val h
  have hsub := τ.injective hval
  exact Subtype.ext (congrArg (fun y : linK α => (y : ℂ)) hsub)

/-- The root permutation as an equivalence. -/
noncomputable def linRootsEquiv (α : ℂ)
    (hα : IsAlgebraic ℚ α) (τ : (linK α) →ₐ[ℚ] ℂ) :
    linRoots α ≃ linRoots α :=
  Equiv.ofBijective (linRootsMap α hα τ)
    (Finite.injective_iff_bijective.mp
      (linRootsMap_injective α hα τ))

theorem linRootsEquiv_val (α : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) (z : linRoots α) :
    ((linRootsEquiv α hα τ z : linRoots α) : ℂ)
      = τ ⟨z, mem_linK_of_mem_linRoots α hα z.2⟩ := rfl

/-- Tuple values lie in `K`. -/
theorem linGamma_mem_linK (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (κ : linTuple α β) : linGamma α β κ ∈ linK α := by
  unfold linGamma
  apply sum_mem
  intro z _
  rw [nsmul_eq_mul]
  apply mul_mem
  · exact natCast_mem_linK α _
  · exact mem_linK_of_mem_linRoots α hα z.2

/-- The tuple equivalence induced by the root
permutation. -/
noncomputable def linTupleEquiv (α β : ℂ)
    (hα : IsAlgebraic ℚ α) (τ : (linK α) →ₐ[ℚ] ℂ) :
    linTuple α β ≃ linTuple α β where
  toFun κ := fun z => κ ((linRootsEquiv α hα τ).symm z)
  invFun κ := fun z => κ (linRootsEquiv α hα τ z)
  left_inv κ := by
    funext z
    simp
  right_inv κ := by
    funext z
    simp

/-- Embeddings act on tuple values by the tuple
transport. -/
theorem linGamma_map (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) (κ : linTuple α β) :
    τ ⟨linGamma α β κ, linGamma_mem_linK α β hα κ⟩
      = linGamma α β (linTupleEquiv α β hα τ κ) := by
  have hcoe : ∀ z : linRoots α,
      (((κ z : ℕ) • (⟨z, mem_linK_of_mem_linRoots α hα z.2⟩
          : linK α) : linK α) : ℂ)
        = (κ z : ℕ) • (z : ℂ) := by
    intro z
    simp [nsmul_eq_mul]
  have hsumK : (⟨linGamma α β κ, linGamma_mem_linK α β hα κ⟩
        : linK α)
      = ∑ z : linRoots α, (κ z : ℕ)
          • ⟨z, mem_linK_of_mem_linRoots α hα z.2⟩ := by
    apply Subtype.ext
    show linGamma α β κ
      = ((∑ z : linRoots α, (κ z : ℕ)
          • ⟨z, mem_linK_of_mem_linRoots α hα z.2⟩
          : linK α) : ℂ)
    rw [IntermediateField.coe_sum]
    apply Finset.sum_congr rfl
    intro z _
    exact (hcoe z).symm
  rw [hsumK, map_sum]
  have hterm2 : ∀ z : linRoots α,
      τ ((κ z : ℕ) • (⟨z, mem_linK_of_mem_linRoots α hα z.2⟩
          : linK α))
        = (κ z : ℕ) • τ ⟨z, mem_linK_of_mem_linRoots α hα
            z.2⟩ := by
    intro z
    rw [nsmul_eq_mul, map_mul, map_natCast, ← nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun z _ => hterm2 z)]
  simp_rw [← linRootsEquiv_val α hα τ]
  calc (∑ z : linRoots α, (κ z : ℕ)
        • ((linRootsEquiv α hα τ z : linRoots α) : ℂ))
      = ∑ z' : linRoots α, (κ ((linRootsEquiv α hα τ).symm
          z') : ℕ) • (z' : ℂ) := by
        rw [← Equiv.sum_comp (linRootsEquiv α hα τ)
          (fun z' : linRoots α => ((κ ((linRootsEquiv α hα
            τ).symm z') : ℕ) • (z' : ℂ)))]
        apply Finset.sum_congr rfl
        intro z _
        rw [Equiv.symm_apply_apply]
    _ = linGamma α β (linTupleEquiv α β hα τ κ) := rfl

/-- Tuple weights are invariant under the tuple
transport. -/
theorem linDeltaTuple_map (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) (κ : linTuple α β) :
    linDeltaTuple α β (linTupleEquiv α β hα τ κ)
      = linDeltaTuple α β κ := by
  unfold linDeltaTuple
  exact Equiv.prod_comp (linRootsEquiv α hα τ).symm
    (fun z => (linM β).coeff (κ z : ℕ))

/-- The collapsed weight `δ` is invariant under
embeddings. -/
theorem linDelta_map (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) (γ : ℂ) (hγ : γ ∈ linK α) :
    linDelta α β (τ ⟨γ, hγ⟩) = linDelta α β γ := by
  unfold linDelta
  rw [Finset.sum_filter, Finset.sum_filter]
  symm
  apply Fintype.sum_equiv (linTupleEquiv α β hα τ)
  intro κ
  by_cases hκ : linGamma α β κ = γ
  · have hτ : linGamma α β (linTupleEquiv α β hα τ κ)
        = τ ⟨γ, hγ⟩ := by
      rw [← linGamma_map α β hα τ κ]
      exact congrArg τ (Subtype.ext hκ)
    rw [if_pos hκ, if_pos hτ]
    exact (linDeltaTuple_map α β hα τ κ).symm
  · have hτ : ¬ linGamma α β (linTupleEquiv α β hα τ κ)
        = τ ⟨γ, hγ⟩ := by
      intro hcon
      apply hκ
      have h1 : τ ⟨linGamma α β κ,
            linGamma_mem_linK α β hα κ⟩ = τ ⟨γ, hγ⟩ := by
        rw [linGamma_map α β hα τ κ]; exact hcon
      have h2 := τ.injective h1
      exact congrArg Subtype.val h2
    rw [if_neg hκ, if_neg hτ]

/-- Embeddings preserve the support. -/
theorem tau_mem_support (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) {γ : ℂ}
    (hγ : γ ∈ linSupport α β) :
    τ ⟨γ, mem_linK_of_mem_support α β hα hγ⟩
      ∈ linSupport α β := by
  rw [mem_linSupport] at hγ ⊢
  obtain ⟨hδ, κ, hκ⟩ := hγ
  refine ⟨?_, linTupleEquiv α β hα τ κ, ?_⟩
  · rw [linDelta_map α β hα τ γ
      (mem_linK_of_mem_support α β hα hγ)]
    exact hδ
  · rw [← linGamma_map α β hα τ κ]
    exact congrArg τ (Subtype.ext hκ)

/-- Every support point has a support preimage under
an embedding. -/
theorem exists_tau_preimage_support (α β : ℂ)
    (hα : IsAlgebraic ℚ α) (τ : (linK α) →ₐ[ℚ] ℂ)
    {γ' : ℂ} (hγ' : γ' ∈ linSupport α β) :
    ∃ γ : ℂ, ∃ hγ : γ ∈ linSupport α β,
      τ ⟨γ, mem_linK_of_mem_support α β hα hγ⟩ = γ' := by
  obtain ⟨hδ', κ', hκ'⟩ := (mem_linSupport α β).1 hγ'
  have e1 : τ ⟨linGamma α β ((linTupleEquiv α β hα τ).symm
        κ'), linGamma_mem_linK α β hα _⟩ = γ' := by
    rw [linGamma_map, Equiv.apply_symm_apply]
    exact hκ'
  have hγS : linGamma α β ((linTupleEquiv α β hα τ).symm κ')
      ∈ linSupport α β := by
    rw [mem_linSupport]
    refine ⟨?_, (linTupleEquiv α β hα τ).symm κ', rfl⟩
    have e2 := linDelta_map α β hα τ
      (linGamma α β ((linTupleEquiv α β hα τ).symm κ'))
      (linGamma_mem_linK α β hα _)
    rw [e1] at e2
    rw [← e2]
    exact hδ'
  have e1' : τ ⟨linGamma α β ((linTupleEquiv α β hα τ).symm
        κ'), mem_linK_of_mem_support α β hα hγS⟩ = γ' := by
    have hsub : (⟨linGamma α β ((linTupleEquiv α β hα
          τ).symm κ'), mem_linK_of_mem_support α β hα hγS⟩
          : linK α)
        = ⟨linGamma α β ((linTupleEquiv α β hα τ).symm κ'),
            linGamma_mem_linK α β hα _⟩ := Subtype.ext rfl
    rw [hsub]
    exact e1
  exact ⟨_, hγS, e1'⟩

/-- The degree of the scaled aux polynomial is the
same at every support point. -/
theorem linAuxL_natDegree (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) {γ₀ : ℂ} (_hγ₀ : γ₀ ∈ linSupport α β) :
    (linAuxL α β p γ₀).natDegree
      = (p - 1) + ((linSupport α β).erase γ₀).card * p := by
  have hL : (linL α : ℂ) ≠ 0 := by
    have h := linL_ne_zero hα
    exact_mod_cast h
  have hfac : ∀ γ : ℂ, (C (linL α : ℂ) * X
      - C ((linL α : ℂ) * γ)) ≠ 0 := by
    intro γ
    rw [C_mul_X_sub_C_mul]
    exact mul_ne_zero (C_ne_zero.mpr hL) (X_sub_C_ne_zero γ)
  have hdeg : ∀ γ : ℂ, (C (linL α : ℂ) * X
      - C ((linL α : ℂ) * γ)).natDegree = 1 := by
    intro γ
    rw [C_mul_X_sub_C_mul, natDegree_C_mul hL,
      natDegree_X_sub_C]
  unfold linAuxL
  rw [natDegree_mul (pow_ne_zero _ (hfac γ₀))
      (Finset.prod_ne_zero_iff.mpr
        (fun γ _ => pow_ne_zero _ (hfac γ))),
    natDegree_pow, hdeg γ₀,
    natDegree_prod ((linSupport α β).erase γ₀) _
      (fun γ _ => pow_ne_zero p (hfac γ)),
    Finset.sum_congr rfl (fun γ _ => by
      rw [natDegree_pow, hdeg γ]),
    Finset.sum_const, smul_eq_mul, mul_one, mul_one]

open Classical in
/-- A representative of `γ` in `K`: `γ` itself when
`γ ∈ K`, else `0`.  Proof-free, so it can sit inside
binders. -/
noncomputable def linKRep (α : ℂ) (γ : ℂ) : linK α :=
  if h : γ ∈ linK α then ⟨γ, h⟩ else 0

theorem linKRep_val (α : ℂ) {γ : ℂ} (h : γ ∈ linK α) :
    (IntermediateField.val (linK α)) (linKRep α γ) = γ := by
  unfold linKRep
  rw [dif_pos h]
  rfl

/-- The aux polynomial over `K`: same product as
`linAuxL`, with coefficients and points represented
in `K`. -/
noncomputable def linAuxLK (α β : ℂ) (p : ℕ) (γ₀ : ℂ) :
    (linK α)[X] :=
  (C (algebraMap ℤ (linK α) (linL α)) * X
      - C (algebraMap ℤ (linK α) (linL α)
          * linKRep α γ₀)) ^ (p - 1)
    * ∏ γ ∈ (linSupport α β).erase γ₀,
        (C (algebraMap ℤ (linK α) (linL α)) * X
          - C (algebraMap ℤ (linK α) (linL α)
              * linKRep α γ)) ^ p

theorem algHom_toRingHom_apply (α : ℂ)
    (σ : (linK α) →ₐ[ℚ] ℂ) (w : linK α) :
    σ.toRingHom w = σ w := rfl

theorem valRingHom_algebraMap_int (α : ℂ) (n : ℤ) :
    (IntermediateField.val (linK α)).toRingHom
        (algebraMap ℤ (linK α) n) = (n : ℂ) := by
  rw [algHom_toRingHom_apply, eq_intCast]
  exact map_intCast _ _

theorem tauRingHom_algebraMap_int (α : ℂ)
    (τ : (linK α) →ₐ[ℚ] ℂ) (n : ℤ) :
    τ.toRingHom (algebraMap ℤ (linK α) n) = (n : ℂ) := by
  rw [algHom_toRingHom_apply, eq_intCast]
  exact map_intCast _ _

theorem valRingHom_rep (α : ℂ) {γ : ℂ} (hγ : γ ∈ linK α) :
    (IntermediateField.val (linK α)).toRingHom
        (linKRep α γ) = γ := by
  rw [algHom_toRingHom_apply]
  exact linKRep_val α hγ

theorem tauRingHom_rep (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) {γ : ℂ}
    (hγ : γ ∈ linSupport α β) :
    τ.toRingHom (linKRep α γ)
      = τ ⟨γ, mem_linK_of_mem_support α β hα hγ⟩ := by
  rw [algHom_toRingHom_apply]
  congr 1
  exact Subtype.ext (linKRep_val α
    (mem_linK_of_mem_support α β hα hγ))

/-- The `K`-model maps to `linAuxL` under the
inclusion. -/
theorem map_val_linAuxLK (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) {γ₀ : ℂ} (hγ₀ : γ₀ ∈ linSupport α β) :
    (linAuxLK α β p γ₀).map
        (IntermediateField.val (linK α)).toRingHom
      = linAuxL α β p γ₀ := by
  have hfac : ∀ γ : ℂ, γ ∈ linK α →
      ((C (algebraMap ℤ (linK α) (linL α)) * X
        - C (algebraMap ℤ (linK α) (linL α)
            * linKRep α γ)).map
          (IntermediateField.val (linK α)).toRingHom)
        = C (linL α : ℂ) * X - C ((linL α : ℂ) * γ) := by
    intro γ hγ
    rw [Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_C,
      valRingHom_algebraMap_int α (linL α)]
    congr 1
    rw [map_mul, valRingHom_algebraMap_int α (linL α),
      valRingHom_rep α hγ]
  unfold linAuxLK linAuxL
  rw [Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_prod,
    hfac γ₀ (mem_linK_of_mem_support α β hα hγ₀)]
  congr 1
  apply Finset.prod_congr rfl
  intro γ hγ
  rw [Polynomial.map_pow, hfac γ (mem_linK_of_mem_support
    α β hα (Finset.mem_of_mem_erase hγ))]

/-- The `K`-model maps to `linAuxL` at the conjugate
point under an embedding. -/
theorem map_tau_linAuxLK (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) (p : ℕ) {γ₀ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) :
    (linAuxLK α β p γ₀).map τ.toRingHom
      = linAuxL α β p
          (τ ⟨γ₀, mem_linK_of_mem_support α β hα hγ₀⟩) := by
  have hfac : ∀ γ : ℂ, ∀ hγ : γ ∈ linSupport α β,
      ((C (algebraMap ℤ (linK α) (linL α)) * X
        - C (algebraMap ℤ (linK α) (linL α)
            * linKRep α γ)).map τ.toRingHom)
        = C (linL α : ℂ) * X
          - C ((linL α : ℂ)
              * τ ⟨γ, mem_linK_of_mem_support α β hα hγ⟩) := by
    intro γ hγ
    rw [Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_C,
      tauRingHom_algebraMap_int α τ (linL α)]
    congr 1
    rw [map_mul, tauRingHom_algebraMap_int α τ (linL α),
      tauRingHom_rep α β hα τ hγ]
  unfold linAuxLK linAuxL
  rw [Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_prod, hfac γ₀ hγ₀]
  congr 1
  apply Finset.prod_bij
    (fun γ hγ => τ ⟨γ, mem_linK_of_mem_support α β hα
      (Finset.mem_of_mem_erase hγ)⟩)
  · intro γ hγ
    have hγS : γ ∈ linSupport α β :=
      Finset.mem_of_mem_erase hγ
    rw [Finset.mem_erase]
    refine ⟨?_, tau_mem_support α β hα τ hγS⟩
    have hne : γ ≠ γ₀ := (Finset.mem_erase.mp hγ).1
    intro hcon
    apply hne
    have h2 := τ.injective hcon
    exact congrArg Subtype.val h2
  · intro γ₁ _ γ₂ _ hcon
    have h2 := τ.injective hcon
    exact congrArg Subtype.val h2
  · intro γ' hγ'
    have hγ'S : γ' ∈ linSupport α β :=
      Finset.mem_of_mem_erase hγ'
    have hne' : γ' ≠ τ ⟨γ₀, mem_linK_of_mem_support α β hα
        hγ₀⟩ := (Finset.mem_erase.mp hγ').1
    obtain ⟨γ, hγS, hγeq⟩ :=
      exists_tau_preimage_support α β hα τ hγ'S
    refine ⟨γ, ?_, hγeq⟩
    rw [Finset.mem_erase]
    refine ⟨?_, hγS⟩
    intro hcon
    apply hne'
    rw [← hγeq]
    exact congrArg τ (Subtype.ext hcon)
  · intro γ hγ
    rw [Polynomial.map_pow, hfac γ (Finset.mem_of_mem_erase hγ)]

/-- Polynomial maps commute with iterated
derivatives. -/
theorem map_iterate_derivative {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (q : R[X]) (j : ℕ) :
    (derivative^[j] q).map f = derivative^[j] (q.map f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply' (f := derivative)
        (n := j) (x := q),
      Function.iterate_succ_apply' (f := derivative)
        (n := j) (x := q.map f),
      ← ih, ← derivative_map]

/-- Evaluation transports along an embedding. -/
theorem algHom_eval (α : ℂ) (σ : (linK α) →ₐ[ℚ] ℂ)
    (r : (linK α)[X]) (w : linK α) :
    σ (r.eval w) = (r.map σ.toRingHom).eval (σ w) := by
  have e : σ.toRingHom w = σ w :=
    algHom_toRingHom_apply α σ w
  rw [← e, eval_map, eval₂_at_apply]
  exact (algHom_toRingHom_apply α σ _).symm

/-- The aux value `Ã(γ₀)`, built inside `K` from the
`K`-model polynomial.  Its image in `ℂ` is
`linAuxVal`, and embeddings conjugate it. -/
noncomputable def linAuxValK (α β : ℂ) (p : ℕ) (γ₀ : ℂ) :
    linK α :=
  -∑ γ ∈ linSupport α β, (linDelta α β γ : linK α)
    * ((∑ j ∈ Finset.range ((linAuxL α β p γ₀).natDegree
        + 1), (derivative^[j] (linAuxLK α β p γ₀)).eval
          (linKRep α γ))
      / ((Nat.factorial (p - 1) : ℕ) : linK α))

/-- The `K`-built aux value maps to `Ã(γ₀)` under the
inclusion. -/
theorem val_linAuxValK (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) {γ₀ : ℂ} (hγ₀ : γ₀ ∈ linSupport α β) :
    (IntermediateField.val (linK α)) (linAuxValK α β p γ₀)
      = linAuxVal α β p γ₀ := by
  unfold linAuxValK linAuxVal linFC
  rw [map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro γ hγ
  have hγK : γ ∈ linK α :=
    mem_linK_of_mem_support α β hα hγ
  rw [Polynomial.eval_finset_sum, map_mul, map_intCast,
    map_div₀, map_natCast, map_sum]
  have hsum : (∑ j ∈ Finset.range
        ((linAuxL α β p γ₀).natDegree + 1),
        (IntermediateField.val (linK α))
          ((derivative^[j] (linAuxLK α β p γ₀)).eval
            (linKRep α γ)))
      = ∑ j ∈ Finset.range
          ((linAuxL α β p γ₀).natDegree + 1),
          (derivative^[j] (linAuxL α β p γ₀)).eval γ := by
    apply Finset.sum_congr rfl
    intro j _
    rw [algHom_eval α (IntermediateField.val (linK α)) _
        (linKRep α γ), linKRep_val α hγK,
      map_iterate_derivative,
      map_val_linAuxLK α β hα p hγ₀]
  rw [hsum]

/-- Embeddings conjugate the aux value:
`τ(Ã(γ₀)) = Ã(τ γ₀)`. -/
theorem tau_linAuxValK (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) (τ : (linK α) →ₐ[ℚ] ℂ) {γ₀ : ℂ}
    (hγ₀ : γ₀ ∈ linSupport α β) :
    τ (linAuxValK α β p γ₀)
      = linAuxVal α β p
          (τ ⟨γ₀, mem_linK_of_mem_support α β hα hγ₀⟩) := by
  have hD : (linAuxL α β p
        (τ ⟨γ₀, mem_linK_of_mem_support α β hα
          hγ₀⟩)).natDegree
      = (linAuxL α β p γ₀).natDegree := by
    rw [linAuxL_natDegree α β hα p
        (tau_mem_support α β hα τ hγ₀),
      linAuxL_natDegree α β hα p hγ₀,
      Finset.card_erase_of_mem
        (tau_mem_support α β hα τ hγ₀),
      Finset.card_erase_of_mem hγ₀]
  unfold linAuxValK linAuxVal linFC
  rw [map_neg, map_sum]
  congr 1
  apply Finset.sum_bij
    (fun γ hγ => τ ⟨γ, mem_linK_of_mem_support α β hα hγ⟩)
  · intro γ hγ
    exact tau_mem_support α β hα τ hγ
  · intro γ₁ _ γ₂ _ hcon
    have h2 := τ.injective hcon
    exact congrArg Subtype.val h2
  · intro γ' hγ'
    exact exists_tau_preimage_support α β hα τ hγ'
  · intro γ hγ
    have hrep : τ (linKRep α γ)
        = τ ⟨γ, mem_linK_of_mem_support α β hα hγ⟩ :=
      congrArg τ (Subtype.ext (linKRep_val α
        (mem_linK_of_mem_support α β hα hγ)))
    rw [Polynomial.eval_finset_sum, hD, map_mul, map_intCast,
      map_div₀, map_natCast, map_sum,
      linDelta_map α β hα τ γ
        (mem_linK_of_mem_support α β hα hγ)]
    have hsum : (∑ j ∈ Finset.range
          ((linAuxL α β p γ₀).natDegree + 1),
          τ ((derivative^[j] (linAuxLK α β p γ₀)).eval
            (linKRep α γ)))
        = ∑ j ∈ Finset.range
            ((linAuxL α β p γ₀).natDegree + 1),
            (derivative^[j] (linAuxL α β p
              (τ ⟨γ₀, mem_linK_of_mem_support α β hα
                hγ₀⟩))).eval
              (τ ⟨γ, mem_linK_of_mem_support α β hα
                hγ⟩) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [algHom_eval α τ _ (linKRep α γ), hrep,
        map_iterate_derivative,
        map_tau_linAuxLK α β hα τ p hγ₀]
    rw [hsum]

/-- The inclusion applied to an integer cast. -/
theorem val_algebraMap_int (α : ℂ) (n : ℤ) :
    (IntermediateField.val (linK α)) (algebraMap ℤ (linK α) n)
      = (n : ℂ) := by
  have h := valRingHom_algebraMap_int α n
  rwa [algHom_toRingHom_apply] at h

/-- An embedding applied to an integer cast. -/
theorem tau_algebraMap_int (α : ℂ) (τ : (linK α) →ₐ[ℚ] ℂ)
    (n : ℤ) : τ (algebraMap ℤ (linK α) n) = (n : ℂ) := by
  have h := tauRingHom_algebraMap_int α τ n
  rwa [algHom_toRingHom_apply] at h

/-- An integral rational is an integer. -/
theorem int_of_isIntegral_rat (q : ℚ) (h : IsIntegral ℤ q) :
    ∃ n : ℤ, (n : ℚ) = q := by
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨n, hn⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  exact ⟨n, by simpa using hn⟩

/-- The norm candidate `N = ∏_{γ₀ ∈ S} Ã(γ₀)`. -/
noncomputable def linNormVal (α β : ℂ) (p : ℕ) : ℂ :=
  ∏ γ₀ ∈ linSupport α β, linAuxVal α β p γ₀

/-- The `K`-built product of aux values maps to `N`. -/
theorem val_linNormValK (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) :
    (IntermediateField.val (linK α))
        (∏ γ₀ ∈ linSupport α β, linAuxValK α β p γ₀)
      = linNormVal α β p := by
  unfold linNormVal
  rw [map_prod]
  exact Finset.prod_congr rfl (fun γ₀ hγ₀ =>
    val_linAuxValK α β hα p hγ₀)

/-- `N` is integral. -/
theorem linNormVal_integral (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (p : ℕ) (hp1 : 1 ≤ p) :
    IsIntegral ℤ (linNormVal α β p) := by
  unfold linNormVal
  exact IsIntegral.prod _ (fun γ₀ hγ₀ =>
    linAuxVal_integral α β hα hβ p hp1 hγ₀)

/-- `N ∈ K`. -/
theorem linNormVal_mem (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (p : ℕ) : linNormVal α β p ∈ linK α := by
  rw [← val_linNormValK α β hα p]
  exact Subtype.coe_prop _

/-- Every embedding fixes `N`. -/
theorem linNormVal_fixed (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (_hβ : IsAlgebraic ℚ β) (p : ℕ) (τ : (linK α) →ₐ[ℚ] ℂ) :
    τ ⟨linNormVal α β p, linNormVal_mem α β hα p⟩
      = linNormVal α β p := by
  have hNK : (⟨linNormVal α β p, linNormVal_mem α β hα p⟩
        : linK α)
      = ∏ γ₀ ∈ linSupport α β, linAuxValK α β p γ₀ := by
    apply Subtype.ext
    show linNormVal α β p
      = (IntermediateField.val (linK α))
          (∏ γ₀ ∈ linSupport α β, linAuxValK α β p γ₀)
    exact (val_linNormValK α β hα p).symm
  rw [hNK, map_prod]
  unfold linNormVal
  apply Finset.prod_bij
    (fun γ₀ hγ₀ => τ ⟨γ₀, mem_linK_of_mem_support α β hα hγ₀⟩)
  · intro γ₀ hγ₀
    exact tau_mem_support α β hα τ hγ₀
  · intro γ₁ _ γ₂ _ hcon
    exact congrArg Subtype.val (τ.injective hcon)
  · intro γ' hγ'
    exact exists_tau_preimage_support α β hα τ hγ'
  · intro γ₀ hγ₀
    exact tau_linAuxValK α β hα p τ hγ₀

/-- `N` is an integer (as a complex value). -/
theorem linNormVal_mem_int (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (p : ℕ) (hp1 : 1 ≤ p) :
    ∃ n : ℤ, (n : ℂ) = linNormVal α β p := by
  obtain ⟨q, hq⟩ := exists_rat_of_forall_embed_fixed α hα
    (linNormVal_mem α β hα p)
    (fun τ => linNormVal_fixed α β hα hβ p τ)
  have hqi : IsIntegral ℤ q := by
    have h := linNormVal_integral α β hα hβ p hp1
    rw [← hq] at h
    exact h.tower_bot_of_field
  obtain ⟨n, hn⟩ := int_of_isIntegral_rat q hqi
  refine ⟨n, ?_⟩
  rw [← hq]
  exact_mod_cast hn

/-- The discriminant-like product
`D₁ = ∏_{γ₀} ∏_{γ ≠ γ₀} L·(γ₀ − γ)`. -/
noncomputable def linDisc (α β : ℂ) : ℂ :=
  ∏ γ₀ ∈ linSupport α β, ∏ γ ∈ (linSupport α β).erase γ₀,
    ((linL α : ℂ) * (γ₀ - γ))

/-- `D₁` is integral. -/
theorem linDisc_integral (α β : ℂ) (hα : IsAlgebraic ℚ α) :
    IsIntegral ℤ (linDisc α β) := by
  unfold linDisc
  apply IsIntegral.prod
  intro γ₀ hγ₀
  apply IsIntegral.prod
  intro γ hγ
  have e : (linL α : ℂ) * (γ₀ - γ)
      = (linL α : ℂ) * γ₀ - (linL α : ℂ) * γ := by ring
  rw [e]
  exact IsIntegral.sub
    (linL_mul_isIntegral_of_mem_support α β hα hγ₀)
    (linL_mul_isIntegral_of_mem_support α β hα
      (Finset.mem_of_mem_erase hγ))

/-- `D₁ ∈ K`. -/
theorem linDisc_mem (α β : ℂ) (hα : IsAlgebraic ℚ α) :
    linDisc α β ∈ linK α := by
  unfold linDisc
  apply prod_mem
  intro γ₀ hγ₀
  apply prod_mem
  intro γ hγ
  rw [mul_sub]
  apply sub_mem
  · exact mul_mem (linL_mem_linK α)
      (mem_linK_of_mem_support α β hα hγ₀)
  · exact mul_mem (linL_mem_linK α)
      (mem_linK_of_mem_support α β hα
        (Finset.mem_of_mem_erase hγ))

/-- `D₁` as a `K`-product of representatives. -/
theorem linDisc_eq (α β : ℂ) (hα : IsAlgebraic ℚ α) :
    (⟨linDisc α β, linDisc_mem α β hα⟩ : linK α)
      = ∏ γ₀ ∈ linSupport α β,
          ∏ γ ∈ (linSupport α β).erase γ₀,
            (algebraMap ℤ (linK α) (linL α))
              * (linKRep α γ₀ - linKRep α γ) := by
  apply Subtype.ext
  show linDisc α β = (IntermediateField.val (linK α))
      (∏ γ₀ ∈ linSupport α β,
        ∏ γ ∈ (linSupport α β).erase γ₀,
          (algebraMap ℤ (linK α) (linL α))
            * (linKRep α γ₀ - linKRep α γ))
  rw [map_prod]
  unfold linDisc
  apply Finset.prod_congr rfl
  intro γ₀ hγ₀
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro γ hγ
  rw [map_mul, val_algebraMap_int, map_sub,
    linKRep_val α (mem_linK_of_mem_support α β hα hγ₀),
    linKRep_val α (mem_linK_of_mem_support α β hα
      (Finset.mem_of_mem_erase hγ))]

/-- Every embedding fixes `D₁`. -/
theorem linDisc_fixed (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (τ : (linK α) →ₐ[ℚ] ℂ) :
    τ ⟨linDisc α β, linDisc_mem α β hα⟩ = linDisc α β := by
  rw [linDisc_eq α β hα, map_prod]
  unfold linDisc
  apply Finset.prod_bij
    (fun γ₀ hγ₀ => τ ⟨γ₀, mem_linK_of_mem_support α β hα hγ₀⟩)
  · intro γ₀ hγ₀
    exact tau_mem_support α β hα τ hγ₀
  · intro γ₁ _ γ₂ _ hcon
    exact congrArg Subtype.val (τ.injective hcon)
  · intro γ' hγ'
    exact exists_tau_preimage_support α β hα τ hγ'
  · intro γ₀ hγ₀
    rw [map_prod]
    apply Finset.prod_bij
      (fun γ hγ => τ ⟨γ, mem_linK_of_mem_support α β hα
        (Finset.mem_of_mem_erase hγ)⟩)
    · intro γ hγ
      have hγS := Finset.mem_of_mem_erase hγ
      rw [Finset.mem_erase]
      refine ⟨?_, tau_mem_support α β hα τ hγS⟩
      intro hcon
      exact (Finset.mem_erase.mp hγ).1
        (congrArg Subtype.val (τ.injective hcon))
    · intro γ₁ _ γ₂ _ hcon
      exact congrArg Subtype.val (τ.injective hcon)
    · intro γ' hγ'
      have hγ'S := Finset.mem_of_mem_erase hγ'
      have hne' : γ' ≠ τ ⟨γ₀, mem_linK_of_mem_support α β hα
          hγ₀⟩ := (Finset.mem_erase.mp hγ').1
      obtain ⟨γ, hγS, hγeq⟩ :=
        exists_tau_preimage_support α β hα τ hγ'S
      refine ⟨γ, ?_, hγeq⟩
      rw [Finset.mem_erase]
      refine ⟨?_, hγS⟩
      intro hcon
      apply hne'
      rw [← hγeq]
      exact congrArg τ (Subtype.ext hcon)
    · intro γ hγ
      have hγS := Finset.mem_of_mem_erase hγ
      have hrep₀ : τ (linKRep α γ₀)
          = τ ⟨γ₀, mem_linK_of_mem_support α β hα hγ₀⟩ :=
        congrArg τ (Subtype.ext (linKRep_val α
          (mem_linK_of_mem_support α β hα hγ₀)))
      have hrep : τ (linKRep α γ)
          = τ ⟨γ, mem_linK_of_mem_support α β hα hγS⟩ :=
        congrArg τ (Subtype.ext (linKRep_val α
          (mem_linK_of_mem_support α β hα hγS)))
      rw [map_mul, tau_algebraMap_int, map_sub, hrep₀, hrep]

/-- `D₁ ≠ 0`. -/
theorem linDisc_ne_zero (α β : ℂ) (hα : IsAlgebraic ℚ α) :
    linDisc α β ≠ 0 := by
  have hL : (linL α : ℂ) ≠ 0 := by
    have h := linL_ne_zero hα
    exact_mod_cast h
  unfold linDisc
  apply Finset.prod_ne_zero_iff.mpr
  intro γ₀ _hγ₀
  apply Finset.prod_ne_zero_iff.mpr
  intro γ hγ
  exact mul_ne_zero hL (sub_ne_zero.mpr
    (Ne.symm (Finset.mem_erase.mp hγ).1))

/-- `D₁` is a nonzero integer (as a complex value). -/
theorem linDisc_mem_int (α β : ℂ) (hα : IsAlgebraic ℚ α) :
    ∃ d : ℤ, (d : ℂ) = linDisc α β ∧ d ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_rat_of_forall_embed_fixed α hα
    (linDisc_mem α β hα) (fun τ => linDisc_fixed α β hα τ)
  have hqi : IsIntegral ℤ q := by
    have h := linDisc_integral α β hα
    rw [← hq] at h
    exact h.tower_bot_of_field
  obtain ⟨d, hd⟩ := int_of_isIntegral_rat q hqi
  have hdC : (d : ℂ) = linDisc α β := by
    rw [← hq]
    exact_mod_cast hd
  exact ⟨d, hdC, fun hd0 => linDisc_ne_zero α β hα
    (by rw [← hdC, hd0, Int.cast_zero])⟩

/-- The principal factor
`B(γ₀) = L^{D'} · ∏_{γ ≠ γ₀} (γ₀ − γ)^p`. -/
noncomputable def linB (α β : ℂ) (p : ℕ) (γ₀ : ℂ) : ℂ :=
  (linL α : ℂ) ^ ((p - 1)
      + ((linSupport α β).erase γ₀).card * p)
    * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p

/-- Product congruence modulo a prime: if each factor is
`c i + p · w i` with all pieces integral, so is the
product. -/
theorem prod_congr_prime (p : ℕ) (s : Finset ℂ)
    (a c w : ℂ → ℂ)
    (ha : ∀ i ∈ s, IsIntegral ℤ (a i))
    (hc : ∀ i ∈ s, IsIntegral ℤ (c i))
    (hw : ∀ i ∈ s, IsIntegral ℤ (w i))
    (h : ∀ i ∈ s, a i = c i + (p : ℂ) * w i) :
    ∃ W, IsIntegral ℤ W ∧ ∏ i ∈ s, a i
      = ∏ i ∈ s, c i + (p : ℂ) * W := by
  revert ha hc hw h
  induction s using Finset.induction with
  | empty =>
    intro _ _ _ _
    exact ⟨0, isIntegral_zero, by simp⟩
  | insert has ih =>
    rename_i x s
    intro ha hc hw h
    obtain ⟨W, hW, hWeq⟩ := ih
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hw i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hcx : IsIntegral ℤ (c x) :=
      hc x (Finset.mem_insert_self x s)
    have hwx : IsIntegral ℤ (w x) :=
      hw x (Finset.mem_insert_self x s)
    have hPc : IsIntegral ℤ (∏ i ∈ s, c i) :=
      IsIntegral.prod _ (fun i hi =>
        hc i (Finset.mem_insert_of_mem hi))
    refine ⟨w x * (∏ i ∈ s, c i) + c x * W
      + (p : ℂ) * (w x * W), ?_, ?_⟩
    · exact IsIntegral.add (IsIntegral.add (hwx.mul hPc)
        (hcx.mul hW))
        ((isIntegral_natCastC p).mul (hwx.mul hW))
    · rw [Finset.prod_insert has, Finset.prod_insert has,
        h x (Finset.mem_insert_self x s), hWeq]
      ring

/-- The norm congruence: `N` is, modulo `p`, the explicit
product `(−1)^{|S|} · (∏ δ) · L^{(p−1)|S|} · D₁^p`. -/
theorem linNormVal_congr (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (p : ℕ) (hp : p.Prime)
    (hp1 : 1 ≤ p) :
    ∃ W, IsIntegral ℤ W ∧ ∃ d : ℤ, (d : ℂ) = linDisc α β
      ∧ linNormVal α β p
        = (-1 : ℂ) ^ (linSupport α β).card
          * (∏ γ₀ ∈ linSupport α β, (linDelta α β γ₀ : ℂ))
          * (linL α : ℂ) ^ ((p - 1) * (linSupport α β).card)
          * (d : ℂ) ^ p + (p : ℂ) * W := by
  have hcong : ∀ γ₀ : ℂ, ∃ w, IsIntegral ℤ w
      ∧ (γ₀ ∈ linSupport α β →
          linAuxVal α β p γ₀
            = (-(linDelta α β γ₀ : ℂ)) * linB α β p γ₀
              + (p : ℂ) * w) := by
    intro γ₀
    by_cases hγ₀ : γ₀ ∈ linSupport α β
    · obtain ⟨w, hw, hwe⟩ :=
        linAuxVal_congr α β hα hβ p hp hp1 hγ₀
      exact ⟨w, hw, fun _ => hwe⟩
    · exact ⟨0, isIntegral_zero, fun h => absurd h hγ₀⟩
  choose w hwint hwcong using hcong
  have hBint : ∀ γ₀ ∈ linSupport α β,
      IsIntegral ℤ (linB α β p γ₀) := by
    intro γ₀ hγ₀
    obtain ⟨w₀, hw₀, hw₀eq⟩ :=
      linFC_eval_div_self α β hα p hp hp1 hγ₀
    have hT : IsIntegral ℤ ((linFC (linAuxL α β p γ₀)).eval γ₀
        / (Nat.factorial (p - 1) : ℂ)) :=
      linFC_eval_div_integral α β hα hβ p hp1 hγ₀ hγ₀
    have hBeq : linB α β p γ₀
        = (linFC (linAuxL α β p γ₀)).eval γ₀
            / (Nat.factorial (p - 1) : ℂ) - (p : ℂ) * w₀ := by
      show (linL α : ℂ) ^ ((p - 1)
            + ((linSupport α β).erase γ₀).card * p)
          * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p = _
      rw [hw₀eq]
      ring
    rw [hBeq]
    exact IsIntegral.sub hT ((isIntegral_natCastC p).mul hw₀)
  obtain ⟨d, hdC, _hd0⟩ := linDisc_mem_int α β hα
  obtain ⟨W, hW, hWeq⟩ := prod_congr_prime p (linSupport α β)
    (fun γ₀ => linAuxVal α β p γ₀)
    (fun γ₀ => (-(linDelta α β γ₀ : ℂ)) * linB α β p γ₀)
    w
    (fun γ₀ hγ₀ => linAuxVal_integral α β hα hβ p hp1 hγ₀)
    (fun γ₀ hγ₀ =>
      (isIntegral_intCastC _).neg.mul (hBint γ₀ hγ₀))
    (fun γ₀ _ => hwint γ₀)
    (fun γ₀ hγ₀ => hwcong γ₀ hγ₀)
  refine ⟨W, hW, d, hdC, ?_⟩
  have hQB : (∏ γ₀ ∈ linSupport α β,
        ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p)
      = (∏ γ₀ ∈ linSupport α β,
          ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ)) ^ p := by
    have h1 : ∀ γ₀ ∈ linSupport α β,
        ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p
          = (∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ)) ^ p :=
      fun γ₀ _ => Finset.prod_pow ((linSupport α β).erase γ₀)
        p (fun γ => γ₀ - γ)
    rw [Finset.prod_congr rfl h1, Finset.prod_pow]
  have hDisc : linDisc α β
      = (linL α : ℂ) ^ (((linSupport α β).card - 1)
          * (linSupport α β).card)
        * ∏ γ₀ ∈ linSupport α β,
            ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) := by
    unfold linDisc
    rw [Finset.prod_congr rfl
      (g := fun γ₀ => (linL α : ℂ)
          ^ ((linSupport α β).card - 1)
        * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ))
      (fun γ₀ hγ₀ => by
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem hγ₀]),
      Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
  have hsum : ∑ γ₀ ∈ linSupport α β, ((p - 1)
        + ((linSupport α β).erase γ₀).card * p)
      = (linSupport α β).card
        * ((p - 1) + ((linSupport α β).card - 1) * p) := by
    rw [Finset.sum_congr rfl
      (g := fun _ => (p - 1) + ((linSupport α β).card - 1) * p)
      (fun γ₀ hγ₀ => by
        rw [Finset.card_erase_of_mem hγ₀]),
      Finset.sum_const, smul_eq_mul]
  have hPB : ∏ γ₀ ∈ linSupport α β, linB α β p γ₀
      = (linL α : ℂ) ^ ((linSupport α β).card
          * ((p - 1) + ((linSupport α β).card - 1) * p))
        * (∏ γ₀ ∈ linSupport α β,
            ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ)) ^ p := by
    have hB : ∀ γ₀ ∈ linSupport α β, linB α β p γ₀
        = (linL α : ℂ) ^ ((p - 1)
            + ((linSupport α β).erase γ₀).card * p)
          * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p :=
      fun γ₀ _ => rfl
    rw [Finset.prod_congr rfl hB, Finset.prod_mul_distrib, hQB]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hmq : ((linL α : ℂ) ^ (((linSupport α β).card - 1)
          * (linSupport α β).card)
        * ∏ γ₀ ∈ linSupport α β,
            ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ)) ^ p
      = (linL α : ℂ) ^ (((linSupport α β).card - 1)
            * (linSupport α β).card * p)
        * (∏ γ₀ ∈ linSupport α β,
            ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ)) ^ p := by
    rw [mul_pow, (pow_mul _ _ _).symm]
  have hexp : (linSupport α β).card
        * ((p - 1) + ((linSupport α β).card - 1) * p)
      = (p - 1) * (linSupport α β).card
        + ((linSupport α β).card - 1) * (linSupport α β).card
          * p := by ring
  have hPc : ∏ γ₀ ∈ linSupport α β,
        ((-(linDelta α β γ₀ : ℂ)) * linB α β p γ₀)
      = (-1 : ℂ) ^ (linSupport α β).card
        * (∏ γ₀ ∈ linSupport α β, (linDelta α β γ₀ : ℂ))
        * ((linL α : ℂ) ^ ((p - 1) * (linSupport α β).card)
          * (d : ℂ) ^ p) := by
    rw [Finset.prod_congr rfl (fun γ₀ _ => by ring :
        ∀ γ₀ ∈ linSupport α β,
          (-(linDelta α β γ₀ : ℂ)) * linB α β p γ₀
            = (-1 : ℂ) * ((linDelta α β γ₀ : ℂ)
              * linB α β p γ₀)),
      Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_mul_distrib, hPB, hdC, hDisc, hmq, hexp,
      pow_add]
    ring
  unfold linNormVal
  rw [hWeq, hPc]
  ring

end Lindemann
