/-
LindemannSymData.lean — Lindemann lane, Stage 2, file S-1
of the symmetrized re-scope (STAGE2C-RESCOPE-PLAN.md,
2026-12-09). Pin: Lean / Mathlib v4.12.0, box 64190817.
DATA ONLY — no psi, no integer package, no assembly.
The symmetrized data over the exponent set `S`:
the roots of `M` reused from 2C-1 as a finset; tuple
exponents `γ(κ) = Σ_z κ_z • z` over the roots, with
weights `δtuple(κ) = ∏_z b_{κ_z}`; the collapsed weight
`δ(γ)` (preimage sum); the support
`S = {γ : δ(γ) ≠ 0}` — every exponent in `S` carries a
nonzero weight by construction; and the expansion
identity `∏_z B(e^z) = Σ_κ δtuple(κ) • e^{γ(κ)}`, whose
left side vanishes because the factor at `z = α` is
`B(e^α) = B(β) = 0`. Working tree only; no commit, no
push.
-/
import Mathlib
import LindemannInteger
import LindemannBoundC

open Polynomial Finset

namespace Lindemann

/-! ## The roots of `M`, reused from 2C-1 -/

/-- The roots of `M = linM α` in `ℂ`, as a finset
(2C-1's multiset of roots, deduplicated — the roots are
distinct since `M` is separable over `ℚ`). -/
noncomputable def linRoots (α : ℂ) : Finset ℂ :=
  ((linM α).map (Int.castRingHom ℂ)).roots.toFinset

theorem mem_linRoots (α : ℂ) (z : ℂ) :
    z ∈ linRoots α ↔ z ∈ ((linM α).map (Int.castRingHom ℂ)).roots :=
  Multiset.mem_toFinset

/-- `α` itself is among the roots (2C-1: `M(α) = 0`). -/
theorem self_mem_linRoots (hα : IsAlgebraic ℚ α) : α ∈ linRoots α :=
  Multiset.mem_toFinset.2 (mem_roots_linM hα)

/-- The roots of `M` number exactly `d = linD α`. -/
theorem linRoots_card (hα : IsAlgebraic ℚ α) : (linRoots α).card = linD α := by
  have hαint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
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
  have hnodup : (((linM α).map (Int.castRingHom ℂ)).roots).Nodup := by
    rw [hMc, Polynomial.roots_C_mul _ (show (b : ℂ) ≠ 0 by exact_mod_cast hb0)]
    exact Polynomial.nodup_roots
      ((PerfectField.separable_of_irreducible
        (minpoly.irreducible hαint)).map)
  rw [linRoots, Multiset.card_toFinset, hnodup.dedup]
  exact linM_card_roots

/-- The mapped degree of `M`: `natDegree (M_ℂ) = d`. -/
theorem linM_map_natDegree {w : ℂ} (hw : IsAlgebraic ℚ w) :
    ((linM w).map (Int.castRingHom ℂ)).natDegree = linD w := by
  have hf : (Int.castRingHom ℂ) (linM w).leadingCoeff ≠ 0 := by
    have h1 : (linM w).leadingCoeff = linL w := by rw [linL]
    rw [h1, eq_intCast]
    exact_mod_cast linL_ne_zero hw
  rw [natDegree_map_of_leadingCoeff_ne_zero _ hf, linM_natDegree hw]

/-! ## Tuples, exponents, weights -/

/-- An exponent tuple: for each root `z` of `M`, a
multiplicity `κ z ∈ {0, …, n}` where `n = linD β`. -/
abbrev linTuple (α β : ℂ) := linRoots α → Fin (linD β + 1)

/-- The exponent attached to a tuple:
`γ(κ) = Σ_z κ_z • z`. -/
noncomputable def linGamma (α β : ℂ) (κ : linTuple α β) : ℂ :=
  ∑ z : linRoots α, (κ z : ℕ) • (z : ℂ)

/-- The weight of a tuple: `δtuple(κ) = ∏_z b_{κ_z}`,
where `b_k = (linM β).coeff k`. -/
noncomputable def linDeltaTuple (α β : ℂ) (κ : linTuple α β) : ℤ :=
  ∏ z : linRoots α, (linM β).coeff (κ z : ℕ)

/-- The relation factor at `z`: `B(e^z)`, where
`B = linM β` mapped to `ℂ`. -/
noncomputable def linRelFactor (β : ℂ) (z : ℂ) : ℂ :=
  ((linM β).map (Int.castRingHom ℂ)).eval (Complex.exp z)

/-- The relation factor expanded as a sum over
`k = 0, …, n`. -/
theorem linRelFactor_eq_sum (β : ℂ) (hβ : IsAlgebraic ℚ β) (z : ℂ) :
    linRelFactor β z
      = ∑ k : Fin (linD β + 1), ((linM β).coeff (k : ℕ) : ℂ)
          * (Complex.exp z) ^ (k : ℕ) := by
  unfold linRelFactor
  rw [eval_eq_sum_range, linM_map_natDegree hβ,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_map, eq_intCast]

/-- The factor at `z = α` vanishes: it is `B(e^α)`,
and `e^α = β` with `B(β) = 0` (2C-1's
`linM_aeval_eq_zero`). -/
theorem linRelFactor_alpha_eq_zero (α β : ℂ) (h : Complex.exp α = β) :
    linRelFactor β α = 0 := by
  unfold linRelFactor
  rw [h, eval_map, ← algebraMap_int_eq, ← aeval_def]
  exact linM_aeval_eq_zero

/-- **Expansion identity.** The product of the relation
factors over all roots of `M` expands as the weighted
exponential sum over all tuples. -/
theorem prod_relFactor_eq_sum (α β : ℂ) (hβ : IsAlgebraic ℚ β) :
    ∏ z : linRoots α, linRelFactor β (z : ℂ)
      = ∑ κ : linTuple α β, (linDeltaTuple α β κ : ℂ)
          * Complex.exp (linGamma α β κ) := by
  have h1 : ∏ z : linRoots α, linRelFactor β (z : ℂ)
      = ∏ z : linRoots α, ∑ k : Fin (linD β + 1),
          ((linM β).coeff (k : ℕ) : ℂ)
            * (Complex.exp (z : ℂ)) ^ (k : ℕ) :=
    Finset.prod_congr rfl fun z _ => linRelFactor_eq_sum β hβ (z : ℂ)
  rw [h1, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro κ _
  rw [Finset.prod_mul_distrib, linDeltaTuple, linGamma, Int.cast_prod]
  congr 1
  have h2 : ∏ z : linRoots α, (Complex.exp (z : ℂ)) ^ (κ z : ℕ)
      = ∏ z : linRoots α, Complex.exp ((κ z : ℕ) • (z : ℂ)) := by
    apply Finset.prod_congr rfl
    intro z _
    rw [nsmul_eq_mul, ← Complex.exp_nat_mul]
  rw [h2, ← Complex.exp_sum]

/-- The product of relation factors is `0`: the factor
at the root `z = α` vanishes. -/
theorem prod_relFactor_eq_zero (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (h : Complex.exp α = β) :
    ∏ z : linRoots α, linRelFactor β (z : ℂ) = 0 := by
  apply Finset.prod_eq_zero (s := (Finset.univ : Finset (linRoots α)))
    (i := ⟨α, self_mem_linRoots hα⟩) (Finset.mem_univ _)
  exact linRelFactor_alpha_eq_zero α β h

/-! ## The collapsed weight and the support -/

/-- The collapsed weight of an exponent value:
`δ(γ) = Σ_{κ : γ(κ) = γ} δtuple(κ)` (preimage sum). -/
noncomputable def linDelta (α β : ℂ) (γ : ℂ) : ℤ :=
  ∑ κ ∈ Finset.univ.filter (fun κ => linGamma α β κ = γ),
    linDeltaTuple α β κ

/-- The support `S`: the exponent values that occur,
with nonzero collapsed weight. -/
noncomputable def linSupport (α β : ℂ) : Finset ℂ :=
  (Finset.univ.image (linGamma α β)).filter
    (fun γ => linDelta α β γ ≠ 0)

theorem mem_linSupport (α β : ℂ) {γ : ℂ} :
    γ ∈ linSupport α β
      ↔ linDelta α β γ ≠ 0 ∧ ∃ κ : linTuple α β, linGamma α β κ = γ := by
  unfold linSupport
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨κ, -, hκ⟩, hδ⟩
    exact ⟨hδ, κ, hκ⟩
  · rintro ⟨hδ, κ, hκ⟩
    exact ⟨⟨κ, Finset.mem_univ κ, hκ⟩, hδ⟩

/-- **Nonzero weight by construction:** every exponent
in the support has `δ(γ) ≠ 0`. -/
theorem linDelta_ne_zero_of_mem_support (α β : ℂ) {γ : ℂ}
    (hγ : γ ∈ linSupport α β) : linDelta α β γ ≠ 0 :=
  ((mem_linSupport α β).mp hγ).1

/-- The exponential sum over the support equals the
tuple sum (zero-weight exponents drop out, and the
collapsed weights are the fiber sums). -/
theorem sum_support_eq_sum_tuples (α β : ℂ) :
    ∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ) * Complex.exp γ
      = ∑ κ : linTuple α β, (linDeltaTuple α β κ : ℂ)
          * Complex.exp (linGamma α β κ) := by
  have hsub : ∑ γ ∈ (Finset.univ.image (linGamma α β)).filter
        (fun γ => linDelta α β γ ≠ 0),
        (linDelta α β γ : ℂ) * Complex.exp γ
      = ∑ γ ∈ Finset.univ.image (linGamma α β),
          (linDelta α β γ : ℂ) * Complex.exp γ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro γ hγimg hγnot
    have hδ : linDelta α β γ = 0 := by
      by_contra hne
      exact hγnot (Finset.mem_filter.2 ⟨hγimg, hne⟩)
    rw [hδ, Int.cast_zero, zero_mul]
  have hfiber : ∀ γ ∈ Finset.univ.image (linGamma α β),
      (linDelta α β γ : ℂ) * Complex.exp γ
        = ∑ κ ∈ Finset.univ.filter (fun κ => linGamma α β κ = γ),
            (linDeltaTuple α β κ : ℂ)
              * Complex.exp (linGamma α β κ) := by
    intro γ _
    rw [linDelta, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Finset.mem_filter] at hκ
    rw [hκ.2]
  show (∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ) * Complex.exp γ)
    = _
  rw [show linSupport α β
      = (Finset.univ.image (linGamma α β)).filter
          (fun γ => linDelta α β γ ≠ 0) from rfl, hsub,
    Finset.sum_congr rfl hfiber]
  exact Finset.sum_fiberwise_of_maps_to
    (fun κ _ => Finset.mem_image.2 ⟨κ, Finset.mem_univ κ, rfl⟩) _

/-- **The symmetrized vanishing (expEval).** The
Galois-invariant exponential sum over the support is
zero: `Σ_{γ ∈ S} δ(γ) • e^γ = 0`. -/
theorem expEval_eq_zero (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (h : Complex.exp α = β) :
    ∑ γ ∈ linSupport α β, (linDelta α β γ : ℂ) * Complex.exp γ = 0 := by
  rw [sum_support_eq_sum_tuples, ← prod_relFactor_eq_sum α β hβ]
  exact prod_relFactor_eq_zero α β hα h

/-! ## Integrality of the scaled exponents -/

/-- For every tuple `κ`, `ℓ • γ(κ)` is an algebraic
integer: it is a sum of terms `κ_z • (ℓ • z)`, each
integral by 2C-3's root integrality. -/
theorem linL_mul_gamma_isIntegral (α β : ℂ) (hα : IsAlgebraic ℚ α)
    (κ : linTuple α β) :
    IsIntegral ℤ ((linL α : ℂ) * linGamma α β κ) := by
  have hterm : (linL α : ℂ) * linGamma α β κ
      = ∑ z : linRoots α, (κ z : ℕ) • ((linL α : ℂ) * (z : ℂ)) := by
    rw [linGamma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hterm]
  refine IsIntegral.sum _ fun z _ => ?_
  exact (linL_mul_isIntegral_of_mem_roots hα (z : ℂ)
    ((mem_linRoots α (z : ℂ)).1 z.2)).nsmul (κ z : ℕ)

/-- Hence `ℓ • γ` is an algebraic integer for every
`γ` in the support. -/
theorem linL_mul_isIntegral_of_mem_support (α β : ℂ)
    (hα : IsAlgebraic ℚ α) {γ : ℂ} (hγ : γ ∈ linSupport α β) :
    IsIntegral ℤ ((linL α : ℂ) * γ) := by
  obtain ⟨-, κ, hκ⟩ := (mem_linSupport α β).mp hγ
  rw [← hκ]
  exact linL_mul_gamma_isIntegral α β hα κ

end Lindemann
