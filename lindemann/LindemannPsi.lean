/-
LindemannPsi.lean — Lindemann lane, Stage 2, file 2C-2.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
The polynomial package for the Lindemann build
(STAGE2C-PLAN.md): `ψ_k = k^d · M(x/k) ∈ ℤ[X]`, defined
coefficient-wise; its factorization over `ℂ` as
`ℓ • ∏_{z ∈ roots} (X - k·z)`; the Hermite polynomial
`g = X^{p-1} ∏_{k=1}^n ψ_k^p` and its derivative sum `F`;
the node divisibility `(X - k·β)^p ∣ g` over `ℂ` for
every root `β` of `M`, and the vanishing of the first
`p` derivatives of `g` at the nodes. Imports File 2C-1.
Working tree only; no commit, no push.
-/
import Mathlib
import LindemannData

open Polynomial

namespace Lindemann

/-- Scaling of elementary symmetric functions:
`esymm (s.map (c * ·)) n = c^n * esymm s n`. -/
theorem esymm_map_mul_left (s : Multiset ℂ) (c : ℂ) (n : ℕ) :
    (s.map (fun z => c * z)).esymm n = c ^ n * s.esymm n := by
  have hprod : ∀ t : Multiset ℂ,
      (t.map (fun z => c * z)).prod = c ^ (Multiset.card t) * t.prod := by
    intro t
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.prod_cons,
        Multiset.card_cons, pow_succ]
      ring
  rw [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  have hmap : (s.powersetCard n).map (Multiset.prod ∘ Multiset.map (fun z => c * z))
      = (s.powersetCard n).map (fun t => c ^ n * t.prod) := by
    apply Multiset.map_congr rfl
    intro t ht
    have hcard : Multiset.card t = n := (Multiset.mem_powersetCard.mp ht).2
    show (t.map (fun z => c * z)).prod = c ^ n * t.prod
    rw [hprod, hcard]
  rw [hmap]
  show ((s.powersetCard n).map (fun t => c ^ n * t.prod)).sum
    = c ^ n * ((s.powersetCard n).map Multiset.prod).sum
  exact Multiset.sum_map_mul_left

/-- The polynomial `ψ_k = k^d · M(x/k) ∈ ℤ[X]`, defined
coefficient-wise: `ψ_k.coeff j = M.coeff j · k^{d-j}`. -/
noncomputable def linPsi (α : ℂ) (k : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (linD α + 1),
    C ((linM α).coeff j * (k : ℤ) ^ (linD α - j)) * X ^ j

/-- The coefficients of `ψ_k`. -/
theorem linPsi_coeff (α : ℂ) (k : ℕ) (j : ℕ) :
    (linPsi α k).coeff j
      = if j ≤ linD α then (linM α).coeff j * (k : ℤ) ^ (linD α - j) else 0 := by
  rw [linPsi, finset_sum_coeff]
  by_cases hj : j ≤ linD α
  · rw [if_pos hj, Finset.sum_eq_single j]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hij
      rw [coeff_C_mul_X_pow, if_neg (fun h => hij h.symm)]
    · intro hjmem
      exact absurd hjmem (by simp [Finset.mem_range]; omega)
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [coeff_C_mul_X_pow, if_neg (by omega : ¬ j = i)]

/-- `natDegree ψ_k ≤ d`. -/
theorem linPsi_natDegree_le (α : ℂ) (k : ℕ) :
    (linPsi α k).natDegree ≤ linD α := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [linPsi_coeff, if_neg (by omega : ¬ m ≤ linD α)]

/-- `ψ_k ≠ 0`: its `d`-th coefficient is `ℓ ≠ 0`. -/
theorem linPsi_ne_zero (hα : IsAlgebraic ℚ α) (k : ℕ) : linPsi α k ≠ 0 := by
  intro h
  have h1 : (linPsi α k).coeff (linD α) = 0 := by rw [h]; simp
  rw [linPsi_coeff, if_pos le_rfl] at h1
  have hℓc : (linM α).coeff (linD α) = linL α := by
    rw [linL, leadingCoeff, linM_natDegree hα]
  rw [hℓc] at h1
  simp at h1
  exact linL_ne_zero hα h1

/-- The factorization of `ψ_k` over `ℂ`:
`ψ_k = ℓ • ∏_{z ∈ roots of M} (X - k·z)`. -/
theorem linPsi_map (hα : IsAlgebraic ℚ α) (k : ℕ) :
    (linPsi α k).map (Int.castRingHom ℂ)
      = C (linL α : ℂ) * (((linM α).map (Int.castRingHom ℂ)).roots.map
          fun z => X - C ((k : ℂ) * z)).prod := by
  classical
  set Mc := (linM α).map (Int.castRingHom ℂ) with hMcdef
  have hcard : Multiset.card Mc.roots = linD α := linM_card_roots
  have hℓc : (linM α).coeff (linD α) = linL α := by
    rw [linL, leadingCoeff, linM_natDegree hα]
  have hnat : Mc.natDegree = linD α := by
    have hf : (Int.castRingHom ℂ) (linM α).leadingCoeff ≠ 0 := by
      have h1 : (linM α).leadingCoeff = linL α := by
        rw [leadingCoeff, linM_natDegree hα]; exact hℓc
      rw [h1, eq_intCast]
      exact Int.cast_ne_zero.mpr (linL_ne_zero hα)
    rw [hMcdef, natDegree_map_of_leadingCoeff_ne_zero _ hf, linM_natDegree hα]
  have hcoeff : ∀ n, Mc.coeff n = ((linM α).coeff n : ℂ) := by
    intro n
    rw [hMcdef, coeff_map, eq_intCast]
  have hMc : Mc = C (linL α : ℂ) * (Mc.roots.map fun z => X - C z).prod := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Mc) (by
      rw [hnat]; exact hcard)
    conv_lhs => rw [← h]
    congr 1
    rw [leadingCoeff, hnat, hcoeff, hℓc]
  apply Polynomial.ext
  intro j
  rw [coeff_map, linPsi_coeff]
  by_cases hj : j ≤ linD α
  · rw [if_pos hj, coeff_C_mul]
    have hP : (Mc.roots.map fun z => X - C ((k : ℂ) * z))
        = ((Mc.roots.map fun z => -((k : ℂ) * z)).map fun w => X + C w) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro z _
      simp [sub_eq_add_neg]
    rw [hP, Multiset.prod_X_add_C_coeff _ (by
      rw [Multiset.card_map, hcard]; exact hj), Multiset.card_map, hcard]
    have hmap2 : (Mc.roots.map fun z => -((k : ℂ) * z))
        = (Mc.roots.map fun z => -z).map (fun w => (k : ℂ) * w) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro z _
      simp [mul_neg]
    rw [hmap2, esymm_map_mul_left]
    have hQ : ((Mc.roots.map fun z => X - C z).prod).coeff j
        = (Mc.roots.map fun z => -z).esymm (linD α - j) := by
      have hQ' : (Mc.roots.map fun z => X - C z)
          = ((Mc.roots.map fun z => -z).map fun w => X + C w) := by
        rw [Multiset.map_map]
        apply Multiset.map_congr rfl
        intro z _
        simp [sub_eq_add_neg]
      rw [hQ', Multiset.prod_X_add_C_coeff _ (by
        rw [Multiset.card_map, hcard]; exact hj), Multiset.card_map, hcard]
    have hMj : ((linM α).coeff j : ℂ)
        = (linL α : ℂ) * (Mc.roots.map fun z => -z).esymm (linD α - j) := by
      have h1 : Mc.coeff j
          = (linL α : ℂ) * ((Mc.roots.map fun z => X - C z).prod).coeff j := by
        conv_lhs => rw [hMc]
        rw [coeff_C_mul]
      rw [hQ] at h1
      rw [hcoeff] at h1
      exact h1
    have hcast : (Int.castRingHom ℂ) ((linM α).coeff j * (k : ℤ) ^ (linD α - j))
        = (((linM α).coeff j * (k : ℤ) ^ (linD α - j) : ℤ) : ℂ) := rfl
    rw [hcast]
    push_cast
    rw [hMj]
    ring
  · rw [if_neg hj, coeff_C_mul]
    have hPdeg : ((Mc.roots.map fun z => X - C ((k : ℂ) * z)).prod).natDegree
        ≤ linD α := by
      refine le_trans (natDegree_multiset_prod_le _) ?_
      have h1 : ((Mc.roots.map fun z => X - C ((k : ℂ) * z)).map natDegree)
          = Mc.roots.map (fun _ => 1) := by
        rw [Multiset.map_map]
        apply Multiset.map_congr rfl
        intro z _
        simp only [Function.comp_apply, natDegree_X_sub_C]
      have hsum1 : ∀ s : Multiset ℂ, (s.map (fun _ => (1 : ℕ))).sum
          = Multiset.card s := by
        intro s
        induction s using Multiset.induction with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons,
            add_comm]
      rw [h1, hsum1]
      exact le_of_eq hcard
    rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < j)]
    simp

/-- The degree bound `D = (p - 1) + n * d * p` for `g`. -/
noncomputable def linDeg (α : ℂ) (n p : ℕ) : ℕ := (p - 1) + n * linD α * p

/-- The Hermite polynomial `g = X^{p-1} ∏_{k=1}^n ψ_k^p ∈ ℤ[X]`. -/
noncomputable def linG (α : ℂ) (n p : ℕ) : ℤ[X] :=
  X ^ (p - 1) * ∏ k ∈ Finset.Icc 1 n, (linPsi α k) ^ p

/-- `F = ∑_{j ≤ D} g^{(j)}`, the Hermite derivative sum. -/
noncomputable def linF (α : ℂ) (n p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (linDeg α n p + 1), derivative^[j] (linG α n p)

/-- `g ≠ 0`. -/
theorem linG_ne_zero (hα : IsAlgebraic ℚ α) (n p : ℕ) : linG α n p ≠ 0 := by
  rw [linG]
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact pow_ne_zero _ (linPsi_ne_zero hα k)

/-- `natDegree g ≤ D`. -/
theorem linG_natDegree_le (α : ℂ) (n p : ℕ) :
    (linG α n p).natDegree ≤ linDeg α n p := by
  rw [linG, linDeg]
  refine le_trans natDegree_mul_le ?_
  refine le_trans (add_le_add (le_of_eq (natDegree_X_pow _)) (natDegree_prod_le (Finset.Icc 1 n) (fun k => (linPsi α k) ^ p))) ?_
  refine le_trans (add_le_add_left (Finset.sum_le_sum (fun k _ =>
    le_trans natDegree_pow_le (Nat.mul_le_mul_left p
      (linPsi_natDegree_le α k)))) _) ?_
  rw [Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, smul_eq_mul]
  exact le_of_eq (by congr 1; ring)

/-- The image of `g` over `ℂ`. -/
theorem linG_map (α : ℂ) (n p : ℕ) :
    (linG α n p).map (Int.castRingHom ℂ)
      = X ^ (p - 1) * ∏ k ∈ Finset.Icc 1 n,
          ((linPsi α k).map (Int.castRingHom ℂ)) ^ p := by
  rw [linG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  congr 1
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [Polynomial.map_pow]

/-- Iterated derivatives commute with the cast to `ℂ`. -/
theorem iterate_derivative_map_intCast (q : ℤ[X]) (j : ℕ) :
    (derivative^[j] q).map (Int.castRingHom ℂ)
      = derivative^[j] (q.map (Int.castRingHom ℂ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      Polynomial.derivative_map]

/-- The image of `F` over `ℂ`. -/
theorem linF_map (α : ℂ) (n p : ℕ) :
    (linF α n p).map (Int.castRingHom ℂ)
      = ∑ j ∈ Finset.range (linDeg α n p + 1),
          derivative^[j] ((linG α n p).map (Int.castRingHom ℂ)) := by
  rw [linF, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact iterate_derivative_map_intCast _ _

/-- Node divisibility: for every root `β` of `M` and
`1 ≤ k ≤ n`, `(X - k·β)^p` divides `g` over `ℂ`. -/
theorem linG_node_pow_dvd (hα : IsAlgebraic ℚ α) (β : ℂ)
    (hβ : β ∈ ((linM α).map (Int.castRingHom ℂ)).roots) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 n) (p : ℕ) :
    (X - C ((k : ℂ) * β)) ^ p ∣ (linG α n p).map (Int.castRingHom ℂ) := by
  have h1 : (X - C ((k : ℂ) * β))
      ∣ (((linM α).map (Int.castRingHom ℂ)).roots.map
          fun z => X - C ((k : ℂ) * z)).prod := by
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem
      (Multiset.mem_map.mpr ⟨β, hβ, rfl⟩)
    rw [ht, Multiset.prod_cons]
    exact dvd_mul_right _ _
  have h2 : (X - C ((k : ℂ) * β)) ^ p
      ∣ ((linPsi α k).map (Int.castRingHom ℂ)) ^ p := by
    apply pow_dvd_pow_of_dvd
    rw [linPsi_map hα]
    exact dvd_mul_of_dvd_right h1 _
  rw [linG_map]
  exact dvd_trans h2 (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hk) _)

/-- Vanishing at the nodes: for `j < p`, the `j`-th
derivative of `g` vanishes at `k·β`. -/
theorem linG_derivative_eval_eq_zero (hα : IsAlgebraic ℚ α) (β : ℂ)
    (hβ : β ∈ ((linM α).map (Int.castRingHom ℂ)).roots) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 n) (j : ℕ) (hj : j < p) :
    (derivative^[j] ((linG α n p).map (Int.castRingHom ℂ))).eval
      ((k : ℂ) * β) = 0 := by
  have hg0 : (linG α n p).map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℂ)) :=
      Polynomial.map_injective _ (by
        rw [Int.coe_castRingHom]; exact Int.cast_injective)
    have h0 : linG α n p = 0 := hinj (by rw [Polynomial.map_zero]; exact h)
    exact linG_ne_zero hα n p h0
  have hle : p ≤ ((linG α n p).map (Int.castRingHom ℂ)).rootMultiplicity
      ((k : ℂ) * β) := by
    rw [le_rootMultiplicity_iff hg0]
    exact linG_node_pow_dvd hα β hβ k hk p
  exact isRoot_iterate_derivative_of_lt_rootMultiplicity
    (lt_of_lt_of_le hj hle)

end Lindemann
