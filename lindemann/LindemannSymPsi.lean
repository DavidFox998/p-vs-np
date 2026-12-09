/-
LindemannSymPsi.lean — Lindemann lane, Stage 2, file S-2
of the symmetrized re-scope (STAGE2C-RESCOPE-PLAN.md,
2026-12-09). Pin: Lean / Mathlib v4.12.0, box 64190817.
The auxiliary polynomial over the support `S` (S-1):
for a distinguished exponent `γ₀`,
`f = (X - γ₀)^{p-1} • ∏_{γ ∈ S \ {γ₀}} (X - γ)^p ∈ ℂ[X]`,
its nonvanishing, degree bound, multiplicity vanishing
at the support points, and the residue value
`(f^{(p-1)})(γ₀) = (p-1)! • ∏_{γ ≠ γ₀} (γ₀ - γ)^p`.
No integer package, no assembly. Working tree only;
no commit, no push.
-/
import Mathlib
import LindemannSymData

open Polynomial Finset

namespace Lindemann

/-- The auxiliary polynomial at the distinguished
exponent `γ₀`: multiplicity `p - 1` at `γ₀`,
multiplicity `p` at every other support point. -/
noncomputable def linAux (α β : ℂ) (p : ℕ) (γ₀ : ℂ) : ℂ[X] :=
  (X - C γ₀) ^ (p - 1)
    * ∏ γ ∈ (linSupport α β).erase γ₀, (X - C γ) ^ p

/-- The derivative-sum package of the auxiliary
polynomial (2C-4's `linFC`). -/
noncomputable def linAuxF (α β : ℂ) (p : ℕ) (γ₀ : ℂ) : ℂ[X] :=
  linFC (linAux α β p γ₀)

theorem linAux_ne_zero (α β : ℂ) (p : ℕ) (γ₀ : ℂ) :
    linAux α β p γ₀ ≠ 0 := by
  unfold linAux
  apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero γ₀))
  rw [Finset.prod_ne_zero_iff]
  intro γ _
  exact pow_ne_zero _ (X_sub_C_ne_zero γ)

/-- Degree bound: `deg f ≤ (p - 1) + |S| • p`. -/
theorem linAux_natDegree_le (α β : ℂ) (p : ℕ) (γ₀ : ℂ) :
    (linAux α β p γ₀).natDegree
      ≤ (p - 1) + (linSupport α β).card * p := by
  unfold linAux
  refine natDegree_mul_le.trans ?_
  have h1 : ((X - C γ₀) ^ (p - 1) : ℂ[X]).natDegree ≤ p - 1 := by
    refine natDegree_pow_le.trans ?_
    rw [natDegree_X_sub_C]
    simp
  have h2 : (∏ γ ∈ (linSupport α β).erase γ₀,
      ((X - C γ) ^ p : ℂ[X])).natDegree
      ≤ (linSupport α β).card * p := by
    have hsum : ∑ γ ∈ (linSupport α β).erase γ₀,
        ((X - C γ) ^ p : ℂ[X]).natDegree
        ≤ ∑ _γ ∈ (linSupport α β).erase γ₀, p :=
      Finset.sum_le_sum fun _γ _ => by
        refine natDegree_pow_le.trans ?_
        rw [natDegree_X_sub_C]
        simp
    refine (natDegree_prod_le _ _).trans (hsum.trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right p Finset.card_erase_le
  exact Nat.add_le_add h1 h2

/-- Iterated derivative of a shifted power:
`((X - a)^n)^{(j)} = (descFactorial n j) • (X - a)^{n-j}`
for `j ≤ n`. -/
theorem iterate_derivative_X_sub_C_pow (a : ℂ) (n : ℕ) :
    ∀ j : ℕ, j ≤ n →
      derivative^[j] ((X - C a) ^ n)
        = C ((n.descFactorial j : ℕ) : ℂ) * (X - C a) ^ (n - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Function.iterate_zero, id_eq, Nat.descFactorial_zero,
      Nat.cast_one, C.map_one, one_mul, Nat.sub_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ n := by omega
    rw [Function.iterate_succ_apply', ih hj']
    have hderiv : derivative ((X - C a) ^ (n - j))
        = C ((n - j : ℕ) : ℂ) * (X - C a) ^ (n - j - 1) := by
      rw [derivative_pow, derivative_X_sub_C, mul_one]
    have hcast : ((n.descFactorial (j + 1) : ℕ) : ℂ)
        = ((n.descFactorial j : ℕ) : ℂ) * ((n - j : ℕ) : ℂ) := by
      rw [Nat.descFactorial_succ]
      push_cast
      ring
    rw [derivative_mul, derivative_C, zero_mul, zero_add, hderiv,
      ← mul_assoc, ← C.map_mul, hcast,
      show n - j - 1 = n - (j + 1) by omega]

/-- The `(p - 1)`-st power of `X - γ₀` divides `f`. -/
theorem X_sub_C_pow_dvd_linAux_self (α β : ℂ) (p : ℕ) (γ₀ : ℂ) :
    (X - C γ₀) ^ (p - 1) ∣ linAux α β p γ₀ :=
  Dvd.intro _ rfl

/-- For `γ ∈ S`, `γ ≠ γ₀`, the `p`-th power of
`X - γ` divides `f`. -/
theorem X_sub_C_pow_dvd_linAux_of_ne (α β : ℂ) (p : ℕ) (γ₀ γ : ℂ)
    (hγ : γ ∈ linSupport α β) (hne : γ ≠ γ₀) :
    (X - C γ) ^ p ∣ linAux α β p γ₀ := by
  unfold linAux
  refine dvd_mul_of_dvd_right ?_ _
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne, hγ⟩)

/-- Multiplicity at the distinguished point:
`rootMultiplicity γ₀ f ≥ p - 1` (for `γ₀ ∈ S`). -/
theorem linAux_le_rootMultiplicity_self (α β : ℂ) (p : ℕ)
    (γ₀ : ℂ) :
    p - 1 ≤ (linAux α β p γ₀).rootMultiplicity γ₀ :=
  (le_rootMultiplicity_iff (linAux_ne_zero α β p γ₀)).2
    (X_sub_C_pow_dvd_linAux_self α β p γ₀)

/-- Multiplicity at the other support points:
`rootMultiplicity γ f ≥ p` (for `γ ∈ S`, `γ ≠ γ₀`). -/
theorem linAux_le_rootMultiplicity_of_ne (α β : ℂ) (p : ℕ)
    (γ₀ γ : ℂ) (hγ : γ ∈ linSupport α β) (hne : γ ≠ γ₀) :
    p ≤ (linAux α β p γ₀).rootMultiplicity γ :=
  (le_rootMultiplicity_iff (linAux_ne_zero α β p γ₀)).2
    (X_sub_C_pow_dvd_linAux_of_ne α β p γ₀ γ hγ hne)

/-- Vanishing at the distinguished point: the first
`p - 1` derivatives of `f` vanish at `γ₀`. -/
theorem linAux_derivative_eval_eq_zero_self (α β : ℂ) (p : ℕ)
    (γ₀ : ℂ) (j : ℕ) (hj : j < p - 1) :
    (derivative^[j] (linAux α β p γ₀)).eval γ₀ = 0 :=
  Polynomial.IsRoot.def.1
    (isRoot_iterate_derivative_of_lt_rootMultiplicity
      (lt_of_lt_of_le hj (linAux_le_rootMultiplicity_self α β p γ₀)))

/-- Vanishing at the other support points: the first
`p` derivatives of `f` vanish at `γ`. -/
theorem linAux_derivative_eval_eq_zero_of_ne (α β : ℂ) (p : ℕ)
    (γ₀ γ : ℂ) (hγ : γ ∈ linSupport α β) (hne : γ ≠ γ₀)
    (j : ℕ) (hj : j < p) :
    (derivative^[j] (linAux α β p γ₀)).eval γ = 0 :=
  Polynomial.IsRoot.def.1
    (isRoot_iterate_derivative_of_lt_rootMultiplicity
      (lt_of_lt_of_le hj
        (linAux_le_rootMultiplicity_of_ne α β p γ₀ γ hγ hne)))

/-- **Residue value at the distinguished point:**
`(f^{(p-1)})(γ₀) = (p-1)! • ∏_{γ ∈ S \ {γ₀}} (γ₀ - γ)^p`.
(Leibniz: only the term differentiating
`(X - γ₀)^{p-1}` exactly `p - 1` times survives.) -/
theorem linAux_iterate_derivative_eval_self (α β : ℂ) (p : ℕ)
    (γ₀ : ℂ) (hp : 1 ≤ p) :
    (derivative^[p - 1] (linAux α β p γ₀)).eval γ₀
      = ((Nat.factorial (p - 1) : ℕ) : ℂ)
        * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p := by
  unfold linAux
  have hsp : (p - 1).succ = p := by omega
  rw [iterate_derivative_mul, hsp, eval_finset_sum]
  have hterm : ∀ k ∈ Finset.range p,
      (((p - 1).choose k
        • (derivative^[p - 1 - k] ((X - C γ₀) ^ (p - 1))
          * derivative^[k] (∏ γ ∈ (linSupport α β).erase γ₀,
              (X - C γ) ^ p))).eval γ₀)
      = if k = 0 then ((Nat.factorial (p - 1) : ℕ) : ℂ)
          * ∏ γ ∈ (linSupport α β).erase γ₀, (γ₀ - γ) ^ p
        else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, ← Nat.cast_smul_eq_nsmul ℂ, Polynomial.eval_smul,
        smul_eq_mul, eval_mul, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero, Function.iterate_zero, id_eq]
      congr 1
      · rw [iterate_derivative_X_sub_C_pow γ₀ (p - 1) (p - 1)
          (le_refl _), Nat.sub_self, pow_zero, mul_one, eval_C,
          Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_self,
          mul_one]
      · rw [eval_prod]
        apply Finset.prod_congr rfl
        intro γ _
        rw [eval_pow, eval_sub, eval_X, eval_C]
    · rw [if_neg hk0, ← Nat.cast_smul_eq_nsmul ℂ, Polynomial.eval_smul,
        smul_eq_mul, eval_mul]
      have hku : (derivative^[p - 1 - k] ((X - C γ₀) ^ (p - 1))).eval γ₀
          = 0 := by
        rw [iterate_derivative_X_sub_C_pow γ₀ (p - 1) (p - 1 - k)
          (by omega), eval_mul, eval_C, eval_pow, eval_sub, eval_X,
          eval_C, sub_self,
          zero_pow (by omega : (p - 1) - (p - 1 - k) ≠ 0), mul_zero]
      rw [hku, zero_mul, mul_zero]
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl]
  · intro k _ hk0
    rw [if_neg hk0]
  · intro h0
    exact absurd (Finset.mem_range.2 hp) h0

end Lindemann
