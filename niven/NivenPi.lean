-- NivenPi.lean — Niven lane, File 3 of 3.
-- Lean v4.12.0 + Mathlib commit 809c3fb3b5c8f5d7dace56e200b426187516535a.
-- The contradiction: F_N(0) + F_N(π) is a positive integer (File 1
-- integrality through File 2's F) and equals the integral, which
-- lies in (0, 1) for the N chosen from File 2. No such integer
-- exists, so π is irrational — proved from scratch at this pin,
-- where Mathlib has no irrational_pi.
-- Name: irrational_pi_v4120 — not the Mathlib name, by design.
-- Gate: Axiom-Zero. No axiom declarations, no sorry, no native_decide.

import Mathlib
import NivenPoly
import NivenIntegral

open Real Finset

/-- A finite sum of integer-valued terms is integer-valued. -/
theorem exists_int_of_sum_int {s : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ k ∈ s, ∃ z : ℤ, g k = (z : ℝ)) :
    ∃ z : ℤ, ∑ k ∈ s, g k = (z : ℝ) := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert ha ih =>
      rename_i k s
      obtain ⟨z1, hz1⟩ := hg k (Finset.mem_insert_self k s)
      obtain ⟨z2, hz2⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      exact ⟨z1 + z2, by rw [Finset.sum_insert ha, hz1, hz2]; push_cast; ring⟩

/-- F_N at an endpoint is an integer: an alternating sum of the
    integer derivatives from File 1. -/
theorem nivenFsum_int_at_endpoint (a b N : ℕ) (hπ : (a : ℝ) = (b : ℝ) * π)
    (y : ℝ) (hy : y = 0 ∨ y = π) :
    ∃ z : ℤ, nivenFsum a b N y = (z : ℝ) := by
  unfold nivenFsum
  apply exists_int_of_sum_int
  intro k _
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (deriv^[2 * k] (nivenF a b N)) y = (z : ℝ) := by
    rcases hy with rfl | rfl
    · exact (nivenF_deriv_int a b N hπ (2 * k)).1
    · exact (nivenF_deriv_int a b N hπ (2 * k)).2
  exact ⟨(-1) ^ k * z, by rw [hz]; push_cast; ring⟩

/-- **Niven's theorem at the v4.12.0 pin**: π is irrational,
    proved from scratch (Niven 1947). -/
theorem irrational_pi_v4120 : Irrational π := by
  intro h
  obtain ⟨q, hq⟩ := h
  -- π > 0, so q > 0; write π = a / b with a = q.num.toNat, b = q.den.
  have hqpos : 0 < q := by
    have h1 : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact Real.pi_pos
    exact_mod_cast h1
  have hnum : 0 < q.num := Rat.num_pos.mpr hqpos
  have ha : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast (n := q.num.toNat), Int.toNat_of_nonneg hnum.le]
  have hb : (0 : ℝ) < (q.den : ℝ) := by
    have h3 : 0 < q.den := q.den_pos
    exact_mod_cast h3
  have hπ : (q.num.toNat : ℝ) = (q.den : ℝ) * π := by
    have h2 : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden' : (q.den : ℝ) ≠ 0 := ne_of_gt hb
    have h4 : ((q.num : ℚ) / (q.den : ℚ) : ℝ) = (q : ℝ) := by exact_mod_cast h2
    push_cast at h4
    rw [div_eq_iff hden'] at h4
    rw [hq] at h4
    rw [ha]
    linarith [h4]
  -- Choose N with the integral < 1 (File 2).
  obtain ⟨N, _hN1, hNlt⟩ := niven_integral_lt_one q.num.toNat q.den 0 hb hπ
  -- The integral equals F_N(0) + F_N(π) (File 2), which is positive.
  have hident := niven_integral_identity q.num.toNat q.den N
  have hpos := niven_integral_pos q.num.toNat q.den N hb hπ
  -- And F_N(0) + F_N(π) is an integer (File 1 through File 2's F).
  obtain ⟨m0, hm0⟩ := nivenFsum_int_at_endpoint q.num.toNat q.den N hπ 0 (Or.inl rfl)
  obtain ⟨m1, hm1⟩ := nivenFsum_int_at_endpoint q.num.toNat q.den N hπ π (Or.inr rfl)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, nivenFsum q.num.toNat q.den N 0
      + nivenFsum q.num.toNat q.den N π = (m : ℝ) :=
    ⟨m0 + m1, by rw [hm0, hm1]; push_cast; ring⟩
  -- So (m : ℝ) is the integral: 0 < m < 1 in ℝ, hence in ℤ. Absurd.
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    rw [← hm, ← hident]
    exact hpos
  have hmlt : (m : ℝ) < 1 := by
    rw [← hm, ← hident]
    exact hNlt
  have hm0' : 0 < m := by exact_mod_cast hmpos
  have hm1' : m < 1 := by exact_mod_cast hmlt
  omega
