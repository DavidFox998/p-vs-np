import Mathlib

/-!
# Lean Brick 2 (Corrected) — the Kolel Twist Rule

The Kolel neighbour of `n` is `n + 1` or `n - 1`. The signed Kolel paper's
§7 question — does trailing-run length predict dangerous vs benign — was
answered first by measurement (71,680 neighbour pairs at widths 11/12/16,
banked in `kolel_measurement_table.csv`, SHA-256 18455956…):

- The Hamming rules as written are TRUE: `hamming n (n+1) = trailingOnes n + 1`,
  `hamming n (n-1) = trailingZeros n + 1`, 0 failures.
- The OR rule as written (restoration ⟺ trailing-run = 1) is FALSE: it fails
  on 53,760 of 71,680 pairs. That statement is dead; it is not proved here
  and is not revived anywhere.
- The corrected rule, with twist length `t := run + 1` (the number of bits
  the Kolel move flips), holds on all 71,680 pairs: restoration ⟺ t = 1.

This brick proves the corrected statements only. Erratum to the signed
paper: `KOLEL-PAPER-ERRATUM.md` in this directory.

Definitions: `trailingOnes n` is the least bit position at which `n` has a
0 (testBit foundation, same as Brick 1). `trailingZeros n` is defined as
`trailingOnes (n - 1)`; for `n ≥ 1` it is the least bit position at which
`n` has a 1. The only `t` in this brick is the twist length `run + 1`.

This brick does NOT prove P ≠ NP or P = NP. It is a bit-arithmetic fact
about Kolel neighbours, cited by Brick 1's Defect #4 repair: a dangerous
Kolel neighbour (twist 1) is Hamming-1 and OR-restoring, so an OR-only
partner test admits it; `Sphenic b` is what excludes it.
-/

namespace KolelBrick

/-- A natural is sphenic if it is the product of three distinct primes.
(Copied from Brick 1 — needed for the 1280 corollary.) -/
def Sphenic (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r

/-- Popcount: the number of set bits of `n` (Brick 1 foundation). -/
def popcount (n : ℕ) : ℕ :=
  (Finset.filter (fun i => n.testBit i = true) (Finset.range (n + 1))).card

/-- Hamming distance: popcount of the XOR. -/
def hamming (a b : ℕ) : ℕ := popcount (a ^^^ b)

/-- A set bit of `n` lies below `n + 1`. (Brick 1.) -/
lemma lt_succ_of_testBit {n i : ℕ} (h : n.testBit i = true) : i < n + 1 := by
  by_contra hc
  push_neg at hc
  have h2 : n < 2 ^ i := by
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow (n + 1)
    have h3 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hc
    omega
  rw [Nat.testBit_eq_false_of_lt h2] at h
  simp at h

/-- Popcount measured on any range that covers all set bits. (Brick 1.) -/
lemma popcount_filter_eq (n k : ℕ) (hk : ∀ i, n.testBit i = true → i < k) :
    popcount n = (Finset.filter (fun i => n.testBit i = true) (Finset.range k)).card := by
  unfold popcount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact ⟨hk i h, h⟩
  · rintro ⟨-, h⟩; exact ⟨lt_succ_of_testBit h, h⟩

lemma popcount_two_pow (i : ℕ) : popcount (2 ^ i) = 1 := by
  rw [popcount_filter_eq (2 ^ i) (i + 1) (by
    intro m hm
    rw [Nat.testBit_two_pow] at hm
    simp at hm
    omega)]
  have hset : Finset.filter (fun m => (2 ^ i).testBit m = true) (Finset.range (i + 1)) = {i} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro ⟨-, h⟩; exact h.symm
    · intro h; exact ⟨by omega, h.symm⟩
  rw [hset, Finset.card_singleton]

/-- Prime dividing a prime is equal to it. (Brick 1.) -/
lemma eq_of_dvd_prime {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (h : ℓ ∣ p) :
    ℓ = p := by
  have h2 := hℓ.two_le
  rcases (Nat.dvd_prime hp).mp h with h1 | h1
  · omega
  · exact h1

/-- If `m` has at most two distinct prime divisors, it is not sphenic.
(Brick 1.) -/
lemma not_sphenic_of_prime_divisors_le2 {m u v : ℕ}
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ = u ∨ ℓ = v) : ¬ Sphenic m := by
  rintro ⟨p, q, r, hp, hq, hr, hpq, hqr, hm⟩
  have hpm : p ∣ m := ⟨q * r, by rw [hm]; ring⟩
  have hqm : q ∣ m := ⟨p * r, by rw [hm]; ring⟩
  have hrm : r ∣ m := ⟨p * q, by rw [hm]; ring⟩
  rcases h p hp hpm with h1 | h1 <;> rcases h q hq hqm with h2 | h2 <;>
    rcases h r hr hrm with h3 | h3 <;> omega

/-- Every natural has a zero bit. -/
lemma exists_testBit_false (n : ℕ) : ∃ k, n.testBit k = false :=
  ⟨n + 1, Nat.testBit_eq_false_of_lt (lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow (n + 1)))⟩

/-- Trailing ones of `n`: the least bit position at which `n` has a 0.
Equivalently the length of the run of 1s at the bottom of `n`. -/
noncomputable def trailingOnes (n : ℕ) : ℕ := Nat.find (exists_testBit_false n)

/-- Trailing zeros of `n`, defined through the `n - 1` neighbour: for
`n ≥ 1` this is the least bit position at which `n` has a 1, i.e. the
length of the run of 0s at the bottom of `n`. -/
noncomputable def trailingZeros (n : ℕ) : ℕ := trailingOnes (n - 1)

lemma trailingOnes_spec (n : ℕ) : n.testBit (trailingOnes n) = false :=
  Nat.find_spec (exists_testBit_false n)

lemma trailingOnes_min {n i : ℕ} (h : i < trailingOnes n) : n.testBit i = true := by
  have h2 := Nat.find_min (exists_testBit_false n) h
  cases hb : n.testBit i with
  | false => exact absurd hb h2
  | true => rfl

/-- `Nat.find` equals a value that satisfies the predicate and is minimal. -/
lemma find_eq_of {p : ℕ → Prop} [DecidablePred p] (H : ∃ k, p k) {k : ℕ}
    (hk : p k) (hmin : ∀ i < k, ¬ p i) : Nat.find H = k := by
  apply le_antisymm (Nat.find_min' H hk)
  by_contra hc
  push_neg at hc
  exact hmin _ hc (Nat.find_spec H)

lemma trailingOnes_1419 : trailingOnes 1419 = 2 := by
  unfold trailingOnes
  apply find_eq_of _ (by decide)
  intro i hi
  interval_cases i <;> decide

lemma trailingOnes_1024 : trailingOnes 1024 = 0 := by
  unfold trailingOnes
  apply find_eq_of _ (by decide)
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

lemma trailingOnes_1025 : trailingOnes 1025 = 1 := by
  unfold trailingOnes
  apply find_eq_of _ (by decide)
  intro i hi
  interval_cases i <;> decide

lemma trailingOnes_1280 : trailingOnes 1280 = 0 := by
  unfold trailingOnes
  apply find_eq_of _ (by decide)
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

lemma trailingZeros_1281 : trailingZeros 1281 = 0 := by
  show trailingOnes (1281 - 1) = 0
  exact trailingOnes_1280

/-- Bits below the modulus are read off the residue. -/
lemma testBit_mod_of_lt {x i k : ℕ} (h : i < k) :
    x.testBit i = (x % 2 ^ k).testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [h]

/-- Bits at or above a power of two are read off the quotient. -/
lemma testBit_div_pow : ∀ (x k s : ℕ),
    x.testBit (s + k) = (x / 2 ^ k).testBit s := by
  intro x k
  induction k generalizing x with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [show s + (k + 1) = (s + k).succ from rfl, Nat.testBit_succ, ih,
      Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- The low `trailingOnes n + 1` bits of `n` are `2 ^ trailingOnes n - 1`:
`t` ones followed by a zero. -/
lemma mod_two_pow_trailingOnes (n : ℕ) :
    n % 2 ^ (trailingOnes n + 1) = 2 ^ trailingOnes n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < trailingOnes n + 1
  · rw [← testBit_mod_of_lt hj, Nat.testBit_two_pow_sub_one]
    by_cases hjt : j < trailingOnes n
    · simp [hjt, trailingOnes_min hjt]
    · have hje : j = trailingOnes n := by omega
      subst hje
      simp [trailingOnes_spec n]
  · have hj' : trailingOnes n + 1 ≤ j := by omega
    have hlt : n % 2 ^ (trailingOnes n + 1) < 2 ^ j :=
      lt_of_lt_of_le (Nat.mod_lt _ (pow_pos (by norm_num) _))
        (Nat.pow_le_pow_right (by norm_num) hj')
    rw [Nat.testBit_eq_false_of_lt hlt, Nat.testBit_two_pow_sub_one]
    simp [show ¬ (j < trailingOnes n) by omega]

/-- `n + 1` in split form: the twist replaces the low run by a single bit. -/
lemma succ_eq_trailing (n : ℕ) :
    n + 1 = 2 ^ trailingOnes n
      + 2 ^ (trailingOnes n + 1) * (n / 2 ^ (trailingOnes n + 1)) := by
  have h := Nat.div_add_mod n (2 ^ (trailingOnes n + 1))
  rw [mod_two_pow_trailingOnes n] at h
  have hpos : 0 < 2 ^ trailingOnes n := pow_pos (by norm_num) _
  omega

lemma succ_mod (n : ℕ) :
    (n + 1) % 2 ^ (trailingOnes n + 1) = 2 ^ trailingOnes n := by
  rw [succ_eq_trailing n, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))]

lemma succ_div (n : ℕ) :
    (n + 1) / 2 ^ (trailingOnes n + 1) = n / 2 ^ (trailingOnes n + 1) := by
  rw [succ_eq_trailing n, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) _),
    Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)),
    zero_add]

/-- Below the twist, `n + 1` has zeros where `n` had its trailing ones. -/
lemma testBit_succ_lt {n i : ℕ} (h : i < trailingOnes n) :
    (n + 1).testBit i = false := by
  rw [testBit_mod_of_lt (show i < trailingOnes n + 1 by omega), succ_mod,
    Nat.testBit_two_pow]
  simp [show i ≠ trailingOnes n by omega, show trailingOnes n ≠ i by omega]

/-- At the twist position, `n + 1` has the bit `n` lacked. -/
lemma testBit_succ_eq (n : ℕ) :
    (n + 1).testBit (trailingOnes n) = true := by
  rw [testBit_mod_of_lt (Nat.lt_succ_self _), succ_mod, Nat.testBit_two_pow]
  simp

/-- Above the twist, `n + 1` agrees with `n`. -/
lemma testBit_succ_gt {n i : ℕ} (h : trailingOnes n < i) :
    (n + 1).testBit i = n.testBit i := by
  have hi : i = (i - (trailingOnes n + 1)) + (trailingOnes n + 1) := by omega
  rw [hi, testBit_div_pow, testBit_div_pow, succ_div]

/-- Flipping a clear bit raises the popcount by one. -/
lemma popcount_xor_two_pow_of_false {n i : ℕ} (h : n.testBit i = false) :
    popcount (n ^^^ 2 ^ i) = popcount n + 1 := by
  have h5 : 0 < 2 ^ i := pow_pos (by norm_num) _
  have hcover : ∀ j, (n ^^^ 2 ^ i).testBit j = true → j < n + 2 ^ i + 1 := by
    intro j hj
    rw [Nat.testBit_xor, Nat.testBit_two_pow] at hj
    cases hb : n.testBit j with
    | true => have h3 := lt_succ_of_testBit hb; omega
    | false =>
      have h2 : decide (i = j) = true ∨ decide (j = i) = true := by
        cases hdi : decide (i = j) <;> cases hdj : decide (j = i) <;> simp_all
      have h4 : i < 2 ^ i := Nat.lt_two_pow i
      rcases h2 with h2 | h2 <;> simp at h2 <;> omega
  rw [popcount_filter_eq _ _ hcover,
    popcount_filter_eq n (n + 2 ^ i + 1) (fun j hj => by
      have h3 := lt_succ_of_testBit hj; omega)]
  have hnotmem : i ∉ Finset.filter (fun j => n.testBit j = true)
      (Finset.range (n + 2 ^ i + 1)) := by
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    intro _
    simp [h]
  have hset : Finset.filter (fun j => (n ^^^ 2 ^ i).testBit j = true)
        (Finset.range (n + 2 ^ i + 1))
      = insert i (Finset.filter (fun j => n.testBit j = true)
        (Finset.range (n + 2 ^ i + 1))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Nat.testBit_xor, Nat.testBit_two_pow]
    constructor
    · rintro ⟨hr, hj⟩
      by_cases hji : j = i
      · exact Or.inl hji
      · refine Or.inr ⟨hr, ?_⟩
        simp [show i ≠ j by omega, show j ≠ i by omega] at hj
        exact hj
    · rintro (hji | ⟨hr, hj⟩)
      · rw [hji]
        refine ⟨by have h4 : i < 2 ^ i := Nat.lt_two_pow i; omega, ?_⟩
        simp [h]
      · refine ⟨hr, ?_⟩
        by_cases hji : j = i
        · subst hji; simp [h] at hj
        · simp [show i ≠ j by omega, show j ≠ i by omega, hj]
  rw [hset, Finset.card_insert_of_not_mem hnotmem]

/-- Popcount of a solid run of ones. -/
lemma popcount_two_pow_sub_one : ∀ m : ℕ, popcount (2 ^ m - 1) = m := by
  intro m
  induction m with
  | zero =>
    show popcount 0 = 0
    unfold popcount
    have hempty : Finset.filter (fun i => (0 : ℕ).testBit i = true)
        (Finset.range (0 + 1)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro i hi
      simp only [Finset.mem_range] at hi
      interval_cases i
      decide
    rw [hempty, Finset.card_empty]
  | succ m ih =>
    have hxor : 2 ^ (m + 1) - 1 = (2 ^ m - 1) ^^^ 2 ^ m := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow]
      by_cases hi : i < m
      · simp [hi, show i < m + 1 by omega, show i ≠ m by omega,
          show m ≠ i by omega]
      · by_cases hi2 : i = m
        · simp [hi2]
        · simp [hi, hi2, show ¬ (i < m + 1) by omega, show i ≠ m by omega,
            show m ≠ i by omega]
    rw [hxor, popcount_xor_two_pow_of_false, ih]
    rw [Nat.testBit_two_pow_sub_one]
    simp

/-- **Kolel Hamming rule, +1 side** (measured true on 71,680 pairs before
proof): the Hamming distance to the `+1` Kolel neighbour is the twist
length `trailingOnes n + 1`. -/
theorem kolelHammingPlus (n : ℕ) :
    hamming n (n + 1) = trailingOnes n + 1 := by
  have hx : n ^^^ (n + 1) = 2 ^ (trailingOnes n + 1) - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < trailingOnes n
    · rw [trailingOnes_min hi, testBit_succ_lt hi]
      simp [show i < trailingOnes n + 1 by omega]
    · by_cases hi2 : i = trailingOnes n
      · rw [hi2, trailingOnes_spec, testBit_succ_eq]
        simp
      · have hgt : trailingOnes n < i := by omega
        rw [testBit_succ_gt hgt]
        cases hb : n.testBit i <;>
          simp [hb, show ¬ (i < trailingOnes n + 1) by omega]
  unfold hamming
  rw [hx, popcount_two_pow_sub_one]

/-- **Kolel Hamming rule, −1 side**: for `n > 0`, the Hamming distance to
the `−1` Kolel neighbour is the twist length `trailingZeros n + 1`.
Reduces to the +1 rule at `n - 1`, since `trailingZeros n` is defined as
`trailingOnes (n - 1)`. -/
theorem kolelHammingMinus (n : ℕ) (hn : 0 < n) :
    hamming n (n - 1) = trailingZeros n + 1 := by
  have e1 : n ^^^ (n - 1) = (n - 1) ^^^ ((n - 1) + 1) := by
    rw [Nat.xor_comm n (n - 1), Nat.sub_add_cancel hn]
  show popcount (n ^^^ (n - 1)) = trailingZeros n + 1
  rw [e1]
  exact kolelHammingPlus (n - 1)

/-- Below the trailing-zero run, `n` has zeros (bits of `n` read off the
`n - 1` neighbour's twist). -/
lemma testBit_of_trailingZeros_lt {n i : ℕ} (hn : 0 < n)
    (h : i < trailingZeros n) : n.testBit i = false := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have h' : i < trailingOnes (n - 1) := h
  have h2 := testBit_succ_lt (n := n - 1) h'
  rw [hn1] at h2
  exact h2

/-- At the trailing-zero run's end, `n` has its lowest 1. -/
lemma testBit_of_trailingZeros_eq (n : ℕ) (hn : 0 < n) :
    n.testBit (trailingZeros n) = true := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have h2 := testBit_succ_eq (n - 1)
  rw [hn1] at h2
  exact h2

/-- Above the trailing-zero run, `n` agrees with `n - 1`. -/
lemma testBit_of_trailingZeros_gt {n i : ℕ} (hn : 0 < n)
    (h : trailingZeros n < i) : n.testBit i = (n - 1).testBit i := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have h' : trailingOnes (n - 1) < i := h
  have h2 := testBit_succ_gt (n := n - 1) h'
  rw [hn1] at h2
  exact h2

/-- **Kolel OR rule, corrected, +1 side**: `n ||| (n + 1) = n + 1` —
the neighbour's bits absorb `n`'s — iff the twist length is 1, i.e.
`trailingOnes n = 0` (`n` even). The first-written form (run = 1) is
false and is not used. -/
theorem kolelORPlus (n : ℕ) :
    n ||| (n + 1) = n + 1 ↔ trailingOnes n = 0 := by
  constructor
  · intro hor
    by_contra ht
    have ht1 : 0 < trailingOnes n := Nat.pos_of_ne_zero ht
    have hb0 : n.testBit 0 = true := trailingOnes_min ht1
    have hb1 : (n + 1).testBit 0 = false := testBit_succ_lt ht1
    have hcon : (n ||| (n + 1)).testBit 0 = (n + 1).testBit 0 :=
      congrArg (fun m => m.testBit 0) hor
    rw [Nat.testBit_or, hb0, hb1] at hcon
    simp at hcon
  · intro ht
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi : i = trailingOnes n
    · rw [hi, trailingOnes_spec, testBit_succ_eq]
      simp
    · by_cases hi2 : i < trailingOnes n
      · rw [ht] at hi2
        exact (Nat.not_lt_zero i hi2).elim
      · have hgt : trailingOnes n < i := by omega
        rw [testBit_succ_gt hgt]
        cases hb : n.testBit i <;> simp [hb]

/-- **Kolel OR rule, corrected, −1 side**: for `n > 0`,
`n ||| (n - 1) = n` iff the twist length is 1, i.e. `trailingZeros n = 0`
(`n` odd). -/
theorem kolelORMinus (n : ℕ) (hn : 0 < n) :
    n ||| (n - 1) = n ↔ trailingZeros n = 0 := by
  constructor
  · intro hor
    by_contra ht
    have ht1 : 0 < trailingZeros n := Nat.pos_of_ne_zero ht
    have hb0 : n.testBit 0 = false := testBit_of_trailingZeros_lt hn ht1
    have hb1 : (n - 1).testBit 0 = true :=
      trailingOnes_min (n := n - 1) (show 0 < trailingOnes (n - 1) from ht1)
    have hcon : (n ||| (n - 1)).testBit 0 = n.testBit 0 :=
      congrArg (fun m => m.testBit 0) hor
    rw [Nat.testBit_or, hb0, hb1] at hcon
    simp at hcon
  · intro ht
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi : i = trailingZeros n
    · rw [hi, testBit_of_trailingZeros_eq n hn]
      simp
    · by_cases hi2 : i < trailingZeros n
      · rw [ht] at hi2
        exact (Nat.not_lt_zero i hi2).elim
      · have hgt : trailingZeros n < i := by omega
        rw [testBit_of_trailingZeros_gt hn hgt]
        cases hb : (n - 1).testBit i <;> simp [hb]

/-- A Kolel neighbour is **dangerous** when it masquerades as a partner:
Hamming distance 1 and OR-restoring. (+1 side.) -/
def DangerousPlus (n : ℕ) : Prop :=
  hamming n (n + 1) = 1 ∧ n ||| (n + 1) = n + 1

/-- Dangerous, −1 side. -/
def DangerousMinus (n : ℕ) : Prop :=
  hamming n (n - 1) = 1 ∧ n ||| (n - 1) = n

/-- **Kolel Twist Rule, main theorem (+1 side)**: dangerous ⟺ twist
length 1. From `kolelHammingPlus` + `kolelORPlus`. -/
theorem kolelDangerousPlus (n : ℕ) :
    DangerousPlus n ↔ trailingOnes n + 1 = 1 := by
  unfold DangerousPlus
  rw [kolelHammingPlus, kolelORPlus]
  constructor
  · rintro ⟨h1, -⟩; omega
  · intro h; exact ⟨h, by omega⟩

/-- **Kolel Twist Rule, main theorem (−1 side)**: for `n > 0`,
dangerous ⟺ twist length 1. -/
theorem kolelDangerousMinus (n : ℕ) (hn : 0 < n) :
    DangerousMinus n ↔ trailingZeros n + 1 = 1 := by
  unfold DangerousMinus
  rw [kolelHammingMinus n hn, kolelORMinus n hn]
  constructor
  · rintro ⟨h1, -⟩; omega
  · intro h; exact ⟨h, by omega⟩

/-- Corollary: 1281 → 1280 is dangerous (twist 1, Hamming 1, OR restores
1281) — and 1280 is not sphenic, so Brick 1's `Sphenic b` repair is
exactly what excludes it. -/
theorem kolel1280 : trailingZeros 1281 = 0 ∧ hamming 1281 1280 = 1
    ∧ (1281 ||| 1280) = 1281 ∧ ¬ Sphenic 1280 := by
  refine ⟨trailingZeros_1281, ?_, by decide, ?_⟩
  · show popcount (1281 ^^^ 1280) = 1
    have hx : (1281 : ℕ) ^^^ 1280 = 2 ^ 0 := by decide
    rw [hx, popcount_two_pow]
  · apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 5)
    intro ℓ hℓ hdvd
    have h1280 : (1280 : ℕ) = 2 ^ 8 * 5 := by norm_num
    rw [h1280] at hdvd
    rcases hℓ.dvd_mul.mp hdvd with h1 | h1
    · left
      have h2 : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow h1
      exact eq_of_dvd_prime hℓ (by norm_num) h2
    · right
      exact eq_of_dvd_prime hℓ (by norm_num) h1

/-- Corollary: 1419 → 1420 is benign (twist 3, Hamming 3, OR makes the
new number 1423 — the signed paper's printed OR of 1420 is corrected
here; the benign conclusion stands). -/
theorem kolel1420 : trailingOnes 1419 = 2 ∧ hamming 1419 1420 = 3
    ∧ (1419 ||| 1420) = 1423 ∧ ¬ ((1419 : ℕ) ||| 1420 = 1420) := by
  refine ⟨trailingOnes_1419, ?_, by decide, by decide⟩
  · show popcount (1419 ^^^ 1420) = 3
    have hx : (1419 : ℕ) ^^^ 1420 = 2 ^ 3 - 1 := by decide
    rw [hx, popcount_two_pow_sub_one]

/-- Corollary (the measurement's smallest counterexample to the dead
statement, now a corollary of the corrected one): 1024 → 1025 has run 0,
twist 1 — it restores, dangerous shape. The dead run = 1 statement
predicted no restoration. -/
theorem kolel1024 : trailingOnes 1024 = 0 ∧ hamming 1024 1025 = 1
    ∧ (1024 ||| 1025) = 1025 := by
  refine ⟨trailingOnes_1024, ?_, by decide⟩
  · show popcount (1024 ^^^ 1025) = 1
    have hx : (1024 : ℕ) ^^^ 1025 = 2 ^ 0 := by decide
    rw [hx, popcount_two_pow]

/-- Corollary: 1025 → 1026 has run 1, twist 2 — OR = 1027, no
restoration, benign shape. The dead run = 1 statement predicted
restoration. -/
theorem kolel1025 : trailingOnes 1025 = 1 ∧ hamming 1025 1026 = 2
    ∧ (1025 ||| 1026) = 1027 ∧ ¬ ((1025 : ℕ) ||| 1026 = 1026) := by
  refine ⟨trailingOnes_1025, ?_, by decide, by decide⟩
  · show popcount (1025 ^^^ 1026) = 2
    have hx : (1025 : ℕ) ^^^ 1026 = 2 ^ 2 - 1 := by decide
    rw [hx, popcount_two_pow_sub_one]

end KolelBrick
