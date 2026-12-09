import Mathlib

/-!
# Brick 4 Corrected — swap is the only OR-making class; benign Kolel

Standalone, outside the tree. v4.12.0, testBit foundation. This file
carries Brick 1 (namespace `T3Brick`, SHA-256 2563e863…, VERIFIED),
Brick 2 Corrected (namespace `KolelBrick`, SHA-256 60bfb91a…,
VERIFIED) and Brick 3 Corrected (namespace `Brick3`, file SHA-256
574ddbeb…, VERIFIED) verbatim as its foundation, and proves the
corrected Brick 4 statements in namespace `Brick4`.

The dead orMaking_noKolel — "no OR-making false partner is a Kolel
neighbour" — is FALSE and appears nowhere. Brick 4's measurement
phase refuted it: benign Kolel neighbours are OR-making false
partners (13 in band 11, all benign, zero dangerous; smallest
witness 1130 → 1129, banked in brick4/MEASUREMENT-VERDICT.md).

Measured counts CITED here from the banked tables (Brick 3 table
SHA-256 d214e018…; Brick 4 OR-making table SHA-256 581b0431…), not
proved as Lean theorems (verified-enumerator wall):

  Band 11: 856 OR-making false pairs, all (cleared 1, set 1).
  Band 12: 2,217, all (1,1). Band 16: 77,721, all (1,1).
  Kolel OR-making: 13 / 36 / 709 — all benign, zero dangerous.

Claim scope: this brick classifies the OR-making false partners of
the OR-only draft definition on the test-set family. It proves
nothing about P vs NP.
-/


/-!
# Brick 3 Corrected — the sub-mask theorem and the exact Kolel slice

Standalone, outside the tree. v4.12.0, testBit foundation. This file
carries Brick 1 (namespace `T3Brick`, SHA-256 2563e863…, VERIFIED) and
Brick 2 Corrected (namespace `KolelBrick`, SHA-256 60bfb91a…,
VERIFIED) verbatim as its foundation, and proves the corrected Brick 3
statements in namespace `Brick3`.

The dead join theorem — "every false partner under OR-only is a Kolel
neighbour" — is FALSE and appears nowhere. Brick 3's measurement phase
(census table SHA-256 d214e018…, banked beside this file) refuted it:
band 11 has 4,019 false pairs, of which 52 are dangerous-Kolel, 13
benign-Kolel, and 3,163 are sub-mask. The general error is the
sub-mask error; Kolel is its loudest slice. The census counts are
CITED here from the measured table, not proved as Lean theorems (the
verified-enumerator wall — see MEASUREMENT-VERDICT.md):

  Band 11: 168 sphenic, 4,019 false pairs (52 dangerous-Kolel /
  13 benign-Kolel / 3,954 non-Kolel / 3,163 sub-mask).
  Band 12: 377 sphenic, 10,069 false pairs.
  Band 16: 6,612 sphenic, 300,186 false pairs.

Claim scope: this brick counts and characterizes, on the test-set
family, the damage the OR-only draft definition would have done. It
proves nothing about P vs NP.
-/


/-!
# Lean Brick 1 — T3 routing via flip-enumeration is O(n²) on the sphenic family

The one measured positive from the honest P vs NP test set, made into a theorem:
flip-enumeration lists ALL Hamming ≤ 2 neighbours of an n-bit number in
n + n(n-1)/2 = n(n+1)/2 checks, so a T3 partner is found iff one exists among them.

This brick does NOT prove P ≠ NP or P = NP, and says nothing about T4 or about
T1/T2 beyond their definitions. Scope sentence (from the test-set README):
"This test set measures algorithms. It does not prove P ≠ NP or P = NP.
T3 routing via flip-enumeration is O(n²) — T3 does not separate P from NP."

Definition notes (corrections to the original draft, each forced by the test set's
own semantics):
- `IsT3Partner` excludes self (`a ≠ b`): the test set counts 1281 — itself sphenic —
  as having exactly one partner (1353), so self is not counted there.
- `popcount` is a testBit filter count, not a `Nat.digits` count: the kernel will
  not reduce `Nat.digits`, so `decide` fails on the digits definition.
- XOR is `^^^` throughout.
- `IsT3Partner` also requires `Sphenic b`: the test set's T3 method checks
  Hamming neighbours against the full sphenic set (v2 report §5), and its
  control count (1281 has exactly one partner, 1353) fails without it —
  1280 is a Hamming-1 neighbour of 1281 whose OR with 1281 is 1281 itself.
-/

namespace T3Brick

/-- A natural is sphenic if it is the product of three distinct primes. -/
def Sphenic (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r

/-- Popcount: the number of set bits of `n`. All set bits of `n` lie below `n + 1`. -/
def popcount (n : ℕ) : ℕ :=
  (Finset.filter (fun i => n.testBit i = true) (Finset.range (n + 1))).card

/-- Hamming distance: popcount of the XOR. -/
def hamming (a b : ℕ) : ℕ := popcount (a ^^^ b)

/-- Bitwise OR. -/
def bitOr (a b : ℕ) : ℕ := a ||| b

/-- `b` is a T3 partner of `a`: distinct, Hamming distance ≤ 2, `b` itself
sphenic, and the OR sphenic. (The test set checks Hamming neighbours against
the full sphenic set — without `Sphenic b`, 1280 would count as a partner of
1281 since `1281 ||| 1280 = 1281` is sphenic, contradicting the report's
count of exactly one partner for 1281.) -/
def IsT3Partner (a b : ℕ) : Prop :=
  a ≠ b ∧ hamming a b ≤ 2 ∧ Sphenic b ∧ Sphenic (bitOr a b)

/-- Flip bit `i` of `a`. -/
def flip (a i : ℕ) : ℕ := a ^^^ 2 ^ i

/-- Flip bits `i` and `j` of `a`. -/
def flip2 (a i j : ℕ) : ℕ := a ^^^ 2 ^ i ^^^ 2 ^ j

/-- All Hamming ≤ 2 neighbours of `a` within width `n`: every 1-flip and 2-flip. -/
def flipNeighbours (a n : ℕ) : List ℕ :=
  (List.range n).map (flip a) ++
    ((List.range n).bind fun i => ((List.range n).filter (fun j => i < j)).map (flip2 a i))

/-- A set bit of `n` lies below `n + 1`. -/
lemma lt_succ_of_testBit {n i : ℕ} (h : n.testBit i = true) : i < n + 1 := by
  by_contra hc
  push_neg at hc
  have h2 : n < 2 ^ i := by
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow (n + 1)
    have h3 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hc
    omega
  rw [Nat.testBit_eq_false_of_lt h2] at h
  simp at h

/-- Popcount measured on any range that covers all set bits. -/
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

lemma popcount_xor_two_pow {i j : ℕ} (hij : i < j) :
    popcount (2 ^ i ^^^ 2 ^ j) = 2 := by
  rw [popcount_filter_eq (2 ^ i ^^^ 2 ^ j) (j + 1) (by
    intro m hm
    rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow] at hm
    have h1 : decide (i = m) = true ∨ decide (j = m) = true := by
      cases hdec : decide (i = m) <;> cases hdec' : decide (j = m) <;> simp_all
    rcases h1 with h1 | h1 <;> simp at h1 <;> omega)]
  have hset : Finset.filter (fun m => (2 ^ i ^^^ 2 ^ j).testBit m = true) (Finset.range (j + 1))
      = {i, j} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h⟩
      have h1 : (i = m) ∨ (j = m) := by
        cases hdec : decide (i = m) <;> cases hdec' : decide (j = m) <;> simp_all
      rcases h1 with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    · rintro (h | h)
      · refine ⟨by omega, ?_⟩
        rw [h]
        simp [show ¬ (j = i) by omega]
      · refine ⟨by omega, ?_⟩
        rw [h]
        simp [show ¬ (i = j) by omega]
  rw [hset, Finset.card_pair (by omega : i ≠ j)]

/-- Length of the filtered tail of a range: `|{j < n : i < j}| = n - (i + 1)`. -/
lemma filter_gt_length : ∀ (n i : ℕ),
    ((List.range n).filter (fun j => i < j)).length = n - (i + 1) := by
  intro n
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : i < n
    · have hf : (List.filter (fun j => i < j) [n]).length = 1 := by simp [h]
      rw [hf]; omega
    · have hf : (List.filter (fun j => i < j) [n]).length = 0 := by simp [h]
      rw [hf]; omega

/-- The constant-one list sums to the length. -/
lemma sum_const_one : ∀ n : ℕ, ((List.range n).map (fun _ => (1 : ℕ))).sum = n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp

/-- Gauss sum in reflected form: `Σ_{i<n} (n - 1 - i) = n * (n - 1) / 2`. -/
lemma sum_reflect_id : ∀ n : ℕ,
    ((List.range n).map (fun i => (n - 1) - i)).sum = n * (n - 1) / 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have hshift : (List.range n).map (fun i => (n + 1 - 1) - i)
        = (List.range n).map (fun i => ((n - 1) - i) + 1) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      omega
    rw [hshift]
    have hsplit : ((List.range n).map (fun i => ((n - 1) - i) + 1)).sum
        = ((List.range n).map (fun i => (n - 1) - i)).sum + n := by
      rw [List.sum_map_add, sum_const_one]
    rw [hsplit, ih]
    have hlast : (([n].map (fun i => (n + 1 - 1) - i))).sum = 0 := by simp
    rw [hlast]
    have key : (n + 1) * (n + 1 - 1) = n * (n - 1) + n * 2 := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hEven : Even (n * (n - 1)) := by
      rcases Nat.even_or_odd n with h | h
      · exact h.mul_right _
      · have h1 : Even (n - 1) := by
          rcases h with ⟨k, hk⟩
          use k
          omega
        exact h1.mul_left _
    obtain ⟨r, hr⟩ := hEven
    omega

theorem flipNeighbours_length (a n : ℕ) :
    (flipNeighbours a n).length = n * (n + 1) / 2 := by
  unfold flipNeighbours
  rw [List.length_append, List.length_map, List.length_range, List.length_bind]
  have hmap : (List.range n).map
        (List.length ∘ (fun i => ((List.range n).filter (fun j => i < j)).map (flip2 a i)))
      = (List.range n).map (fun i => (n - 1) - i) := by
    apply List.map_congr_left
    intro i _
    have hlen : (List.length ∘ (fun i => ((List.range n).filter (fun j => i < j)).map (flip2 a i))) i
        = n - (i + 1) := by
      simp only [Function.comp_apply, List.length_map, filter_gt_length]
    omega
  rw [hmap, sum_reflect_id]
  have key : n * (n + 1) = n * (n - 1) + n * 2 := by
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hEven : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with h | h
    · exact h.mul_right _
    · have h1 : Even (n - 1) := by
        rcases h with ⟨k, hk⟩
        use k
        omega
      exact h1.mul_left _
  obtain ⟨r, hr⟩ := hEven
  omega

theorem flipNeighbours_sound (a n : ℕ) {b : ℕ} (hb : b ∈ flipNeighbours a n) :
    hamming a b ≤ 2 := by
  unfold flipNeighbours at hb
  rcases List.mem_append.mp hb with h | h
  · rcases List.mem_map.mp h with ⟨i, -, rfl⟩
    show popcount (a ^^^ (a ^^^ 2 ^ i)) ≤ 2
    rw [Nat.xor_cancel_left, popcount_two_pow]
    exact one_le_two
  · rcases List.mem_bind.mp h with ⟨i, -, hb2⟩
    rcases List.mem_map.mp hb2 with ⟨j, hj, rfl⟩
    rw [List.mem_filter] at hj
    show popcount (a ^^^ (a ^^^ 2 ^ i ^^^ 2 ^ j)) ≤ 2
    have hxor : a ^^^ (a ^^^ 2 ^ i ^^^ 2 ^ j) = 2 ^ i ^^^ 2 ^ j := by
      rw [← Nat.xor_assoc, Nat.xor_cancel_left]
    have hij : i < j := of_decide_eq_true hj.2
    rw [hxor, popcount_xor_two_pow hij]

theorem flipNeighbours_complete (a b n : ℕ)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : hamming a b ≤ 2) (hne : a ≠ b) :
    b ∈ flipNeighbours a n := by
  set d := a ^^^ b with hd
  have hbit : ∀ i, d.testBit i = true → i < n := by
    intro i hi
    by_contra hc
    push_neg at hc
    have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hc
    have hai : a.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hle)
    have hbi : b.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hle)
    rw [hd, Nat.testBit_xor, hai, hbi] at hi
    simp at hi
  have hF : ∀ m, d.testBit m = true →
      m ∈ Finset.filter (fun i => d.testBit i = true) (Finset.range (d + 1)) := by
    intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_succ_of_testBit hm), hm⟩
  have hdpos : 0 < popcount d := by
    by_contra hc
    push_neg at hc
    have hcard : popcount d = 0 := Nat.le_zero.mp hc
    have hempty : Finset.filter (fun i => d.testBit i = true) (Finset.range (d + 1)) = ∅ :=
      Finset.card_eq_zero.mp hcard
    have hall : ∀ i, d.testBit i = false := by
      intro i
      by_cases hi : d.testBit i = true
      · have hmem := hF i hi
        rw [hempty] at hmem
        exact absurd hmem (Finset.not_mem_empty i)
      · cases hval : d.testBit i <;> simp_all
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    have hxi : (a ^^^ b).testBit i = false := by rw [← hd]; exact hall i
    rw [Nat.testBit_xor] at hxi
    cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
  have h2 : popcount d ≤ 2 := by rw [hd]; exact h
  have hpc : popcount d = 1 ∨ popcount d = 2 := by omega
  rcases hpc with h1 | h2c
  · -- Hamming 1: the differing-bit set is a singleton.
    obtain ⟨i, hFi⟩ := Finset.card_eq_one.mp h1
    have hi_bit : d.testBit i = true := by
      have hmem : i ∈ Finset.filter (fun i => d.testBit i = true) (Finset.range (d + 1)) := by
        rw [hFi]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp hmem).2
    have hi_n : i < n := hbit i hi_bit
    have hd_eq : d = 2 ^ i := by
      apply Nat.eq_of_testBit_eq
      intro m
      rw [Nat.testBit_two_pow]
      by_cases hm : m = i
      · subst hm; rw [hi_bit]; simp
      · have hmf : d.testBit m = false := by
          by_contra hcon
          have htrue : d.testBit m = true := by cases h3 : d.testBit m <;> simp_all
          have hmem := hF m htrue
          rw [hFi, Finset.mem_singleton] at hmem
          exact hm hmem
        rw [hmf]; simp [show i ≠ m from fun hh => hm hh.symm]
    refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_map.mpr ⟨i, List.mem_range.mpr hi_n, ?_⟩
    show flip a i = b
    unfold flip
    rw [← hd_eq, hd, Nat.xor_cancel_left]
  · -- Hamming 2: the differing-bit set is a pair.
    obtain ⟨i, j, hij_ne, hFij⟩ := Finset.card_eq_two.mp h2c
    have honly : ∀ m, d.testBit m = true → m = i ∨ m = j := by
      intro m hm
      have hmem := hF m hm
      rw [hFij] at hmem
      rcases Finset.mem_insert.mp hmem with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Finset.mem_singleton.mp hh)
    have hi_bit : d.testBit i = true := by
      have hmem : i ∈ Finset.filter (fun i => d.testBit i = true) (Finset.range (d + 1)) := by
        rw [hFij]; exact Finset.mem_insert_self i {j}
      exact (Finset.mem_filter.mp hmem).2
    have hj_bit : d.testBit j = true := by
      have hmem : j ∈ Finset.filter (fun i => d.testBit i = true) (Finset.range (d + 1)) := by
        rw [hFij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      exact (Finset.mem_filter.mp hmem).2
    have key : ∀ i j : ℕ, i < j →
        (∀ m, d.testBit m = true → m = i ∨ m = j) →
        d.testBit i = true → d.testBit j = true →
        b ∈ flipNeighbours a n := by
      intro i j hij honly hi_bit hj_bit
      have hi_n := hbit i hi_bit
      have hj_n := hbit j hj_bit
      have hd_eq : d = 2 ^ i ^^^ 2 ^ j := by
        apply Nat.eq_of_testBit_eq
        intro m
        by_cases hmi : m = i
        · subst hmi
          rw [hi_bit]
          simp only [Nat.testBit_xor, Nat.testBit_two_pow]
          simp [(Nat.ne_of_lt hij).symm]
        · by_cases hmj : m = j
          · subst hmj
            rw [hj_bit]
            simp only [Nat.testBit_xor, Nat.testBit_two_pow]
            simp [Nat.ne_of_lt hij]
          · have hmf : d.testBit m = false := by
              by_contra hcon
              have htrue : d.testBit m = true := by cases h3 : d.testBit m <;> simp_all
              rcases honly m htrue with hh | hh <;> contradiction
            rw [hmf]
            simp only [Nat.testBit_xor, Nat.testBit_two_pow]
            simp [show ¬ (i = m) from fun hh => hmi hh.symm,
              show ¬ (j = m) from fun hh => hmj hh.symm]
      refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_bind.mpr ⟨i, List.mem_range.mpr hi_n, ?_⟩
      refine List.mem_map.mpr ⟨j, ?_, ?_⟩
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hj_n, by simp [hij]⟩
      · show flip2 a i j = b
        unfold flip2
        rw [Nat.xor_assoc, ← hd_eq, hd, Nat.xor_cancel_left]
    rcases Nat.lt_or_gt_of_ne hij_ne with hij | hij
    · exact key i j hij honly hi_bit hj_bit
    · exact key j i hij (fun m hm => (honly m hm).symm) hj_bit hi_bit

/-- The OR of two `n`-bit numbers is an `n`-bit number. -/
lemma bitOr_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    bitOr a b < 2 ^ n :=
  Nat.or_lt_two_pow ha hb

/-- Anchor: 1435 = 5 · 7 · 41 is the T3 partner of 1419 (Hamming distance 1). -/
theorem t3_anchor_1419_1435 : IsT3Partner 1419 1435 := by
  have hsph : Sphenic 1435 :=
    ⟨5, 7, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  refine ⟨by norm_num, ?_, hsph, ?_⟩
  · show popcount (1419 ^^^ 1435) ≤ 2
    have hx : (1419 : ℕ) ^^^ 1435 = 2 ^ 4 := by decide
    rw [hx, popcount_two_pow]
    exact one_le_two
  · show Sphenic (1419 ||| 1435)
    have hor : (1419 : ℕ) ||| 1435 = 1435 := by decide
    rw [hor]
    exact hsph

/-- A prime dividing a prime is equal to it. -/
lemma eq_of_dvd_prime {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (h : ℓ ∣ p) :
    ℓ = p := by
  have h2 := hℓ.two_le
  rcases (Nat.dvd_prime hp).mp h with h1 | h1
  · omega
  · exact h1

/-- If `m` has at most two distinct prime divisors, it is not sphenic:
a sphenic number has three distinct prime divisors. -/
lemma not_sphenic_of_prime_divisors_le2 {m u v : ℕ}
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ = u ∨ ℓ = v) : ¬ Sphenic m := by
  rintro ⟨p, q, r, hp, hq, hr, hpq, hqr, hm⟩
  have hpm : p ∣ m := ⟨q * r, by rw [hm]; ring⟩
  have hqm : q ∣ m := ⟨p * r, by rw [hm]; ring⟩
  have hrm : r ∣ m := ⟨p * q, by rw [hm]; ring⟩
  rcases h p hp hpm with h1 | h1 <;> rcases h q hq hqm with h2 | h2 <;>
    rcases h r hr hrm with h3 | h3 <;> omega

/-- If a prime square divides `m`, it is not sphenic: a sphenic number is
squarefree. -/
lemma not_sphenic_of_sq_dvd {m ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ * ℓ ∣ m) :
    ¬ Sphenic m := by
  rintro ⟨p, q, r, hp, hq, hr, hpq, hqr, hm⟩
  have hℓm : ℓ ∣ m := dvd_trans ⟨ℓ, rfl⟩ h
  rw [hm] at hℓm h
  have hmem : ℓ = p ∨ ℓ = q ∨ ℓ = r := by
    rcases hℓ.dvd_mul.mp hℓm with h1 | h1
    · rcases hℓ.dvd_mul.mp h1 with h2 | h2
      · exact Or.inl (eq_of_dvd_prime hℓ hp h2)
      · exact Or.inr (Or.inl (eq_of_dvd_prime hℓ hq h2))
    · exact Or.inr (Or.inr (eq_of_dvd_prime hℓ hr h1))
  rcases hmem with hℓp | hℓq | hℓr
  · obtain ⟨c, hc⟩ := h
    rw [hℓp] at hc
    have h2 : p ∣ q * r := by
      refine ⟨c, ?_⟩
      have hc2 : p * (q * r) = p * (p * c) := by
        have hcc : p * (q * r) = p * q * r := by ring
        rw [hcc, hc]; ring
      exact Nat.mul_left_cancel hp.pos hc2
    rcases hp.dvd_mul.mp h2 with h3 | h3
    · have h4 : p = q := eq_of_dvd_prime hp hq h3; omega
    · have h4 : p = r := eq_of_dvd_prime hp hr h3; omega
  · obtain ⟨c, hc⟩ := h
    rw [hℓq] at hc
    have h2 : q ∣ p * r := by
      refine ⟨c, ?_⟩
      have hc2 : q * (p * r) = q * (q * c) := by
        have hcc : q * (p * r) = p * q * r := by ring
        rw [hcc, hc]; ring
      exact Nat.mul_left_cancel hq.pos hc2
    rcases hq.dvd_mul.mp h2 with h3 | h3
    · have h4 : q = p := eq_of_dvd_prime hq hp h3; omega
    · have h4 : q = r := eq_of_dvd_prime hq hr h3; omega
  · obtain ⟨c, hc⟩ := h
    rw [hℓr] at hc
    have h2 : r ∣ p * q := by
      refine ⟨c, ?_⟩
      have hc2 : r * (p * q) = r * (r * c) := by
        have hcc : r * (p * q) = p * q * r := by ring
        rw [hcc, hc]; ring
      exact Nat.mul_left_cancel hr.pos hc2
    rcases hr.dvd_mul.mp h2 with h3 | h3
    · have h4 : r = p := eq_of_dvd_prime hr hp h3; omega
    · have h4 : r = q := eq_of_dvd_prime hr hq h3; omega

set_option maxHeartbeats 0

/-- Control: within width 11, 1281 has exactly one T3 partner — 1353.
The case split is the completeness list (66 neighbours). Every neighbour
except 1353 is refuted by a prime-divisor count: at most two distinct prime
divisors, or a squared prime divisor (63 values; the two sphenic neighbours
273 and 385 are refuted on their OR values 1297 and 1409, both prime). -/
theorem t3_control_1281 (b : ℕ) (hb : b < 2 ^ 11) (h : IsT3Partner 1281 b) :
    b = 1353 := by
  obtain ⟨hne, hham, hsb, hsph⟩ := h
  have hmem : b ∈ flipNeighbours 1281 11 :=
    flipNeighbours_complete 1281 b 11 (by norm_num) hb hham hne
  have hmem2 : b ∈ [1280, 1283, 1285, 1289, 1297, 1313, 1345, 1409, 1025, 1793, 257, 1282, 1284, 1288, 1296, 1312, 1344, 1408, 1024, 1792, 256, 1287, 1291, 1299, 1315, 1347, 1411, 1027, 1795, 259, 1293, 1301, 1317, 1349, 1413, 1029, 1797, 261, 1305, 1321, 1353, 1417, 1033, 1801, 265, 1329, 1361, 1425, 1041, 1809, 273, 1377, 1441, 1057, 1825, 289, 1473, 1089, 1857, 321, 1153, 1921, 385, 1537, 1, 769] := hmem
  have hns_1 : ¬ Sphenic 1 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 2)
    intro ℓ hℓ hℓm
    exact False.elim (hℓ.not_dvd_one hℓm)
  have hns_256 : ¬ Sphenic 256 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 2)
    intro ℓ hℓ hℓm
    have hfact : (256:ℕ) = 2^8 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow hℓm))
  have hns_257 : ¬ Sphenic 257 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 257) (v := 257)
    intro ℓ hℓ hℓm
    have hfact : (257:ℕ) = 257 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_259 : ¬ Sphenic 259 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 7) (v := 37)
    intro ℓ hℓ hℓm
    have hfact : (259:ℕ) = 7 * 37 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_261 : ¬ Sphenic 261 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 29)
    intro ℓ hℓ hℓm
    have hfact : (261:ℕ) = 3^2 * 29 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_265 : ¬ Sphenic 265 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 5) (v := 53)
    intro ℓ hℓ hℓm
    have hfact : (265:ℕ) = 5 * 53 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_289 : ¬ Sphenic 289 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 17) (v := 17)
    intro ℓ hℓ hℓm
    have hfact : (289:ℕ) = 17^2 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow hℓm))
  have hns_321 : ¬ Sphenic 321 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 107)
    intro ℓ hℓ hℓm
    have hfact : (321:ℕ) = 3 * 107 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_769 : ¬ Sphenic 769 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 769) (v := 769)
    intro ℓ hℓ hℓm
    have hfact : (769:ℕ) = 769 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1024 : ¬ Sphenic 1024 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 2)
    intro ℓ hℓ hℓm
    have hfact : (1024:ℕ) = 2^10 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow hℓm))
  have hns_1025 : ¬ Sphenic 1025 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 5) (v := 41)
    intro ℓ hℓ hℓm
    have hfact : (1025:ℕ) = 5^2 * 41 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1027 : ¬ Sphenic 1027 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 13) (v := 79)
    intro ℓ hℓ hℓm
    have hfact : (1027:ℕ) = 13 * 79 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1029 : ¬ Sphenic 1029 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 7)
    intro ℓ hℓ hℓm
    have hfact : (1029:ℕ) = 3 * 7^3 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
  have hns_1033 : ¬ Sphenic 1033 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1033) (v := 1033)
    intro ℓ hℓ hℓm
    have hfact : (1033:ℕ) = 1033 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1041 : ¬ Sphenic 1041 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 347)
    intro ℓ hℓ hℓm
    have hfact : (1041:ℕ) = 3 * 347 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1057 : ¬ Sphenic 1057 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 7) (v := 151)
    intro ℓ hℓ hℓm
    have hfact : (1057:ℕ) = 7 * 151 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1089 : ¬ Sphenic 1089 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 11)
    intro ℓ hℓ hℓm
    have hfact : (1089:ℕ) = 3^2 * 11^2 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
  have hns_1153 : ¬ Sphenic 1153 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1153) (v := 1153)
    intro ℓ hℓ hℓm
    have hfact : (1153:ℕ) = 1153 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1280 : ¬ Sphenic 1280 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 5)
    intro ℓ hℓ hℓm
    have hfact : (1280:ℕ) = 2^8 * 5 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1282 : ¬ Sphenic 1282 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 641)
    intro ℓ hℓ hℓm
    have hfact : (1282:ℕ) = 2 * 641 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1283 : ¬ Sphenic 1283 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1283) (v := 1283)
    intro ℓ hℓ hℓm
    have hfact : (1283:ℕ) = 1283 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1284 : ¬ Sphenic 1284 :=
    not_sphenic_of_sq_dvd (ℓ := 2) (by norm_num) ⟨321, by norm_num⟩
  have hns_1285 : ¬ Sphenic 1285 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 5) (v := 257)
    intro ℓ hℓ hℓm
    have hfact : (1285:ℕ) = 5 * 257 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1287 : ¬ Sphenic 1287 :=
    not_sphenic_of_sq_dvd (ℓ := 3) (by norm_num) ⟨143, by norm_num⟩
  have hns_1288 : ¬ Sphenic 1288 :=
    not_sphenic_of_sq_dvd (ℓ := 2) (by norm_num) ⟨322, by norm_num⟩
  have hns_1289 : ¬ Sphenic 1289 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1289) (v := 1289)
    intro ℓ hℓ hℓm
    have hfact : (1289:ℕ) = 1289 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1291 : ¬ Sphenic 1291 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1291) (v := 1291)
    intro ℓ hℓ hℓm
    have hfact : (1291:ℕ) = 1291 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1293 : ¬ Sphenic 1293 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 431)
    intro ℓ hℓ hℓm
    have hfact : (1293:ℕ) = 3 * 431 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1296 : ¬ Sphenic 1296 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 3)
    intro ℓ hℓ hℓm
    have hfact : (1296:ℕ) = 2^4 * 3^4 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
  have hns_1297 : ¬ Sphenic 1297 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1297) (v := 1297)
    intro ℓ hℓ hℓm
    have hfact : (1297:ℕ) = 1297 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1299 : ¬ Sphenic 1299 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 433)
    intro ℓ hℓ hℓm
    have hfact : (1299:ℕ) = 3 * 433 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1301 : ¬ Sphenic 1301 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1301) (v := 1301)
    intro ℓ hℓ hℓm
    have hfact : (1301:ℕ) = 1301 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1305 : ¬ Sphenic 1305 :=
    not_sphenic_of_sq_dvd (ℓ := 3) (by norm_num) ⟨145, by norm_num⟩
  have hns_1312 : ¬ Sphenic 1312 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 41)
    intro ℓ hℓ hℓm
    have hfact : (1312:ℕ) = 2^5 * 41 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1313 : ¬ Sphenic 1313 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 13) (v := 101)
    intro ℓ hℓ hℓm
    have hfact : (1313:ℕ) = 13 * 101 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1315 : ¬ Sphenic 1315 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 5) (v := 263)
    intro ℓ hℓ hℓm
    have hfact : (1315:ℕ) = 5 * 263 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1317 : ¬ Sphenic 1317 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 439)
    intro ℓ hℓ hℓm
    have hfact : (1317:ℕ) = 3 * 439 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1321 : ¬ Sphenic 1321 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1321) (v := 1321)
    intro ℓ hℓ hℓm
    have hfact : (1321:ℕ) = 1321 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1329 : ¬ Sphenic 1329 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 443)
    intro ℓ hℓ hℓm
    have hfact : (1329:ℕ) = 3 * 443 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1344 : ¬ Sphenic 1344 :=
    not_sphenic_of_sq_dvd (ℓ := 2) (by norm_num) ⟨336, by norm_num⟩
  have hns_1345 : ¬ Sphenic 1345 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 5) (v := 269)
    intro ℓ hℓ hℓm
    have hfact : (1345:ℕ) = 5 * 269 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1347 : ¬ Sphenic 1347 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 449)
    intro ℓ hℓ hℓm
    have hfact : (1347:ℕ) = 3 * 449 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1349 : ¬ Sphenic 1349 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 19) (v := 71)
    intro ℓ hℓ hℓm
    have hfact : (1349:ℕ) = 19 * 71 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1361 : ¬ Sphenic 1361 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1361) (v := 1361)
    intro ℓ hℓ hℓm
    have hfact : (1361:ℕ) = 1361 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1377 : ¬ Sphenic 1377 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 17)
    intro ℓ hℓ hℓm
    have hfact : (1377:ℕ) = 3^4 * 17 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1408 : ¬ Sphenic 1408 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 11)
    intro ℓ hℓ hℓm
    have hfact : (1408:ℕ) = 2^7 * 11 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1409 : ¬ Sphenic 1409 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1409) (v := 1409)
    intro ℓ hℓ hℓm
    have hfact : (1409:ℕ) = 1409 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1411 : ¬ Sphenic 1411 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 17) (v := 83)
    intro ℓ hℓ hℓm
    have hfact : (1411:ℕ) = 17 * 83 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1413 : ¬ Sphenic 1413 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 157)
    intro ℓ hℓ hℓm
    have hfact : (1413:ℕ) = 3^2 * 157 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1417 : ¬ Sphenic 1417 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 13) (v := 109)
    intro ℓ hℓ hℓm
    have hfact : (1417:ℕ) = 13 * 109 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1425 : ¬ Sphenic 1425 :=
    not_sphenic_of_sq_dvd (ℓ := 5) (by norm_num) ⟨57, by norm_num⟩
  have hns_1441 : ¬ Sphenic 1441 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 11) (v := 131)
    intro ℓ hℓ hℓm
    have hfact : (1441:ℕ) = 11 * 131 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1473 : ¬ Sphenic 1473 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 491)
    intro ℓ hℓ hℓm
    have hfact : (1473:ℕ) = 3 * 491 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1537 : ¬ Sphenic 1537 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 29) (v := 53)
    intro ℓ hℓ hℓm
    have hfact : (1537:ℕ) = 29 * 53 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1792 : ¬ Sphenic 1792 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 2) (v := 7)
    intro ℓ hℓ hℓm
    have hfact : (1792:ℕ) = 2^8 * 7 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1793 : ¬ Sphenic 1793 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 11) (v := 163)
    intro ℓ hℓ hℓm
    have hfact : (1793:ℕ) = 11 * 163 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1795 : ¬ Sphenic 1795 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 5) (v := 359)
    intro ℓ hℓ hℓm
    have hfact : (1795:ℕ) = 5 * 359 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1797 : ¬ Sphenic 1797 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 599)
    intro ℓ hℓ hℓm
    have hfact : (1797:ℕ) = 3 * 599 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1801 : ¬ Sphenic 1801 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 1801) (v := 1801)
    intro ℓ hℓ hℓm
    have hfact : (1801:ℕ) = 1801 := by norm_num
    rw [hfact] at hℓm
    exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) hℓm)
  have hns_1809 : ¬ Sphenic 1809 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 67)
    intro ℓ hℓ hℓm
    have hfact : (1809:ℕ) = 3^3 * 67 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1825 : ¬ Sphenic 1825 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 5) (v := 73)
    intro ℓ hℓ hℓm
    have hfact : (1825:ℕ) = 5^2 * 73 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) (hℓ.dvd_of_dvd_pow h))
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1857 : ¬ Sphenic 1857 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 3) (v := 619)
    intro ℓ hℓ hℓm
    have hfact : (1857:ℕ) = 3 * 619 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  have hns_1921 : ¬ Sphenic 1921 := by
    apply not_sphenic_of_prime_divisors_le2 (u := 17) (v := 113)
    intro ℓ hℓ hℓm
    have hfact : (1921:ℕ) = 17 * 113 := by norm_num
    rw [hfact] at hℓm
    rcases hℓ.dvd_mul.mp hℓm with h | h
    · exact Or.inl (eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (eq_of_dvd_prime hℓ (by norm_num) h)
  fin_cases hmem2 <;> first
    | rfl
    | exact absurd hsb hns_1
    | exact absurd hsb hns_256
    | exact absurd hsb hns_257
    | exact absurd hsb hns_259
    | exact absurd hsb hns_261
    | exact absurd hsb hns_265
    | exact absurd hsb hns_289
    | exact absurd hsb hns_321
    | exact absurd hsb hns_769
    | exact absurd hsb hns_1024
    | exact absurd hsb hns_1025
    | exact absurd hsb hns_1027
    | exact absurd hsb hns_1029
    | exact absurd hsb hns_1033
    | exact absurd hsb hns_1041
    | exact absurd hsb hns_1057
    | exact absurd hsb hns_1089
    | exact absurd hsb hns_1153
    | exact absurd hsb hns_1280
    | exact absurd hsb hns_1282
    | exact absurd hsb hns_1283
    | exact absurd hsb hns_1284
    | exact absurd hsb hns_1285
    | exact absurd hsb hns_1287
    | exact absurd hsb hns_1288
    | exact absurd hsb hns_1289
    | exact absurd hsb hns_1291
    | exact absurd hsb hns_1293
    | exact absurd hsb hns_1296
    | exact absurd hsb hns_1297
    | exact absurd hsb hns_1299
    | exact absurd hsb hns_1301
    | exact absurd hsb hns_1305
    | exact absurd hsb hns_1312
    | exact absurd hsb hns_1313
    | exact absurd hsb hns_1315
    | exact absurd hsb hns_1317
    | exact absurd hsb hns_1321
    | exact absurd hsb hns_1329
    | exact absurd hsb hns_1344
    | exact absurd hsb hns_1345
    | exact absurd hsb hns_1347
    | exact absurd hsb hns_1349
    | exact absurd hsb hns_1361
    | exact absurd hsb hns_1377
    | exact absurd hsb hns_1408
    | exact absurd hsb hns_1409
    | exact absurd hsb hns_1411
    | exact absurd hsb hns_1413
    | exact absurd hsb hns_1417
    | exact absurd hsb hns_1425
    | exact absurd hsb hns_1441
    | exact absurd hsb hns_1473
    | exact absurd hsb hns_1537
    | exact absurd hsb hns_1792
    | exact absurd hsb hns_1793
    | exact absurd hsb hns_1795
    | exact absurd hsb hns_1797
    | exact absurd hsb hns_1801
    | exact absurd hsb hns_1809
    | exact absurd hsb hns_1825
    | exact absurd hsb hns_1857
    | exact absurd hsb hns_1921
    | exact absurd hsph hns_1297
    | exact absurd hsph hns_1409

/-- Routing assembly: a T3 partner within width `n` is always in the
flip-enumeration list, and the OR stays within width `n`. -/
theorem t3_route_via_flips (a b n : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : IsT3Partner a b) : b ∈ flipNeighbours a n ∧ bitOr a b < 2 ^ n := by
  obtain ⟨hne, hham, -, -⟩ := h
  exact ⟨flipNeighbours_complete a b n ha hb hham hne, bitOr_lt_two_pow ha hb⟩

end T3Brick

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

namespace Brick3

/-- The dead draft partner predicate (Brick 1, pre-Defect-#4), kept for
counting only. Never the true definition. -/
def IsT3Partner_ORonly (a b : ℕ) : Prop :=
  a ≠ b ∧ T3Brick.hamming a b ≤ 2 ∧ T3Brick.Sphenic (T3Brick.bitOr a b)

/-- `SubMask b n`: every 1-bit of `b` is already a 1-bit of `n`. -/
def SubMask (b n : ℕ) : Prop :=
  ∀ i, b.testBit i = true → n.testBit i = true

/-- A partner the OR-only definition counts that the repaired definition
excludes. -/
def FalsePartner_ORonly (n b : ℕ) : Prop :=
  IsT3Partner_ORonly n b ∧ ¬ T3Brick.IsT3Partner n b

/-- The mechanism: a sub-mask adds nothing under OR. No twist involved. -/
theorem subMask_OR {b n : ℕ} (h : SubMask b n) : n ||| b = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases hb : b.testBit i with
  | false => simp [hb]
  | true =>
    have hn := h i hb
    simp [hb, hn]

lemma subMask_of_or_eq {a b : ℕ} (h : a ||| b = b) : SubMask a b := by
  intro i hi
  have h2 : (a ||| b).testBit i = b.testBit i := by rw [h]
  rw [Nat.testBit_or, hi] at h2
  cases hb : b.testBit i with
  | true => rfl
  | false => simp [hb] at h2

/-- The general error (Brick 3 Corrected, main theorem): a non-sphenic
sub-mask of a sphenic, inside the Hamming gate, is a false partner under
OR-only — the OR is `n` itself, sphenic for free. -/
theorem subMask_falsePartner {n b : ℕ} (hne : b ≠ n)
    (hham : T3Brick.hamming n b ≤ 2) (hsub : SubMask b n)
    (hn : T3Brick.Sphenic n) (hb : ¬ T3Brick.Sphenic b) :
    FalsePartner_ORonly n b := by
  have hor : T3Brick.bitOr n b = n := subMask_OR hsub
  refine ⟨⟨hne.symm, hham, ?_⟩, ?_⟩
  · rw [hor]; exact hn
  · intro hp; exact hb hp.2.2.1

lemma hamming_bridge (a b : ℕ) :
    T3Brick.hamming a b = KolelBrick.hamming a b := rfl

/-- Kolel is a slice of sub-mask: a dangerous Kolel neighbour (twist 1,
OR-restoring by Brick 2) is a sub-mask of the number it restores to. -/
theorem kolel_is_subMask_slice (n : ℕ) (hn : 0 < n) :
    (KolelBrick.trailingZeros n = 0 → SubMask (n - 1) n) ∧
    (KolelBrick.trailingOnes n = 0 → SubMask n (n + 1)) := by
  constructor
  · intro htz
    have hor : n ||| (n - 1) = n := (KolelBrick.kolelORMinus n hn).mpr htz
    intro i hi
    have h2 : (n ||| (n - 1)).testBit i = n.testBit i := by rw [hor]
    rw [Nat.testBit_or, hi] at h2
    cases hn2 : n.testBit i with
    | true => rfl
    | false => simp [hn2] at h2
  · intro hto
    exact subMask_of_or_eq ((KolelBrick.kolelORPlus n).mpr hto)

/-- The Kolel slice, exact, minus side: for odd `n` (twist 1), `n - 1` is
a false partner iff it is not sphenic. -/
theorem kolelSlice_minus_dangerous (n : ℕ) (hn : 0 < n)
    (hnS : T3Brick.Sphenic n) (htz : KolelBrick.trailingZeros n = 0) :
    FalsePartner_ORonly n (n - 1) ↔ ¬ T3Brick.Sphenic (n - 1) := by
  have hne : n ≠ n - 1 := by omega
  have hham : T3Brick.hamming n (n - 1) ≤ 2 := by
    have h1 : KolelBrick.hamming n (n - 1) = 1 := by
      rw [KolelBrick.kolelHammingMinus n hn, htz]
    rw [hamming_bridge]; omega
  have hor : T3Brick.bitOr n (n - 1) = n :=
    (KolelBrick.kolelORMinus n hn).mpr htz
  constructor
  · intro h hsb
    exact h.2 ⟨hne, hham, hsb, h.1.2.2⟩
  · intro hns
    refine ⟨⟨hne, hham, ?_⟩, ?_⟩
    · rw [hor]; exact hnS
    · intro hp; exact hns hp.2.2.1

/-- The Kolel slice, exact, plus side: for even `n` (twist 1), `n + 1`
is NEVER a false partner — there the OR is `n + 1` itself, so OR-only
sphenic and partner-exclusion contradict each other. (Measured: all 52
dangerous-Kolel false pairs in band 11 sit on the minus side.) -/
theorem kolelSlice_plus_dangerous (n : ℕ)
    (hto : KolelBrick.trailingOnes n = 0) :
    ¬ FalsePartner_ORonly n (n + 1) := by
  intro h
  have hor : T3Brick.bitOr n (n + 1) = n + 1 :=
    (KolelBrick.kolelORPlus n).mpr hto
  have hsb : T3Brick.Sphenic (n + 1) := hor ▸ h.1.2.2
  exact h.2 ⟨by omega, h.1.2.1, hsb, h.1.2.2⟩

/-- 1281's six false partners, each one exhibited by the sub-mask
theorem: 1280 is the Kolel one; 1, 256, 257, 1024, 1025 are the plain
sub-mask ones (clear one or two of 1281's three 1-bits). -/
theorem falsePartners_1281_six :
    FalsePartner_ORonly 1281 1 ∧ FalsePartner_ORonly 1281 256 ∧
    FalsePartner_ORonly 1281 257 ∧ FalsePartner_ORonly 1281 1024 ∧
    FalsePartner_ORonly 1281 1025 ∧ FalsePartner_ORonly 1281 1280 := by
  have hnS : T3Brick.Sphenic 1281 :=
    ⟨3, 7, 61, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num⟩
  have hham1 : T3Brick.hamming 1281 1 ≤ 2 := by
    show T3Brick.popcount (1281 ^^^ 1) ≤ 2
    rw [show (1281 : ℕ) ^^^ 1 = 2 ^ 8 ^^^ 2 ^ 10 by decide,
      T3Brick.popcount_xor_two_pow (by norm_num : (8 : ℕ) < 10)]
  have hham256 : T3Brick.hamming 1281 256 ≤ 2 := by
    show T3Brick.popcount (1281 ^^^ 256) ≤ 2
    rw [show (1281 : ℕ) ^^^ 256 = 2 ^ 0 ^^^ 2 ^ 10 by decide,
      T3Brick.popcount_xor_two_pow (by norm_num : (0 : ℕ) < 10)]
  have hham257 : T3Brick.hamming 1281 257 ≤ 2 := by
    show T3Brick.popcount (1281 ^^^ 257) ≤ 2
    rw [show (1281 : ℕ) ^^^ 257 = 2 ^ 10 by decide, T3Brick.popcount_two_pow]
    exact one_le_two
  have hham1024 : T3Brick.hamming 1281 1024 ≤ 2 := by
    show T3Brick.popcount (1281 ^^^ 1024) ≤ 2
    rw [show (1281 : ℕ) ^^^ 1024 = 2 ^ 0 ^^^ 2 ^ 8 by decide,
      T3Brick.popcount_xor_two_pow (by norm_num : (0 : ℕ) < 8)]
  have hham1025 : T3Brick.hamming 1281 1025 ≤ 2 := by
    show T3Brick.popcount (1281 ^^^ 1025) ≤ 2
    rw [show (1281 : ℕ) ^^^ 1025 = 2 ^ 8 by decide, T3Brick.popcount_two_pow]
    exact one_le_two
  have hham1280 : T3Brick.hamming 1281 1280 ≤ 2 := by
    show T3Brick.popcount (1281 ^^^ 1280) ≤ 2
    rw [show (1281 : ℕ) ^^^ 1280 = 2 ^ 0 by decide, T3Brick.popcount_two_pow]
    exact one_le_two
  have hns1 : ¬ T3Brick.Sphenic 1 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 2) (v := 2)
    intro ℓ hℓ hd
    rw [Nat.dvd_one] at hd
    exact (hℓ.ne_one hd).elim
  have hns256 : ¬ T3Brick.Sphenic 256 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 256) (ℓ := 2) (by norm_num)
      ⟨64, by norm_num⟩
  have hns257 : ¬ T3Brick.Sphenic 257 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 257) (v := 257)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hns1024 : ¬ T3Brick.Sphenic 1024 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1024) (ℓ := 2) (by norm_num)
      ⟨256, by norm_num⟩
  have hns1025 : ¬ T3Brick.Sphenic 1025 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1025) (ℓ := 5) (by norm_num)
      ⟨41, by norm_num⟩
  have hns1280 : ¬ T3Brick.Sphenic 1280 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1280) (ℓ := 2) (by norm_num)
      ⟨320, by norm_num⟩
  exact ⟨subMask_falsePartner (by decide) hham1
      (subMask_of_or_eq (by decide)) hnS hns1,
    subMask_falsePartner (by decide) hham256
      (subMask_of_or_eq (by decide)) hnS hns256,
    subMask_falsePartner (by decide) hham257
      (subMask_of_or_eq (by decide)) hnS hns257,
    subMask_falsePartner (by decide) hham1024
      (subMask_of_or_eq (by decide)) hnS hns1024,
    subMask_falsePartner (by decide) hham1025
      (subMask_of_or_eq (by decide)) hnS hns1025,
    subMask_falsePartner (by decide) hham1280
      (subMask_of_or_eq (by decide)) hnS hns1280⟩

set_option maxHeartbeats 0
/-- 1281's false partners in width 11 are exactly the six: completeness
by Brick 1 flip-enumeration (66 neighbours) plus divisor counting on
each neighbour's OR value. True partner still exactly 1353 (Brick 1). -/
theorem falsePartners_1281_complete (b : ℕ) (hb : b < 2 ^ 11)
    (h : FalsePartner_ORonly 1281 b) :
    b = 1 ∨ b = 256 ∨ b = 257 ∨ b = 1024 ∨ b = 1025 ∨ b = 1280 := by
  obtain ⟨hne, hham, hsphOR⟩ := h.1
  have hmem : b ∈ T3Brick.flipNeighbours 1281 11 :=
    T3Brick.flipNeighbours_complete 1281 b 11 (by norm_num) hb hham hne
  have hlist : T3Brick.flipNeighbours 1281 11 = [1280, 1283, 1285, 1289, 1297, 1313, 1345, 1409, 1025, 1793, 257, 1282, 1284, 1288, 1296, 1312, 1344, 1408, 1024, 1792, 256, 1287, 1291, 1299, 1315, 1347, 1411, 1027, 1795, 259, 1293, 1301, 1317, 1349, 1413, 1029, 1797, 261, 1305, 1321, 1353, 1417, 1033, 1801, 265, 1329, 1361, 1425, 1041, 1809, 273, 1377, 1441, 1057, 1825, 289, 1473, 1089, 1857, 321, 1153, 1921, 385, 1537, 1, 769] := by decide
  rw [hlist] at hmem
  have hsp1353 : T3Brick.Sphenic 1353 :=
    ⟨3, 11, 41, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num⟩
  have hns1297 : ¬ T3Brick.Sphenic 1297 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1297) (v := 1297)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hns1409 : ¬ T3Brick.Sphenic 1409 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1409) (v := 1409)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1283 : ¬ T3Brick.Sphenic 1283 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1283) (v := 1283)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1285 : ¬ T3Brick.Sphenic 1285 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 5) (v := 257)
    intro ℓ hℓ hd
    have hfact : (1285 : ℕ) = 5 * 257 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1287 : ¬ T3Brick.Sphenic 1287 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1287) (ℓ := 3) (by norm_num) ⟨143, by norm_num⟩
  have hnsOR_1289 : ¬ T3Brick.Sphenic 1289 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1289) (v := 1289)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1291 : ¬ T3Brick.Sphenic 1291 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1291) (v := 1291)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1293 : ¬ T3Brick.Sphenic 1293 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 431)
    intro ℓ hℓ hd
    have hfact : (1293 : ℕ) = 3 * 431 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1299 : ¬ T3Brick.Sphenic 1299 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 433)
    intro ℓ hℓ hd
    have hfact : (1299 : ℕ) = 3 * 433 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1301 : ¬ T3Brick.Sphenic 1301 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1301) (v := 1301)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1305 : ¬ T3Brick.Sphenic 1305 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1305) (ℓ := 3) (by norm_num) ⟨145, by norm_num⟩
  have hnsOR_1313 : ¬ T3Brick.Sphenic 1313 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 13) (v := 101)
    intro ℓ hℓ hd
    have hfact : (1313 : ℕ) = 13 * 101 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1315 : ¬ T3Brick.Sphenic 1315 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 5) (v := 263)
    intro ℓ hℓ hd
    have hfact : (1315 : ℕ) = 5 * 263 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1317 : ¬ T3Brick.Sphenic 1317 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 439)
    intro ℓ hℓ hd
    have hfact : (1317 : ℕ) = 3 * 439 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1321 : ¬ T3Brick.Sphenic 1321 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1321) (v := 1321)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1329 : ¬ T3Brick.Sphenic 1329 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 443)
    intro ℓ hℓ hd
    have hfact : (1329 : ℕ) = 3 * 443 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1345 : ¬ T3Brick.Sphenic 1345 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 5) (v := 269)
    intro ℓ hℓ hd
    have hfact : (1345 : ℕ) = 5 * 269 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1347 : ¬ T3Brick.Sphenic 1347 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 449)
    intro ℓ hℓ hd
    have hfact : (1347 : ℕ) = 3 * 449 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1349 : ¬ T3Brick.Sphenic 1349 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 19) (v := 71)
    intro ℓ hℓ hd
    have hfact : (1349 : ℕ) = 19 * 71 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1361 : ¬ T3Brick.Sphenic 1361 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1361) (v := 1361)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1377 : ¬ T3Brick.Sphenic 1377 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1377) (ℓ := 3) (by norm_num) ⟨153, by norm_num⟩
  have hnsOR_1411 : ¬ T3Brick.Sphenic 1411 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 17) (v := 83)
    intro ℓ hℓ hd
    have hfact : (1411 : ℕ) = 17 * 83 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1413 : ¬ T3Brick.Sphenic 1413 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1413) (ℓ := 3) (by norm_num) ⟨157, by norm_num⟩
  have hnsOR_1417 : ¬ T3Brick.Sphenic 1417 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 13) (v := 109)
    intro ℓ hℓ hd
    have hfact : (1417 : ℕ) = 13 * 109 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1425 : ¬ T3Brick.Sphenic 1425 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1425) (ℓ := 5) (by norm_num) ⟨57, by norm_num⟩
  have hnsOR_1441 : ¬ T3Brick.Sphenic 1441 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 11) (v := 131)
    intro ℓ hℓ hd
    have hfact : (1441 : ℕ) = 11 * 131 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1473 : ¬ T3Brick.Sphenic 1473 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 491)
    intro ℓ hℓ hd
    have hfact : (1473 : ℕ) = 3 * 491 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1793 : ¬ T3Brick.Sphenic 1793 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 11) (v := 163)
    intro ℓ hℓ hd
    have hfact : (1793 : ℕ) = 11 * 163 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1795 : ¬ T3Brick.Sphenic 1795 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 5) (v := 359)
    intro ℓ hℓ hd
    have hfact : (1795 : ℕ) = 5 * 359 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1797 : ¬ T3Brick.Sphenic 1797 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 599)
    intro ℓ hℓ hd
    have hfact : (1797 : ℕ) = 3 * 599 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1801 : ¬ T3Brick.Sphenic 1801 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1801) (v := 1801)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hnsOR_1809 : ¬ T3Brick.Sphenic 1809 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1809) (ℓ := 3) (by norm_num) ⟨201, by norm_num⟩
  have hnsOR_1825 : ¬ T3Brick.Sphenic 1825 :=
    T3Brick.not_sphenic_of_sq_dvd (m := 1825) (ℓ := 5) (by norm_num) ⟨73, by norm_num⟩
  have hnsOR_1857 : ¬ T3Brick.Sphenic 1857 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 3) (v := 619)
    intro ℓ hℓ hd
    have hfact : (1857 : ℕ) = 3 * 619 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  have hnsOR_1921 : ¬ T3Brick.Sphenic 1921 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 17) (v := 113)
    intro ℓ hℓ hd
    have hfact : (1921 : ℕ) = 17 * 113 := by norm_num
    rw [hfact] at hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
    · exact Or.inr (T3Brick.eq_of_dvd_prime hℓ (by norm_num) h)
  fin_cases hmem <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | exact (h.2 ⟨by decide, hham, hsp1353, hsphOR⟩).elim
    | (rw [show T3Brick.bitOr 1281 1283 = 1283 by decide] at hsphOR; exact absurd hsphOR hnsOR_1283)
    | (rw [show T3Brick.bitOr 1281 1285 = 1285 by decide] at hsphOR; exact absurd hsphOR hnsOR_1285)
    | (rw [show T3Brick.bitOr 1281 1289 = 1289 by decide] at hsphOR; exact absurd hsphOR hnsOR_1289)
    | (rw [show T3Brick.bitOr 1281 1297 = 1297 by decide] at hsphOR; exact absurd hsphOR hns1297)
    | (rw [show T3Brick.bitOr 1281 1313 = 1313 by decide] at hsphOR; exact absurd hsphOR hnsOR_1313)
    | (rw [show T3Brick.bitOr 1281 1345 = 1345 by decide] at hsphOR; exact absurd hsphOR hnsOR_1345)
    | (rw [show T3Brick.bitOr 1281 1409 = 1409 by decide] at hsphOR; exact absurd hsphOR hns1409)
    | (rw [show T3Brick.bitOr 1281 1793 = 1793 by decide] at hsphOR; exact absurd hsphOR hnsOR_1793)
    | (rw [show T3Brick.bitOr 1281 1282 = 1283 by decide] at hsphOR; exact absurd hsphOR hnsOR_1283)
    | (rw [show T3Brick.bitOr 1281 1284 = 1285 by decide] at hsphOR; exact absurd hsphOR hnsOR_1285)
    | (rw [show T3Brick.bitOr 1281 1288 = 1289 by decide] at hsphOR; exact absurd hsphOR hnsOR_1289)
    | (rw [show T3Brick.bitOr 1281 1296 = 1297 by decide] at hsphOR; exact absurd hsphOR hns1297)
    | (rw [show T3Brick.bitOr 1281 1312 = 1313 by decide] at hsphOR; exact absurd hsphOR hnsOR_1313)
    | (rw [show T3Brick.bitOr 1281 1344 = 1345 by decide] at hsphOR; exact absurd hsphOR hnsOR_1345)
    | (rw [show T3Brick.bitOr 1281 1408 = 1409 by decide] at hsphOR; exact absurd hsphOR hns1409)
    | (rw [show T3Brick.bitOr 1281 1792 = 1793 by decide] at hsphOR; exact absurd hsphOR hnsOR_1793)
    | (rw [show T3Brick.bitOr 1281 1287 = 1287 by decide] at hsphOR; exact absurd hsphOR hnsOR_1287)
    | (rw [show T3Brick.bitOr 1281 1291 = 1291 by decide] at hsphOR; exact absurd hsphOR hnsOR_1291)
    | (rw [show T3Brick.bitOr 1281 1299 = 1299 by decide] at hsphOR; exact absurd hsphOR hnsOR_1299)
    | (rw [show T3Brick.bitOr 1281 1315 = 1315 by decide] at hsphOR; exact absurd hsphOR hnsOR_1315)
    | (rw [show T3Brick.bitOr 1281 1347 = 1347 by decide] at hsphOR; exact absurd hsphOR hnsOR_1347)
    | (rw [show T3Brick.bitOr 1281 1411 = 1411 by decide] at hsphOR; exact absurd hsphOR hnsOR_1411)
    | (rw [show T3Brick.bitOr 1281 1027 = 1283 by decide] at hsphOR; exact absurd hsphOR hnsOR_1283)
    | (rw [show T3Brick.bitOr 1281 1795 = 1795 by decide] at hsphOR; exact absurd hsphOR hnsOR_1795)
    | (rw [show T3Brick.bitOr 1281 259 = 1283 by decide] at hsphOR; exact absurd hsphOR hnsOR_1283)
    | (rw [show T3Brick.bitOr 1281 1293 = 1293 by decide] at hsphOR; exact absurd hsphOR hnsOR_1293)
    | (rw [show T3Brick.bitOr 1281 1301 = 1301 by decide] at hsphOR; exact absurd hsphOR hnsOR_1301)
    | (rw [show T3Brick.bitOr 1281 1317 = 1317 by decide] at hsphOR; exact absurd hsphOR hnsOR_1317)
    | (rw [show T3Brick.bitOr 1281 1349 = 1349 by decide] at hsphOR; exact absurd hsphOR hnsOR_1349)
    | (rw [show T3Brick.bitOr 1281 1413 = 1413 by decide] at hsphOR; exact absurd hsphOR hnsOR_1413)
    | (rw [show T3Brick.bitOr 1281 1029 = 1285 by decide] at hsphOR; exact absurd hsphOR hnsOR_1285)
    | (rw [show T3Brick.bitOr 1281 1797 = 1797 by decide] at hsphOR; exact absurd hsphOR hnsOR_1797)
    | (rw [show T3Brick.bitOr 1281 261 = 1285 by decide] at hsphOR; exact absurd hsphOR hnsOR_1285)
    | (rw [show T3Brick.bitOr 1281 1305 = 1305 by decide] at hsphOR; exact absurd hsphOR hnsOR_1305)
    | (rw [show T3Brick.bitOr 1281 1321 = 1321 by decide] at hsphOR; exact absurd hsphOR hnsOR_1321)
    | (rw [show T3Brick.bitOr 1281 1417 = 1417 by decide] at hsphOR; exact absurd hsphOR hnsOR_1417)
    | (rw [show T3Brick.bitOr 1281 1033 = 1289 by decide] at hsphOR; exact absurd hsphOR hnsOR_1289)
    | (rw [show T3Brick.bitOr 1281 1801 = 1801 by decide] at hsphOR; exact absurd hsphOR hnsOR_1801)
    | (rw [show T3Brick.bitOr 1281 265 = 1289 by decide] at hsphOR; exact absurd hsphOR hnsOR_1289)
    | (rw [show T3Brick.bitOr 1281 1329 = 1329 by decide] at hsphOR; exact absurd hsphOR hnsOR_1329)
    | (rw [show T3Brick.bitOr 1281 1361 = 1361 by decide] at hsphOR; exact absurd hsphOR hnsOR_1361)
    | (rw [show T3Brick.bitOr 1281 1425 = 1425 by decide] at hsphOR; exact absurd hsphOR hnsOR_1425)
    | (rw [show T3Brick.bitOr 1281 1041 = 1297 by decide] at hsphOR; exact absurd hsphOR hns1297)
    | (rw [show T3Brick.bitOr 1281 1809 = 1809 by decide] at hsphOR; exact absurd hsphOR hnsOR_1809)
    | (rw [show T3Brick.bitOr 1281 273 = 1297 by decide] at hsphOR; exact absurd hsphOR hns1297)
    | (rw [show T3Brick.bitOr 1281 1377 = 1377 by decide] at hsphOR; exact absurd hsphOR hnsOR_1377)
    | (rw [show T3Brick.bitOr 1281 1441 = 1441 by decide] at hsphOR; exact absurd hsphOR hnsOR_1441)
    | (rw [show T3Brick.bitOr 1281 1057 = 1313 by decide] at hsphOR; exact absurd hsphOR hnsOR_1313)
    | (rw [show T3Brick.bitOr 1281 1825 = 1825 by decide] at hsphOR; exact absurd hsphOR hnsOR_1825)
    | (rw [show T3Brick.bitOr 1281 289 = 1313 by decide] at hsphOR; exact absurd hsphOR hnsOR_1313)
    | (rw [show T3Brick.bitOr 1281 1473 = 1473 by decide] at hsphOR; exact absurd hsphOR hnsOR_1473)
    | (rw [show T3Brick.bitOr 1281 1089 = 1345 by decide] at hsphOR; exact absurd hsphOR hnsOR_1345)
    | (rw [show T3Brick.bitOr 1281 1857 = 1857 by decide] at hsphOR; exact absurd hsphOR hnsOR_1857)
    | (rw [show T3Brick.bitOr 1281 321 = 1345 by decide] at hsphOR; exact absurd hsphOR hnsOR_1345)
    | (rw [show T3Brick.bitOr 1281 1153 = 1409 by decide] at hsphOR; exact absurd hsphOR hns1409)
    | (rw [show T3Brick.bitOr 1281 1921 = 1921 by decide] at hsphOR; exact absurd hsphOR hnsOR_1921)
    | (rw [show T3Brick.bitOr 1281 385 = 1409 by decide] at hsphOR; exact absurd hsphOR hns1409)
    | (rw [show T3Brick.bitOr 1281 1537 = 1793 by decide] at hsphOR; exact absurd hsphOR hnsOR_1793)
    | (rw [show T3Brick.bitOr 1281 769 = 1793 by decide] at hsphOR; exact absurd hsphOR hnsOR_1793)

end Brick3

namespace Brick4

/-- `ORMaking b n`: `b` has at least one 1-bit outside `n`'s bits, so
`n ||| b ≠ n` — the OR makes a new number. -/
def ORMaking (b n : ℕ) : Prop := ¬ Brick3.SubMask b n

/-- Bits cleared from `n`: positions where `n` has 1 and `b` has 0.
Counted over `range (max n b + 1)`, which covers every differing bit. -/
def Cleared (n b : ℕ) : ℕ :=
  (Finset.filter (fun i => n.testBit i = true ∧ b.testBit i = false)
    (Finset.range (max n b + 1))).card

/-- Bits set outside `n`: positions where `n` has 0 and `b` has 1. -/
def SetOutside (n b : ℕ) : ℕ :=
  (Finset.filter (fun i => n.testBit i = false ∧ b.testBit i = true)
    (Finset.range (max n b + 1))).card

/-- The swap class: exactly one bit cleared, exactly one bit set. -/
def Swap (n b : ℕ) : Prop := Cleared n b = 1 ∧ SetOutside n b = 1

/-- A Kolel neighbour on its benign side: twist length > 1. -/
def BenignKolel (n b : ℕ) : Prop :=
  (b = n - 1 ∧ 1 < KolelBrick.trailingZeros n + 1) ∨
  (b = n + 1 ∧ 1 < KolelBrick.trailingOnes n + 1)

/-- Hamming distance splits into cleared bits plus set bits: the
differing positions are exactly the 1→0 flips and the 0→1 flips. -/
lemma hamming_eq_cleared_add_set (n b : ℕ) :
    T3Brick.hamming n b = Cleared n b + SetOutside n b := by
  have hbound : ∀ i, (n ^^^ b).testBit i = true → i < max n b + 1 := by
    intro i hi
    rw [Nat.testBit_xor] at hi
    have hi1 : i < n + 1 ∨ i < b + 1 := by
      cases hn : n.testBit i with
      | true => exact Or.inl (T3Brick.lt_succ_of_testBit hn)
      | false =>
        have hb : b.testBit i = true := by
          rw [hn] at hi
          cases hb2 : b.testBit i with
          | true => rfl
          | false => simp [hb2] at hi
        exact Or.inr (T3Brick.lt_succ_of_testBit hb)
    omega
  have hpop : T3Brick.popcount (n ^^^ b) =
      (Finset.filter (fun i => (n ^^^ b).testBit i = true)
        (Finset.range (max n b + 1))).card :=
    T3Brick.popcount_filter_eq (n ^^^ b) (max n b + 1) hbound
  have hunion : Finset.filter (fun i => (n ^^^ b).testBit i = true)
        (Finset.range (max n b + 1)) =
      Finset.filter (fun i => n.testBit i = true ∧ b.testBit i = false)
          (Finset.range (max n b + 1)) ∪
        Finset.filter (fun i => n.testBit i = false ∧ b.testBit i = true)
          (Finset.range (max n b + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hr, hi⟩
      rw [Nat.testBit_xor] at hi
      cases hn : n.testBit i with
      | true =>
        have hb : b.testBit i = false := by
          rw [hn] at hi
          cases hb2 : b.testBit i with
          | false => rfl
          | true => simp [hb2] at hi
        exact Or.inl ⟨hr, rfl, hb⟩
      | false =>
        have hb : b.testBit i = true := by
          rw [hn] at hi
          cases hb2 : b.testBit i with
          | true => rfl
          | false => simp [hb2] at hi
        exact Or.inr ⟨hr, rfl, hb⟩
    · rintro (⟨hr, hn, hb⟩ | ⟨hr, hn, hb⟩)
      · refine ⟨hr, ?_⟩
        rw [Nat.testBit_xor, hn, hb]
        decide
      · refine ⟨hr, ?_⟩
        rw [Nat.testBit_xor, hn, hb]
        decide
  have hdisj : Disjoint
      (Finset.filter (fun i => n.testBit i = true ∧ b.testBit i = false)
        (Finset.range (max n b + 1)))
      (Finset.filter (fun i => n.testBit i = false ∧ b.testBit i = true)
        (Finset.range (max n b + 1))) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1 hi2
    simp [hi1.2.1] at hi2
  show T3Brick.popcount (n ^^^ b) = Cleared n b + SetOutside n b
  rw [hpop, hunion, Finset.card_union_of_disjoint hdisj]
  rfl

/-- Pure-set is impossible for a false partner, provably: if nothing is
cleared, `n`'s bits sit inside `b`'s, so the OR is `b` itself. -/
theorem pureSet_zero {n b : ℕ} (h : Cleared n b = 0) : n ||| b = b := by
  have hsub : Brick3.SubMask n b := by
    intro i hi
    by_contra hb
    have hbf : b.testBit i = false := by
      cases h2 : b.testBit i with
      | true => exact absurd h2 hb
      | false => rfl
    have hmem : i ∈ Finset.filter
        (fun j => n.testBit j = true ∧ b.testBit j = false)
        (Finset.range (max n b + 1)) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hi, hbf⟩
      have hlt := T3Brick.lt_succ_of_testBit hi
      omega
    have hpos : 0 < Cleared n b := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have h2 : b ||| n = b := Brick3.subMask_OR hsub
  apply Nat.eq_of_testBit_eq
  intro i
  have h3 : (b ||| n).testBit i = b.testBit i := by rw [h2]
  rw [Nat.testBit_or] at h3 ⊢
  rw [Bool.or_comm] at h3
  exact h3

/-- Corollary: no false partner has `Cleared = 0` — OR-only-sphenic
would be `Sphenic b`, which a false partner excludes. The same
self-cancellation Brick 3 proved on the Kolel plus side. This kills
the (0,1) and (0,2) classes without counting. -/
theorem pureSet_no_falsePartner {n b : ℕ} (h : Cleared n b = 0) :
    ¬ Brick3.FalsePartner_ORonly n b := by
  intro hfp
  have hor : T3Brick.bitOr n b = b := pureSet_zero h
  have hsb : T3Brick.Sphenic b := hor ▸ hfp.1.2.2
  exact hfp.2 ⟨hfp.1.1, hfp.1.2.1, hsb, hfp.1.2.2⟩

/-- Main theorem (Brick 4 Corrected): swap is the only OR-making
class. An OR-making false partner has exactly one bit cleared,
exactly one bit set, and Hamming distance exactly 2. -/
theorem orMaking_singleClass {n b : ℕ}
    (h : Brick3.FalsePartner_ORonly n b) (hm : ORMaking b n) :
    Swap n b ∧ T3Brick.hamming n b = 2 := by
  have hset : 1 ≤ SetOutside n b := by
    by_contra hc
    push_neg at hc
    have hsub : Brick3.SubMask b n := by
      intro i hi
      by_contra hn
      have hnf : n.testBit i = false := by
        cases h2 : n.testBit i with
        | true => exact absurd h2 hn
        | false => rfl
      have hmem : i ∈ Finset.filter
          (fun j => n.testBit j = false ∧ b.testBit j = true)
          (Finset.range (max n b + 1)) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hnf, hi⟩
        have hlt := T3Brick.lt_succ_of_testBit hi
        omega
      have hpos : 0 < SetOutside n b := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    exact hm hsub
  have hclr : 1 ≤ Cleared n b := by
    by_contra hc
    push_neg at hc
    have h0 : Cleared n b = 0 := by omega
    exact pureSet_no_falsePartner h0 h
  have hid := hamming_eq_cleared_add_set n b
  have hle : T3Brick.hamming n b ≤ 2 := h.1.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-- An OR-making Kolel false partner is benign. Dangerous Kolel
(twist 1) is sub-mask on the minus side (Brick 3) and never a false
partner on the plus side (Brick 3), so OR-making excludes it. -/
theorem orMakingKolel_benign (n b : ℕ) (hb : b = n - 1 ∨ b = n + 1)
    (h : Brick3.FalsePartner_ORonly n b) (hm : ORMaking b n) :
    BenignKolel n b := by
  rcases hb with rfl | rfl
  · have hn : 0 < n := by
      by_contra hc
      have hn0 : n = 0 := by omega
      subst hn0
      exact h.1.1 rfl
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hc
    push_neg at hc
    have htz : KolelBrick.trailingZeros n = 0 := by omega
    exact hm ((Brick3.kolel_is_subMask_slice n hn).1 htz)
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra hc
    push_neg at hc
    have hto : KolelBrick.trailingOnes n = 0 := by omega
    exact Brick3.kolelSlice_plus_dangerous n hto h

/-- The witness: 1129 is a benign Kolel OR-making false partner of
1130. 1130 = 2·5·113 (sphenic), 1129 prime, OR = 1131 = 3·13·29
(sphenic), twist 2 on the minus side, a (1,1) swap. -/
theorem orMakingKolel_witness_1130 :
    Brick3.FalsePartner_ORonly 1130 1129 ∧ ORMaking 1129 1130 ∧
      BenignKolel 1130 1129 := by
  have hOR : T3Brick.bitOr 1130 1129 = 1131 := by decide
  have hsp1131 : T3Brick.Sphenic 1131 :=
    ⟨3, 13, 29, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num⟩
  have hns1129 : ¬ T3Brick.Sphenic 1129 := by
    apply T3Brick.not_sphenic_of_prime_divisors_le2 (u := 1129) (v := 1129)
    intro ℓ hℓ hd
    exact Or.inl (T3Brick.eq_of_dvd_prime hℓ (by norm_num) hd)
  have hham : T3Brick.hamming 1130 1129 ≤ 2 := by
    show T3Brick.popcount (1130 ^^^ 1129) ≤ 2
    rw [show (1130 : ℕ) ^^^ 1129 = 2 ^ 0 ^^^ 2 ^ 1 by decide,
      T3Brick.popcount_xor_two_pow (by norm_num : (0 : ℕ) < 1)]
  have hfp : Brick3.FalsePartner_ORonly 1130 1129 := by
    refine ⟨⟨by decide, hham, ?_⟩, ?_⟩
    · rw [hOR]; exact hsp1131
    · intro hp; exact hns1129 hp.2.2.1
  have hom : ORMaking 1129 1130 := by
    intro hsub
    have h0 := hsub 0 (by decide : (1129).testBit 0 = true)
    have hz : (1130).testBit 0 = false := by decide
    rw [hz] at h0
    simp at h0
  have htz : KolelBrick.trailingZeros 1130 = 1 := by
    show KolelBrick.trailingOnes (1130 - 1) = 1
    unfold KolelBrick.trailingOnes
    apply KolelBrick.find_eq_of _ (by decide)
    intro i hi
    interval_cases i <;> decide
  exact ⟨hfp, hom, Or.inl ⟨rfl, by omega⟩⟩

/-- 1281 has zero OR-making false partners in width 11: its false set
is exactly Brick 3's six, all sub-mask. This cites Brick 3's
completeness; it does not re-prove the six. -/
theorem orMaking_1281 (b : ℕ) (hb : b < 2 ^ 11)
    (h : Brick3.FalsePartner_ORonly 1281 b) : ¬ ORMaking b 1281 := by
  have s1 : Brick3.SubMask 1 1281 := Brick3.subMask_of_or_eq (by decide)
  have s256 : Brick3.SubMask 256 1281 := Brick3.subMask_of_or_eq (by decide)
  have s257 : Brick3.SubMask 257 1281 := Brick3.subMask_of_or_eq (by decide)
  have s1024 : Brick3.SubMask 1024 1281 :=
    Brick3.subMask_of_or_eq (by decide)
  have s1025 : Brick3.SubMask 1025 1281 :=
    Brick3.subMask_of_or_eq (by decide)
  have s1280 : Brick3.SubMask 1280 1281 :=
    Brick3.subMask_of_or_eq (by decide)
  intro hm
  rcases Brick3.falsePartners_1281_complete b hb h with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm s1
  · exact hm s256
  · exact hm s257
  · exact hm s1024
  · exact hm s1025
  · exact hm s1280

end Brick4
