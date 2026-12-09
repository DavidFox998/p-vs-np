import Mathlib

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
