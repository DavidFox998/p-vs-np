/-
DisjProof.lean — TARGET 1, proof phase: the deterministic
communication complexity of DISJOINTNESS, `D (DISJ n) = n + 1`
for `n ≥ 1`, under the both-parties-know convention.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
Definitions: `DisjDefs.lean` (signed off 2026-12-08,
SHA-256 f646cfeb…), imported unmodified. The theorems here
prove the signed statement-definitions of that file, with the
same statements.

PERMANENT LABEL: this is a restricted-model separation
(deterministic communication complexity). It is not P vs NP
and does not bear on P vs NP.

Working tree only; no commit, no push.
-/
import Mathlib
import DisjDefs

namespace Disj

/-! ## Stepping stones: the transcript determines the output,
and the rectangle (mixing) property. -/

/-- The rectangle (mixing) property, raw form: if `(x₁, y₁)`
and `(x₂, y₂)` produce the same transcript, then the mixed
input `(x₁, y₂)` produces that transcript too. -/
theorem mixing_lemma : ∀ (P : Protocol n) (x₁ x₂ : Fin n → Bool)
    (y₁ y₂ : Fin n → Bool),
    P.transcript x₁ y₁ = P.transcript x₂ y₂ →
    P.transcript x₁ y₂ = P.transcript x₁ y₁ := by
  intro P
  induction P with
  | leaf b =>
    intro x₁ x₂ y₁ y₂ _
    rfl
  | nodeA f t₀ t₁ ih₀ ih₁ =>
    intro x₁ x₂ y₁ y₂ h
    simp only [Protocol.transcript] at h ⊢
    rw [List.cons.injEq] at h
    obtain ⟨hf, ht⟩ := h
    cases hb : f x₁
    · have hf2 : f x₂ = false := by rw [← hf, hb]
      simp only [hb, hf2, Bool.false_eq_true, if_false] at ht ⊢
      rw [ih₀ x₁ x₂ y₁ y₂ ht]
    · have hf2 : f x₂ = true := by rw [← hf, hb]
      simp only [hb, hf2, if_true] at ht ⊢
      rw [ih₁ x₁ x₂ y₁ y₂ ht]
  | nodeB f t₀ t₁ ih₀ ih₁ =>
    intro x₁ x₂ y₁ y₂ h
    simp only [Protocol.transcript] at h ⊢
    rw [List.cons.injEq] at h
    obtain ⟨hf, ht⟩ := h
    cases hb : f y₁
    · have hf2 : f y₂ = false := by rw [← hf, hb]
      simp only [hb, hf2, Bool.false_eq_true, if_false] at ht ⊢
      rw [ih₀ x₁ x₂ y₁ y₂ ht]
    · have hf2 : f y₂ = true := by rw [← hf, hb]
      simp only [hb, hf2, if_true] at ht ⊢
      rw [ih₁ x₁ x₂ y₁ y₂ ht]

/-- The output is determined by the transcript, raw form:
equal transcripts give equal outputs. -/
theorem eval_of_transcript_lemma : ∀ (P : Protocol n)
    (x₁ x₂ : Fin n → Bool) (y₁ y₂ : Fin n → Bool),
    P.transcript x₁ y₁ = P.transcript x₂ y₂ →
    P.eval x₁ y₁ = P.eval x₂ y₂ := by
  intro P
  induction P with
  | leaf b =>
    intro x₁ x₂ y₁ y₂ _
    rfl
  | nodeA f t₀ t₁ ih₀ ih₁ =>
    intro x₁ x₂ y₁ y₂ h
    simp only [Protocol.transcript] at h
    rw [List.cons.injEq] at h
    obtain ⟨hf, ht⟩ := h
    simp only [Protocol.eval]
    cases hb : f x₁
    · have hf2 : f x₂ = false := by rw [← hf, hb]
      simp only [hb, hf2, Bool.false_eq_true, if_false] at ht ⊢
      exact ih₀ x₁ x₂ y₁ y₂ ht
    · have hf2 : f x₂ = true := by rw [← hf, hb]
      simp only [hb, hf2, if_true] at ht ⊢
      exact ih₁ x₁ x₂ y₁ y₂ ht
  | nodeB f t₀ t₁ ih₀ ih₁ =>
    intro x₁ x₂ y₁ y₂ h
    simp only [Protocol.transcript] at h
    rw [List.cons.injEq] at h
    obtain ⟨hf, ht⟩ := h
    simp only [Protocol.eval]
    cases hb : f y₁
    · have hf2 : f y₂ = false := by rw [← hf, hb]
      simp only [hb, hf2, Bool.false_eq_true, if_false] at ht ⊢
      exact ih₀ x₁ x₂ y₁ y₂ ht
    · have hf2 : f y₂ = true := by rw [← hf, hb]
      simp only [hb, hf2, if_true] at ht ⊢
      exact ih₁ x₁ x₂ y₁ y₂ ht

/-- The signed stepping stone `Mixing`, as a theorem. -/
theorem mixing (n : ℕ) : Mixing n := mixing_lemma

/-- The signed stepping stone `EvalOfTranscript`, as a
theorem. -/
theorem evalOfTranscript (n : ℕ) : EvalOfTranscript n :=
  eval_of_transcript_lemma

/-! ## Facts about `DISJ` -/

/-- Every fooling pair is disjoint: `DISJ n x (compl x) =
true`. -/
theorem disj_compl_self (x : Fin n → Bool) : DISJ n x (compl x) = true := by
  rw [DISJ, decide_eq_true_eq]
  intro i
  cases h : x i <;> simp [compl, h]

/-- A shared `true` coordinate makes `DISJ` false. -/
theorem disj_false_of {x y : Fin n → Bool} (i : Fin n)
    (hx : x i = true) (hy : y i = true) : DISJ n x y = false := by
  rw [DISJ, decide_eq_false_iff_not]
  intro h
  have h2 := h i
  rw [hx, hy] at h2
  simp at h2

/-- The all-`true` vector against itself is not disjoint
(for `n ≥ 1`). -/
theorem disj_allTrue_self (hn : 1 ≤ n) :
    DISJ n (fun _ => true) (fun _ => true) = false :=
  disj_false_of ⟨0, hn⟩ rfl rfl

/-! ## Leaf counting via root-to-leaf paths -/

/-- The set of root-to-leaf paths (transcripts) of a
protocol: each leaf contributes exactly one path. -/
def Protocol.paths : Protocol n → Finset (List Bool)
  | .leaf _ => {[]}
  | .nodeA _ t₀ t₁ => t₀.paths.image (false :: ·) ∪ t₁.paths.image (true :: ·)
  | .nodeB _ t₀ t₁ => t₀.paths.image (false :: ·) ∪ t₁.paths.image (true :: ·)

private theorem injective_cons (b : Bool) :
    Function.Injective (b :: ·) :=
  fun a b' h => by simpa using congrArg List.tail h

private theorem paths_disjoint (t₀ t₁ : Protocol n) :
    Disjoint (t₀.paths.image (false :: ·)) (t₁.paths.image (true :: ·)) := by
  rw [Finset.disjoint_left]
  rintro l hl hl'
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hl
  obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp hl'
  rw [← hp] at hp'
  have h2 := (List.cons.injEq true p' false p).mp hp'
  exact Bool.noConfusion h2.1

/-- The number of leaves is the number of root-to-leaf
paths. -/
theorem leaves_eq_card_paths : ∀ P : Protocol n, P.leaves = P.paths.card := by
  intro P
  induction P with
  | leaf b => rfl
  | nodeA f t₀ t₁ ih₀ ih₁ =>
    simp only [Protocol.leaves, Protocol.paths]
    rw [Finset.card_union_of_disjoint (paths_disjoint t₀ t₁),
      Finset.card_image_of_injective _ (injective_cons false),
      Finset.card_image_of_injective _ (injective_cons true), ← ih₀, ← ih₁]
  | nodeB f t₀ t₁ ih₀ ih₁ =>
    simp only [Protocol.leaves, Protocol.paths]
    rw [Finset.card_union_of_disjoint (paths_disjoint t₀ t₁),
      Finset.card_image_of_injective _ (injective_cons false),
      Finset.card_image_of_injective _ (injective_cons true), ← ih₀, ← ih₁]

/-- The transcript of any input pair is one of the
protocol's root-to-leaf paths. -/
theorem transcript_mem_paths : ∀ (P : Protocol n) (x y : Fin n → Bool),
    P.transcript x y ∈ P.paths := by
  intro P
  induction P with
  | leaf _ =>
    intro _ _
    simp [Protocol.paths, Protocol.transcript]
  | nodeA f t₀ t₁ ih₀ ih₁ =>
    intro x y
    simp only [Protocol.transcript, Protocol.paths]
    cases hb : f x
    · simp only [hb, Bool.false_eq_true, if_false]
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨t₀.transcript x y, ih₀ x y, rfl⟩
    · simp only [hb, if_true]
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨t₁.transcript x y, ih₁ x y, rfl⟩
  | nodeB f t₀ t₁ ih₀ ih₁ =>
    intro x y
    simp only [Protocol.transcript, Protocol.paths]
    cases hb : f y
    · simp only [hb, Bool.false_eq_true, if_false]
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨t₀.transcript x y, ih₀ x y, rfl⟩
    · simp only [hb, if_true]
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨t₁.transcript x y, ih₁ x y, rfl⟩

/-! ## The fooling-set leaf bound -/

/-- The cross pair at a coordinate where `x` and `x'`
differ (with `x i = true`, `x' i = false`) is not
disjoint: `DISJ n x (compl x') = false`. -/
theorem cross_false {x x' : Fin n → Bool} (i : Fin n)
    (hxi : x i = true) (hx'i : x' i = false) :
    DISJ n x (compl x') = false := by
  apply disj_false_of i hxi
  simp [compl, hx'i]

/-- The fooling contradiction: if two fooling pairs had
the same transcript, mixing would force a cross pair to
be both disjoint and not disjoint. -/
theorem fooling_aux (P : Protocol n) (hP : P.Computes (DISJ n))
    {x x' : Fin n → Bool}
    (h : P.transcript x (compl x) = P.transcript x' (compl x'))
    (i : Fin n) (hxi : x i = true) (hx'i : x' i = false) : False := by
  have hmix := mixing_lemma P x x' (compl x) (compl x') h
  have hev := eval_of_transcript_lemma P x x (compl x') (compl x) hmix
  rw [hP, hP, disj_compl_self, cross_false i hxi hx'i] at hev
  exact Bool.noConfusion hev

/-- The fooling pairs occupy distinct leaves: the map
`x ↦ transcript of (x, compl x)` is injective for any
protocol computing `DISJ n`. -/
theorem transcript_fooling_injective (P : Protocol n)
    (hP : P.Computes (DISJ n)) :
    Function.Injective (fun x => P.transcript x (compl x)) := by
  intro x x' h
  by_contra hne
  have hex : ∃ i, x i ≠ x' i := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  cases h1 : x i <;> cases h2 : x' i
  · exact hi (h1.trans h2.symm)
  · exact fooling_aux P hP h.symm i h2 h1
  · exact fooling_aux P hP h i h1 h2
  · exact hi (h1.trans h2.symm)

/-- The signed `FoolingLeafBound`, as a theorem. Stated
under the hypothesis `1 ≤ n` — the same convention the
signed `TheoremStatement` carries — because the bound is
false at `n = 0`: there the single input pair is disjoint
and a lone leaf (1 leaf) computes `DISJ 0`, while
`2^0 + 1 = 2`. The extra leaf in the count is the
transcript of `(a, a)` for `a` the all-`true` vector,
which needs a coordinate to exist. -/
theorem foolingLeafBound (n : ℕ) (hn : 1 ≤ n) : FoolingLeafBound n := by
  intro P hP
  classical
  set S := Finset.univ.image (fun x => P.transcript x (compl x)) with hS
  have hτ : P.transcript (fun _ => true) (fun _ => true) ∈ P.paths :=
    transcript_mem_paths P _ _
  have hSsub : S ⊆ P.paths := by
    intro l hl
    rw [hS, Finset.mem_image] at hl
    obtain ⟨x, _, rfl⟩ := hl
    exact transcript_mem_paths P x (compl x)
  have hτnot : P.transcript (fun _ => true) (fun _ => true) ∉ S := by
    intro hmem
    rw [hS, Finset.mem_image] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    have hev := eval_of_transcript_lemma P x (fun _ => true)
      (compl x) (fun _ => true) hx
    rw [hP, hP, disj_compl_self, disj_allTrue_self hn] at hev
    exact Bool.noConfusion hev
  have hcardS : S.card = 2 ^ n := by
    rw [hS, Finset.card_image_of_injective _
      (transcript_fooling_injective P hP),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  calc 2 ^ n + 1 = S.card + 1 := by rw [hcardS]
    _ = (insert (P.transcript (fun _ => true) (fun _ => true)) S).card :=
      (Finset.card_insert_of_not_mem hτnot).symm
    _ ≤ P.paths.card :=
      Finset.card_le_card (Finset.insert_subset hτ hSsub)
    _ = P.leaves := (leaves_eq_card_paths P).symm

/-! ## From leaves to depth -/

/-- A binary tree of depth `d` has at most `2^d` leaves. -/
theorem leaves_le_pow_depth : ∀ P : Protocol n, P.leaves ≤ 2 ^ P.depth := by
  intro P
  induction P with
  | leaf _ => simp [Protocol.leaves, Protocol.depth]
  | nodeA f t₀ t₁ ih₀ ih₁ =>
    simp only [Protocol.leaves, Protocol.depth]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ (max t₀.depth t₁.depth) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ (max t₀.depth t₁.depth) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have _h2 : 2 ^ (max t₀.depth t₁.depth + 1)
        = 2 ^ max t₀.depth t₁.depth + 2 ^ max t₀.depth t₁.depth := by
      rw [pow_succ]; ring
    omega
  | nodeB f t₀ t₁ ih₀ ih₁ =>
    simp only [Protocol.leaves, Protocol.depth]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ (max t₀.depth t₁.depth) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ (max t₀.depth t₁.depth) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have _h2 : 2 ^ (max t₀.depth t₁.depth + 1)
        = 2 ^ max t₀.depth t₁.depth + 2 ^ max t₀.depth t₁.depth := by
      rw [pow_succ]; ring
    omega

/-- The signed `LowerBound`, as a theorem, under the
same `1 ≤ n` convention as `TheoremStatement` (false at
`n = 0`: a lone leaf has depth `0 < 0 + 1` and computes
`DISJ 0`). -/
theorem lowerBound (n : ℕ) (hn : 1 ≤ n) : LowerBound n := by
  intro P hP
  have h1 := foolingLeafBound n hn P hP
  have h2 := leaves_le_pow_depth P
  have h3 : 2 ^ n < 2 ^ P.depth :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans h1 h2)
  by_contra hc
  push_neg at hc
  have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hc
  omega

/-! ## The upper bound: the explicit protocol -/

/-- The explicit protocol. Alice sends her bits at the
coordinates of `coords`, in order; `x₀` accumulates the
partial assignment learned so far. When the list is
exhausted, Bob sends the answer `DISJ n x₀ y` — one bit —
and the leaf carries it. -/
def build : List (Fin n) → (Fin n → Bool) → Protocol n
  | [], x₀ =>
    Protocol.nodeB (fun y => DISJ n x₀ y) (Protocol.leaf false)
      (Protocol.leaf true)
  | i :: rest, x₀ =>
    Protocol.nodeA (fun x => x i)
      (build rest (Function.update x₀ i false))
      (build rest (Function.update x₀ i true))

/-- The depth of `build coords x₀` is exactly
`coords.length + 1`. -/
theorem depth_build : ∀ (coords : List (Fin n)) (x₀ : Fin n → Bool),
    (build coords x₀).depth = coords.length + 1 := by
  intro coords
  induction coords with
  | nil =>
    intro _
    rfl
  | cons i rest ih =>
    intro x₀
    simp only [build, Protocol.depth, List.length_cons]
    rw [ih, ih, max_self]

/-- Correctness of `build`: if `x₀` agrees with the true
input `x` at every coordinate outside `coords`, then
`build coords x₀` outputs `DISJ n x y`. -/
theorem build_eval : ∀ (coords : List (Fin n)) (x₀ x y : Fin n → Bool),
    (∀ i, i ∉ coords → x₀ i = x i) →
    (build coords x₀).eval x y = DISJ n x y := by
  intro coords
  induction coords with
  | nil =>
    intro x₀ x y hinv
    have hxx : x₀ = x := by
      funext i
      exact hinv i (List.not_mem_nil i)
    simp only [build, Protocol.eval]
    rw [hxx]
    cases h : DISJ n x y <;> simp [h]
  | cons i rest ih =>
    intro x₀ x y hinv
    simp only [build, Protocol.eval]
    by_cases hb : x i = true
    · rw [if_pos hb]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [Function.update_same]
        exact hb.symm
      · have hnot : j ∉ i :: rest := by
          rw [List.mem_cons]
          push_neg
          exact ⟨hji, hj⟩
        rw [Function.update_noteq hji]
        exact hinv j hnot
    · have hbf : x i = false := by
        cases h : x i
        · rfl
        · exact absurd h hb
      rw [if_neg hb]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [Function.update_same]
        exact hbf.symm
      · have hnot : j ∉ i :: rest := by
          rw [List.mem_cons]
          push_neg
          exact ⟨hji, hj⟩
        rw [Function.update_noteq hji]
        exact hinv j hnot

/-- The signed `UpperBound`, as a theorem (all `n`): the
protocol `build (List.finRange n) (fun _ => false)` —
Alice sends her `n` bits, Bob sends the answer — computes
`DISJ n` at depth exactly `n + 1`. -/
theorem upperBound (n : ℕ) : UpperBound n := by
  refine ⟨build (List.finRange n) (fun _ => false), ?_, ?_⟩
  · intro x y
    apply build_eval
    intro i hi
    exact absurd (List.mem_finRange i) hi
  · rw [depth_build, List.length_finRange]

/-! ## The headline -/

/-- The signed `Headline`, as a theorem: for `n ≥ 1`,
`D n (DISJ n) = n + 1`. -/
theorem headline (n : ℕ) (hn : 1 ≤ n) : Headline n := by
  have hmem : n + 1 ∈ costs n (DISJ n) := by
    refine ⟨build (List.finRange n) (fun _ => false), ?_, ?_⟩
    · intro x y
      apply build_eval
      intro i hi
      exact absurd (List.mem_finRange i) hi
    · rw [depth_build, List.length_finRange]
  show sInf (costs n (DISJ n)) = n + 1
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hne : (costs n (DISJ n)).Nonempty := ⟨n + 1, hmem⟩
    obtain ⟨P, hP, hPd⟩ := Nat.sInf_mem hne
    have hlb := lowerBound n hn P hP
    omega

/-- The signed `TheoremStatement`, as a theorem: for
every `n ≥ 1`, the deterministic communication complexity
of disjointness on `n`-bit inputs is exactly `n + 1`
(both-parties-know convention; a restricted-model
separation — not P vs NP). -/
theorem theoremStatement : TheoremStatement :=
  fun n hn => headline n hn

end Disj
