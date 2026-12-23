import WorldsCollapseTQBF

/-!
# Worlds — Track 1, the TABLEAU BRICK, layer 1: the formula system

Fired by David, 2026-12-11 ("BUILD TABLEAU BRICK. Close
collapse under TQBF"). The brick has three pieces: (1) the
tableau construction, including the universal evaluator
gadget; (2) tableau correctness against `AccWithinBool
TQBF`; (3) the concrete decider machine. This file is the
brick's first layer — the formula system the tableau is
written in — banked and gated on its own. It does not modify
`WorldsCollapseTQBF.lean` (14e13d33…) or the old File 2
(333c1128…); both were re-verified byte-identical after this
build.

## What is proved in this layer

* `qAndAll` / `qOrAll` — conjunction and disjunction over a
  list of formulas, with their evaluation characterizations.
* `qExists` — an existential prefix over a list of variable
  indices, with both directions proved: soundness
  (`evalQ_qExists_of`: a satisfying assignment for the body
  whose free variables are covered by the prefix makes the
  prefixed formula true under any assignment) and
  completeness (`evalQ_qExists_complete`: truth of the
  prefixed formula yields a satisfying assignment agreeing
  with the original off the prefix).
* `cellVar` — the tableau's variable allocation: the cell
  at step `s`, position `p`, component `c` is the atom
  `pair s (pair p c)`, injective in all three coordinates.
* `setAssign` — the assignment built from a list of
  (index, value) settings, with its two reading lemmas:
  untouched off the list's keys, and the unique value at a
  key with a unique setting.

These are the pieces every later layer uses: a tableau is a
`qExists` over the cell variables of a `qAndAll` of local
constraints, read through `setAssign`.

## The pieces still open — named exactly

**Piece 1, remaining: the universal evaluator gadget.** A
formula family `univQ L`, with free atoms reading the bits
of a string `w` of length at most `L`, satisfying: for every
`w` with `decodeQBF (bitsVal w) = some φ`,
`evalQ (bit-assignment of w) (univQ L) = evalQ (fun _ =>
false) φ`. No gadget is defined in this layer, and no
theorem in this file depends on one. The gadget is the
self-interpretation of `evalQ` inside its own language; it
is what a query step of the tableau consumes, because a
run's query answer is the truth of a string the run itself
writes.

**Piece 1, remaining: the tableau assembly.** The formula
`tableauQ M x t` — `qExists` over the cells of a `qAndAll`
of the initial-configuration, transition, query (via the
gadget), and acceptance constraints — is assembled in the
next layer, on top of the combinators proved here.

**Piece 2: tableau correctness.** `evalQ (fun _ => false)
(tableauQ M x t) = true ↔ AccWithinBool TQBF M x t = true`,
with the query case resting on the gadget. Not proved in
this layer; no part of it is carried over from the old
oracle's stratification (there is none to carry — the
replacement obligation is this piece itself).

**Piece 3: the concrete decider.** A deterministic machine
manufacturing `tableauQ M x t`'s code string within a
standard polynomial bound, with run correctness. Not built
in this layer.

**Discharge status: File 2 is STILL CONDITIONAL.** The
three theorems (`collapse_of_brick`, `pA_eq_npA_of_brick`,
`no_relativizing_of_brick`) are not yet re-proved under
`TQBF`; their old conditional versions stand in
`WorldsCollapse.lean`, superseded not deleted. No
separation claim is made in this file; no claim `SAT ∉ P`.
-/

namespace Worlds

/-- Conjunction of a list of formulas. -/
def qAndAll : List QBF → QBF
  | [] => .tt
  | φ :: rest => .and φ (qAndAll rest)

/-- A conjunction evaluates to `true` iff every member
does. -/
theorem evalQ_qAndAll (σ : ℕ → Bool) :
    ∀ l : List QBF, evalQ σ (qAndAll l) = true ↔
      ∀ φ ∈ l, evalQ σ φ = true := by
  intro l
  induction l with
  | nil => simp [qAndAll, evalQ]
  | cons φ rest ih =>
      show (evalQ σ φ && evalQ σ (qAndAll rest)) = true ↔ _
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ ψ hψ
        cases List.mem_cons.mp hψ with
        | inl h => subst h; exact h1
        | inr h => exact h2 ψ h
      · intro h
        exact ⟨h φ (List.mem_cons_self _ _),
          fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

/-- Disjunction of a list of formulas. -/
def qOrAll : List QBF → QBF
  | [] => .ff
  | φ :: rest => .or φ (qOrAll rest)

/-- A disjunction evaluates to `true` iff some member
does. -/
theorem evalQ_qOrAll (σ : ℕ → Bool) :
    ∀ l : List QBF, evalQ σ (qOrAll l) = true ↔
      ∃ φ ∈ l, evalQ σ φ = true := by
  intro l
  induction l with
  | nil => simp [qOrAll, evalQ]
  | cons φ rest ih =>
      show (evalQ σ φ || evalQ σ (qOrAll rest)) = true ↔ _
      rw [Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨ψ, hψ, hψt⟩)
        · exact ⟨φ, List.mem_cons_self _ _, h⟩
        · exact ⟨ψ, List.mem_cons_of_mem _ hψ, hψt⟩
      · rintro ⟨ψ, hψ, hψt⟩
        cases List.mem_cons.mp hψ with
        | inl h => subst h; exact Or.inl hψt
        | inr h => exact Or.inr ⟨ψ, h, hψt⟩

/-- An existential prefix over a list of variable indices:
`qExists is φ` binds each index of `is` existentially
around `φ`. -/
def qExists : List ℕ → QBF → QBF
  | [], φ => φ
  | i :: is, φ => .ex i (qExists is φ)

/-- Soundness of the existential prefix: if `τ` satisfies
the body and every free variable of the body is either bound
by the prefix or already agrees between `σ` and `τ`, then
the prefixed formula is true under `σ`. Induction on the
prefix; at each binder, the branch is chosen to be `τ`'s own
value at the bound index. -/
theorem evalQ_qExists_of {φ : QBF} :
    ∀ (is : List ℕ) (σ τ : ℕ → Bool),
      (∀ j ∈ freeVars φ, j ∈ is ∨ σ j = τ j) →
      evalQ τ φ = true → evalQ σ (qExists is φ) = true := by
  intro is
  induction is with
  | nil =>
      intro σ τ h hτ
      have : ∀ j ∈ freeVars φ, σ j = τ j := fun j hj =>
        (h j hj).resolve_left (by simp)
      show evalQ σ φ = true
      rw [evalQ_irrel this]
      exact hτ
  | cons i is ih =>
      intro σ τ h hτ
      show evalQ σ (.ex i (qExists is φ)) = true
      have hstep : evalQ (Function.update σ i (τ i))
          (qExists is φ) = true := by
        apply ih _ τ _ hτ
        intro j hj
        by_cases hji : j = i
        · subst hji
          right
          simp [Function.update]
        · have hupd : Function.update σ i (τ i) j = σ j :=
            Function.update_noteq hji _ _
          rw [hupd]
          cases h j hj with
          | inl hm =>
              cases List.mem_cons.mp hm with
              | inl hji' => exact absurd hji' hji
              | inr hm' => exact Or.inl hm'
          | inr hστ => exact Or.inr hστ
      show (evalQ (Function.update σ i false) (qExists is φ)
          || evalQ (Function.update σ i true) (qExists is φ))
          = true
      cases hb : τ i with
      | false =>
          have : Function.update σ i (τ i)
              = Function.update σ i false := by rw [hb]
          rw [this] at hstep
          simp [hstep]
      | true =>
          have : Function.update σ i (τ i)
              = Function.update σ i true := by rw [hb]
          rw [this] at hstep
          simp [hstep]

/-- Completeness of the existential prefix: if the prefixed
formula is true under `σ`, some assignment agreeing with
`σ` off the prefix satisfies the body. Induction on the
prefix; at each binder, one of the two branches is true and
supplies the witness's value there. -/
theorem evalQ_qExists_complete {φ : QBF} :
    ∀ (is : List ℕ) (σ : ℕ → Bool),
      evalQ σ (qExists is φ) = true →
      ∃ τ : ℕ → Bool, (∀ j, j ∉ is → τ j = σ j) ∧
        evalQ τ φ = true := by
  intro is
  induction is with
  | nil => intro σ h; exact ⟨σ, fun _ _ => rfl, h⟩
  | cons i is ih =>
      intro σ h
      have hbr : (evalQ (Function.update σ i false)
            (qExists is φ) = true)
          ∨ (evalQ (Function.update σ i true)
            (qExists is φ) = true) := by
        have h' : (evalQ (Function.update σ i false)
              (qExists is φ)
            || evalQ (Function.update σ i true)
              (qExists is φ)) = true := h
        rw [Bool.or_eq_true] at h'
        exact h'
      cases hbr with
      | inl hb =>
          obtain ⟨τ, hτoff, hτ⟩ := ih _ hb
          refine ⟨τ, ?_, hτ⟩
          intro j hj
          have hji : j ≠ i := fun hji => hj (by
            rw [hji]; exact List.mem_cons_self _ _)
          have hjis : j ∉ is := fun hjm => hj
            (List.mem_cons_of_mem _ hjm)
          rw [hτoff j hjis]
          exact Function.update_noteq hji _ _
      | inr hb =>
          obtain ⟨τ, hτoff, hτ⟩ := ih _ hb
          refine ⟨τ, ?_, hτ⟩
          intro j hj
          have hji : j ≠ i := fun hji => hj (by
            rw [hji]; exact List.mem_cons_self _ _)
          have hjis : j ∉ is := fun hjm => hj
            (List.mem_cons_of_mem _ hjm)
          rw [hτoff j hjis]
          exact Function.update_noteq hji _ _

/-- The tableau's variable allocation: the cell at step
`s`, tape position `p`, component `c` is the atom with index
`pair s (pair p c)`. -/
def cellVar (s p c : ℕ) : ℕ := Nat.pair s (Nat.pair p c)

/-- The allocation is injective in all three coordinates:
equal cell variables come from equal cells. -/
theorem cellVar_eq_iff {s p c s' p' c' : ℕ} :
    cellVar s p c = cellVar s' p' c' ↔
      s = s' ∧ p = p' ∧ c = c' := by
  constructor
  · intro h
    have h1 := congrArg Nat.unpair h
    simp only [cellVar, Nat.unpair_pair] at h1
    have h2 := congrArg Nat.unpair (Prod.ext_iff.mp h1).2
    simp only [Nat.unpair_pair] at h2
    exact ⟨(Prod.ext_iff.mp h1).1, (Prod.ext_iff.mp h2).1,
      (Prod.ext_iff.mp h2).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The assignment built from a list of settings: later
list entries are applied first, so the head of the list is
the final word at its index. -/
def setAssign (σ : ℕ → Bool) : List (ℕ × Bool) → ℕ → Bool
  | [] => σ
  | (i, b) :: rest => Function.update (setAssign σ rest) i b

/-- A setting list does not touch indices outside its
keys. -/
theorem setAssign_not_key {σ : ℕ → Bool} :
    ∀ (l : List (ℕ × Bool)) {i : ℕ},
      i ∉ l.map Prod.fst → setAssign σ l i = σ i := by
  intro l
  induction l with
  | nil => intro i _; rfl
  | cons p rest ih =>
      intro i hi
      obtain ⟨j, b⟩ := p
      have hj : i ≠ j := by
        intro hji
        apply hi
        rw [List.map_cons, List.mem_cons]
        exact Or.inl hji
      have hrest : i ∉ rest.map Prod.fst := by
        intro hm
        apply hi
        rw [List.map_cons, List.mem_cons]
        exact Or.inr hm
      show Function.update (setAssign σ rest) j b i = σ i
      rw [Function.update_noteq hj, ih hrest]

/-- At an index whose setting in the list is unique, the
built assignment takes that setting's value. -/
theorem setAssign_eq_of_unique {σ : ℕ → Bool} :
    ∀ (l : List (ℕ × Bool)) {i : ℕ} {b : Bool},
      (i, b) ∈ l → (∀ b', (i, b') ∈ l → b' = b) →
      setAssign σ l i = b := by
  intro l
  induction l with
  | nil => intro i b h _; simp at h
  | cons p rest ih =>
      intro i b hm huniq
      obtain ⟨j, c⟩ := p
      show Function.update (setAssign σ rest) j c i = b
      by_cases hji : j = i
      · subst hji
        have hcb : c = b := huniq c (List.mem_cons_self _ _)
        subst hcb
        simp [Function.update]
      · have hmem : (i, b) ∈ rest := by
          cases List.mem_cons.mp hm with
          | inl h =>
              exact absurd (congrArg Prod.fst h).symm hji
          | inr h => exact h
        rw [Function.update_noteq (Ne.symm hji)]
        exact ih hmem (fun b' hb' =>
          huniq b' (List.mem_cons_of_mem _ hb'))

end Worlds
