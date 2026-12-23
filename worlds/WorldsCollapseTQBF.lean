import WorldsCollapse

/-!
# Worlds — Track 1, File 2 RE-SCOPED: the TQBF collapse oracle

Fired by David, 2026-12-11 ("FIX DECIDERBRICK — TQBF
re-scope"), after the DeciderBrick analysis banked the same
day (`DECIDERBRICK-ANALYSIS-2026-12-11.md`).

## What happened to the old File 2

The old oracle `A` (in `WorldsCollapse.lean`, banked
byte-identical at SHA-256 333c1128… before this file was
written) reads a question by its **length alone**. Length is a
unary channel: naming `(M, x, t)` in a length costs
exponentially many lengths (`codeOf M x t ≥ 2^|x| · t`), and
`reachSet_bounds` caps a polynomial decider's tape far below
that. The decider brick for the old `A` is therefore dead —
not for lack of a construction, but by a counting wall proved
from the banked files' own lemmas. The old file is NOT
modified: its `A`, its outright machinery, and its three
conditional theorems (`collapse_of_brick`,
`pA_eq_npA_of_brick`, `no_relativizing_of_brick`) stand
exactly as banked, about the old oracle, marked by their own
header. This file is the re-scope, not a patch.

## The new oracle

`TQBF` is defined by an **evaluator**, in the classical shape:
a string is read as the code of a quantified Boolean formula,
and the answer is the formula's truth, computed by structural
recursion (`evalQ`). The evaluator never consults the oracle.
There is no self-reference and no correctness equation of the
`a_correct` form — which is why the liar construction has
nothing to contradict here: a machine that queries `TQBF`
receives formula-truth values, full stop.

## What is proved in this file

The evaluator foundation, complete and gated:

* `QBF` — quantified Boolean formulas as data.
* `evalQ` — the evaluator, by structural recursion on the
  formula; `freeVars`; and `evalQ_irrel`: evaluation depends
  only on the assignment's values at free variables (so a
  closed formula has one truth value, assignment-free).
* `encodeQ` / `decodeQBF` — a pairing-code Gödel numbering of
  formulas, with the round trip `decodeQBF_encodeQ` proved.
* `TQBF` — the oracle itself, with its characterization
  `tqbf_bitsOfLen`: on the canonical bit-string of a formula's
  code, `TQBF` answers the formula's truth.

## The brick still missing — named exactly

The collapse under `TQBF` is NOT proved in this file. What
remains is the discharge brick, in three pieces:

1. **The tableau construction**: a function producing, from
   `(M, x, t)`, a closed formula expressing "M accepts x
   within t steps relative to TQBF" — including the universal
   evaluator gadget that expresses, inside a formula, the
   truth of a formula given as data (needed because M's query
   answers are TQBF-truths of strings the run itself writes).
2. **Tableau correctness**: the produced formula's truth
   equals `AccWithinBool TQBF M x t`.
3. **The concrete decider**: a deterministic machine that
   manufactures the tableau formula on its tape within a
   standard polynomial bound, poses it as its one query, and
   routes the answer — with run correctness proved.

When those land, the collapse is re-proved here as NEW
theorems about `TQBF` (the old conditional theorems stay in
their file, about their oracle, superseded not deleted).
Until then: **the collapse side of Track 1 is still
conditional** — the old form banked in `WorldsCollapse.lean`,
the new form open at the brick named above. No separation
claim is made in this file; no claim `SAT ∉ P`.
-/

namespace Worlds

/-- Quantified Boolean formulas, as data. `atom i` is the
free variable with index `i`; `ex i φ` and `all i φ` bind
index `i` in `φ`. -/
inductive QBF where
  | atom (i : ℕ)
  | tt
  | ff
  | and (a b : QBF)
  | or (a b : QBF)
  | not (a : QBF)
  | ex (i : ℕ) (a : QBF)
  | all (i : ℕ) (a : QBF)
deriving DecidableEq, Repr

/-- The evaluator: truth of a formula under an assignment,
by structural recursion on the formula. This is the whole
definition of the new oracle's content — it consults no
oracle, including the one it will define. -/
def evalQ (σ : ℕ → Bool) : QBF → Bool
  | .atom i => σ i
  | .tt => true
  | .ff => false
  | .and a b => evalQ σ a && evalQ σ b
  | .or a b => evalQ σ a || evalQ σ b
  | .not a => !evalQ σ a
  | .ex i a => evalQ (Function.update σ i false) a
      || evalQ (Function.update σ i true) a
  | .all i a => evalQ (Function.update σ i false) a
      && evalQ (Function.update σ i true) a

/-- The free variable indices of a formula. -/
def freeVars : QBF → List ℕ
  | .atom i => [i]
  | .tt => []
  | .ff => []
  | .and a b => freeVars a ++ freeVars b
  | .or a b => freeVars a ++ freeVars b
  | .not a => freeVars a
  | .ex i a => (freeVars a).filter (fun j => decide (j ≠ i))
  | .all i a => (freeVars a).filter (fun j => decide (j ≠ i))

/-- A formula is closed when it has no free variables; a
closed formula's evaluation is its truth, with no assignment
involved. -/
def ClosedQ (φ : QBF) : Prop := freeVars φ = []

/-- Evaluation depends only on the assignment's values at
free variables. Proved by induction on the formula; the
quantifier cases use that updating both assignments at the
bound index keeps them agreeing on the body's free
variables. -/
theorem evalQ_irrel {σ σ' : ℕ → Bool} :
    ∀ {φ : QBF}, (∀ i ∈ freeVars φ, σ i = σ' i) →
      evalQ σ φ = evalQ σ' φ := by
  intro φ
  induction φ generalizing σ σ' with
  | atom i =>
      intro h
      exact h i (by simp [freeVars])
  | tt => intro _; rfl
  | ff => intro _; rfl
  | and a b iha ihb =>
      intro h
      have ha : ∀ i ∈ freeVars a, σ i = σ' i := fun i hi =>
        h i (List.mem_append_left _ hi)
      have hb : ∀ i ∈ freeVars b, σ i = σ' i := fun i hi =>
        h i (List.mem_append_right _ hi)
      show (evalQ σ a && evalQ σ b) = (evalQ σ' a && evalQ σ' b)
      rw [iha ha, ihb hb]
  | or a b iha ihb =>
      intro h
      have ha : ∀ i ∈ freeVars a, σ i = σ' i := fun i hi =>
        h i (List.mem_append_left _ hi)
      have hb : ∀ i ∈ freeVars b, σ i = σ' i := fun i hi =>
        h i (List.mem_append_right _ hi)
      show (evalQ σ a || evalQ σ b) = (evalQ σ' a || evalQ σ' b)
      rw [iha ha, ihb hb]
  | not a iha =>
      intro h
      show (!evalQ σ a) = (!evalQ σ' a)
      rw [iha h]
  | ex i a iha =>
      intro h
      have hagree : ∀ (b : Bool),
          ∀ j ∈ freeVars a,
            Function.update σ i b j = Function.update σ' i b j := by
        intro b j hj
        by_cases hji : j = i
        · subst hji
          simp [Function.update]
        · rw [Function.update_noteq hji, Function.update_noteq hji]
          exact h j (by
            rw [freeVars, List.mem_filter]
            exact ⟨hj, by simp [hji]⟩)
      show (evalQ (Function.update σ i false) a
          || evalQ (Function.update σ i true) a)
        = (evalQ (Function.update σ' i false) a
          || evalQ (Function.update σ' i true) a)
      rw [iha (hagree false), iha (hagree true)]
  | all i a iha =>
      intro h
      have hagree : ∀ (b : Bool),
          ∀ j ∈ freeVars a,
            Function.update σ i b j = Function.update σ' i b j := by
        intro b j hj
        by_cases hji : j = i
        · subst hji
          simp [Function.update]
        · rw [Function.update_noteq hji, Function.update_noteq hji]
          exact h j (by
            rw [freeVars, List.mem_filter]
            exact ⟨hj, by simp [hji]⟩)
      show (evalQ (Function.update σ i false) a
          && evalQ (Function.update σ i true) a)
        = (evalQ (Function.update σ' i false) a
          && evalQ (Function.update σ' i true) a)
      rw [iha (hagree false), iha (hagree true)]

/-- A closed formula has one truth value: every assignment
evaluates it the same. -/
theorem evalQ_closed {φ : QBF} (hφ : ClosedQ φ) (σ σ' : ℕ → Bool) :
    evalQ σ φ = evalQ σ' φ :=
  evalQ_irrel (fun i hi => by
    rw [hφ] at hi
    simp at hi)

/-- The Gödel code of a formula, by `Nat.pair` shells:
tag in the first component, payload in the second. -/
def encodeQ : QBF → ℕ
  | .tt => Nat.pair 0 0
  | .ff => Nat.pair 0 1
  | .atom i => Nat.pair 1 i
  | .not a => Nat.pair 2 (encodeQ a)
  | .and a b => Nat.pair 3 (Nat.pair (encodeQ a) (encodeQ b))
  | .or a b => Nat.pair 4 (Nat.pair (encodeQ a) (encodeQ b))
  | .ex i a => Nat.pair 5 (Nat.pair i (encodeQ a))
  | .all i a => Nat.pair 6 (Nat.pair i (encodeQ a))

/-- Subformulas have strictly smaller codes than the node
above them — the fuel accounting for the decoder. Each step
is `Nat.add_le_pair` (a pairing dominates the sum of its
components) or a component bound. -/
theorem encodeQ_lt_not (a : QBF) :
    encodeQ a < encodeQ (.not a) := by
  show encodeQ a < Nat.pair 2 (encodeQ a)
  have h := Nat.add_le_pair 2 (encodeQ a)
  omega

theorem encodeQ_lt_and_left (a b : QBF) :
    encodeQ a < encodeQ (.and a b) := by
  show encodeQ a < Nat.pair 3 (Nat.pair (encodeQ a) (encodeQ b))
  have h1 := Nat.left_le_pair (encodeQ a) (encodeQ b)
  have h2 := Nat.add_le_pair 3 (Nat.pair (encodeQ a) (encodeQ b))
  omega

theorem encodeQ_lt_and_right (a b : QBF) :
    encodeQ b < encodeQ (.and a b) := by
  show encodeQ b < Nat.pair 3 (Nat.pair (encodeQ a) (encodeQ b))
  have h1 := Nat.right_le_pair (encodeQ a) (encodeQ b)
  have h2 := Nat.add_le_pair 3 (Nat.pair (encodeQ a) (encodeQ b))
  omega

theorem encodeQ_lt_or_left (a b : QBF) :
    encodeQ a < encodeQ (.or a b) := by
  show encodeQ a < Nat.pair 4 (Nat.pair (encodeQ a) (encodeQ b))
  have h1 := Nat.left_le_pair (encodeQ a) (encodeQ b)
  have h2 := Nat.add_le_pair 4 (Nat.pair (encodeQ a) (encodeQ b))
  omega

theorem encodeQ_lt_or_right (a b : QBF) :
    encodeQ b < encodeQ (.or a b) := by
  show encodeQ b < Nat.pair 4 (Nat.pair (encodeQ a) (encodeQ b))
  have h1 := Nat.right_le_pair (encodeQ a) (encodeQ b)
  have h2 := Nat.add_le_pair 4 (Nat.pair (encodeQ a) (encodeQ b))
  omega

theorem encodeQ_lt_ex_index (i : ℕ) (a : QBF) :
    i < encodeQ (.ex i a) := by
  show i < Nat.pair 5 (Nat.pair i (encodeQ a))
  have h1 := Nat.left_le_pair i (encodeQ a)
  have h2 := Nat.add_le_pair 5 (Nat.pair i (encodeQ a))
  omega

theorem encodeQ_lt_ex_body (i : ℕ) (a : QBF) :
    encodeQ a < encodeQ (.ex i a) := by
  show encodeQ a < Nat.pair 5 (Nat.pair i (encodeQ a))
  have h1 := Nat.right_le_pair i (encodeQ a)
  have h2 := Nat.add_le_pair 5 (Nat.pair i (encodeQ a))
  omega

theorem encodeQ_lt_all_index (i : ℕ) (a : QBF) :
    i < encodeQ (.all i a) := by
  show i < Nat.pair 6 (Nat.pair i (encodeQ a))
  have h1 := Nat.left_le_pair i (encodeQ a)
  have h2 := Nat.add_le_pair 6 (Nat.pair i (encodeQ a))
  omega

theorem encodeQ_lt_all_body (i : ℕ) (a : QBF) :
    encodeQ a < encodeQ (.all i a) := by
  show encodeQ a < Nat.pair 6 (Nat.pair i (encodeQ a))
  have h1 := Nat.right_le_pair i (encodeQ a)
  have h2 := Nat.add_le_pair 6 (Nat.pair i (encodeQ a))
  omega

/-- The decoder, by recursion on a fuel bound. Called with
fuel above the code, it inverts `encodeQ`. -/
def decodeF : ℕ → ℕ → Option QBF
  | 0, _ => none
  | f + 1, n =>
      if (Nat.unpair n).1 = 0 then
        if (Nat.unpair n).2 = 0 then some .tt
        else if (Nat.unpair n).2 = 1 then some .ff
        else none
      else if (Nat.unpair n).1 = 1 then
        some (.atom (Nat.unpair n).2)
      else if (Nat.unpair n).1 = 2 then
        (decodeF f (Nat.unpair n).2).map .not
      else if (Nat.unpair n).1 = 3 then
        match decodeF f (Nat.unpair (Nat.unpair n).2).1,
            decodeF f (Nat.unpair (Nat.unpair n).2).2 with
        | some a, some b => some (.and a b)
        | _, _ => none
      else if (Nat.unpair n).1 = 4 then
        match decodeF f (Nat.unpair (Nat.unpair n).2).1,
            decodeF f (Nat.unpair (Nat.unpair n).2).2 with
        | some a, some b => some (.or a b)
        | _, _ => none
      else if (Nat.unpair n).1 = 5 then
        (decodeF f (Nat.unpair (Nat.unpair n).2).2).map
          (.ex (Nat.unpair (Nat.unpair n).2).1)
      else if (Nat.unpair n).1 = 6 then
        (decodeF f (Nat.unpair (Nat.unpair n).2).2).map
          (.all (Nat.unpair (Nat.unpair n).2).1)
      else none

/-- The one-step unfolding of the decoder at positive fuel. -/
theorem decodeF_succ (f n : ℕ) :
    decodeF (f + 1) n =
      if (Nat.unpair n).1 = 0 then
        if (Nat.unpair n).2 = 0 then some .tt
        else if (Nat.unpair n).2 = 1 then some .ff
        else none
      else if (Nat.unpair n).1 = 1 then
        some (.atom (Nat.unpair n).2)
      else if (Nat.unpair n).1 = 2 then
        (decodeF f (Nat.unpair n).2).map .not
      else if (Nat.unpair n).1 = 3 then
        match decodeF f (Nat.unpair (Nat.unpair n).2).1,
            decodeF f (Nat.unpair (Nat.unpair n).2).2 with
        | some a, some b => some (.and a b)
        | _, _ => none
      else if (Nat.unpair n).1 = 4 then
        match decodeF f (Nat.unpair (Nat.unpair n).2).1,
            decodeF f (Nat.unpair (Nat.unpair n).2).2 with
        | some a, some b => some (.or a b)
        | _, _ => none
      else if (Nat.unpair n).1 = 5 then
        (decodeF f (Nat.unpair (Nat.unpair n).2).2).map
          (.ex (Nat.unpair (Nat.unpair n).2).1)
      else if (Nat.unpair n).1 = 6 then
        (decodeF f (Nat.unpair (Nat.unpair n).2).2).map
          (.all (Nat.unpair (Nat.unpair n).2).1)
      else none := rfl

/-- The decoder inverts the encoder whenever the fuel is
above the code. Induction on the formula; each node's
recursive calls sit at strictly smaller codes
(`encodeQ_lt_*`) and so at fuel still above them. -/
theorem decodeF_correct :
    ∀ (φ : QBF) (f : ℕ), encodeQ φ < f →
      decodeF f (encodeQ φ) = some φ := by
  intro φ
  induction φ with
  | tt =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1) (Nat.pair 0 0) = some .tt
          rw [decodeF_succ, Nat.unpair_pair]
          simp
  | ff =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1) (Nat.pair 0 1) = some .ff
          rw [decodeF_succ, Nat.unpair_pair]
          simp
  | atom i =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1) (Nat.pair 1 i) = some (.atom i)
          rw [decodeF_succ, Nat.unpair_pair]
          simp
  | not a iha =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1) (Nat.pair 2 (encodeQ a))
              = some (.not a)
          rw [decodeF_succ, Nat.unpair_pair]
          have hlt : encodeQ a < f := by
            have h1 := encodeQ_lt_not a
            omega
          rw [if_neg (by norm_num), if_neg (by norm_num),
            if_pos rfl, iha f hlt]
          rfl
  | and a b iha ihb =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1)
              (Nat.pair 3 (Nat.pair (encodeQ a) (encodeQ b)))
              = some (.and a b)
          rw [decodeF_succ, Nat.unpair_pair, Nat.unpair_pair]
          have hla : encodeQ a < f := by
            have h1 := encodeQ_lt_and_left a b
            omega
          have hlb : encodeQ b < f := by
            have h1 := encodeQ_lt_and_right a b
            omega
          rw [if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_pos rfl, iha f hla, ihb f hlb]
  | or a b iha ihb =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1)
              (Nat.pair 4 (Nat.pair (encodeQ a) (encodeQ b)))
              = some (.or a b)
          rw [decodeF_succ, Nat.unpair_pair, Nat.unpair_pair]
          have hla : encodeQ a < f := by
            have h1 := encodeQ_lt_or_left a b
            omega
          have hlb : encodeQ b < f := by
            have h1 := encodeQ_lt_or_right a b
            omega
          rw [if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num),
            if_pos rfl, iha f hla, ihb f hlb]
  | ex i a iha =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1)
              (Nat.pair 5 (Nat.pair i (encodeQ a)))
              = some (.ex i a)
          rw [decodeF_succ, Nat.unpair_pair, Nat.unpair_pair]
          have hlt : encodeQ a < f := by
            have h1 := encodeQ_lt_ex_body i a
            omega
          rw [if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_pos rfl, iha f hlt]
          rfl
  | all i a iha =>
      intro f hf
      cases f with
      | zero => simp at hf
      | succ f =>
          show decodeF (f + 1)
              (Nat.pair 6 (Nat.pair i (encodeQ a)))
              = some (.all i a)
          rw [decodeF_succ, Nat.unpair_pair, Nat.unpair_pair]
          have hlt : encodeQ a < f := by
            have h1 := encodeQ_lt_all_body i a
            omega
          rw [if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num),
            if_pos rfl, iha f hlt]
          rfl

/-- Decoding a code: fuel one above the code always
suffices. -/
def decodeQBF (n : ℕ) : Option QBF := decodeF (n + 1) n

/-- The round trip: decoding a formula's code returns the
formula. -/
theorem decodeQBF_encodeQ (φ : QBF) :
    decodeQBF (encodeQ φ) = some φ :=
  decodeF_correct φ (encodeQ φ + 1) (Nat.lt_succ_self _)

/-- The TQBF oracle. A string is read through its bit-value
as a formula code; the answer is the decoded formula's truth
under the empty assignment — meaningful as *the* truth for
the closed formulas the decider will write, by
`evalQ_closed`. Strings that decode to nothing answer
`false`. The definition consults only the evaluator: no
self-reference, no stratification, no correctness equation
for a liar to contradict. -/
def TQBF : Oracle := fun w =>
  match decodeQBF (bitsVal w) with
  | some φ => evalQ (fun _ => false) φ
  | none => false

/-- Characterization: on the canonical bit-string of a
formula's code (any length at which the code fits), `TQBF`
answers the formula's truth. -/
theorem tqbf_bitsOfLen {φ : QBF} {ℓ : ℕ}
    (hℓ : encodeQ φ < 2 ^ ℓ) :
    TQBF (bitsOfLen (encodeQ φ) ℓ) = evalQ (fun _ => false) φ := by
  show (match decodeQBF (bitsVal (bitsOfLen (encodeQ φ) ℓ)) with
    | some φ => evalQ (fun _ => false) φ
    | none => false) = evalQ (fun _ => false) φ
  rw [bitsVal_bitsOfLen, Nat.mod_eq_of_lt hℓ, decodeQBF_encodeQ]

end Worlds
