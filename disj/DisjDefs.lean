/-
DisjDefs.lean — TARGET 1 (deterministic communication complexity
of DISJOINTNESS), DEFINITIONS DRAFT for David's sign-off.
Pin: Lean / Mathlib v4.12.0 (commit 809c3fb3b5c8f5d7dace56e200b426187516535a).
Record: ~/workspace/pnp-audit/TARGET-1-DISJ-2026-12-08.md.

Definitions and statements only. No proofs. The theorem
statements are given as `Prop`-valued definitions so this file
builds green with no proof holes before sign-off; proof work
begins only after David signs the definitions.

PERMANENT LABEL: this is a restricted-model separation
(deterministic communication complexity). It is not P vs NP
and does not bear on P vs NP.

THE CONVENTION (fixed here, before any proof): inputs are
bitvectors of length `n`; Alice holds `x`, Bob holds `y`. At
each internal node exactly one party speaks, sending one bit
that is a function of that party's own input — the node reached
encodes the public transcript so far, so the bit may be any
function of the speaker's input, chosen per node. The
transcript is public: both parties observe every bit. A leaf
carries the output bit, a function of the transcript alone, so
when the protocol ends BOTH parties know the answer — the
both-parties-know convention. Cost is depth: the worst-case
number of bits sent. Under this convention the trivial
protocol costs `n + 1` (Alice sends her `n` bits; the leaf is
then determined by `x` alone and cannot depend on `y`, so Bob
must send one more bit — the answer), and the theorem is
`D (DISJ n) = n + 1` for `n ≥ 1`.
-/
import Mathlib

namespace Disj

/-- A deterministic communication protocol on inputs of length
`n`: a binary tree. At a `nodeA` node Alice sends the bit
`f x`; at a `nodeB` node Bob sends the bit `f y`; a `leaf`
carries the output bit. -/
inductive Protocol (n : ℕ) : Type
  | leaf (b : Bool) : Protocol n
  | nodeA (f : (Fin n → Bool) → Bool) (zero one : Protocol n) : Protocol n
  | nodeB (f : (Fin n → Bool) → Bool) (zero one : Protocol n) : Protocol n

/-- The output bit the protocol produces on inputs `x, y`. -/
def Protocol.eval : Protocol n → (Fin n → Bool) → (Fin n → Bool) → Bool
  | .leaf b, _, _ => b
  | .nodeA f t₀ t₁, x, y => if f x then t₁.eval x y else t₀.eval x y
  | .nodeB f t₀ t₁, x, y => if f y then t₁.eval x y else t₀.eval x y

/-- Cost: the depth of the tree — the worst-case number of bits
sent. -/
def Protocol.depth : Protocol n → ℕ
  | .leaf _ => 0
  | .nodeA _ t₀ t₁ => max t₀.depth t₁.depth + 1
  | .nodeB _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- The number of leaves. -/
def Protocol.leaves : Protocol n → ℕ
  | .leaf _ => 1
  | .nodeA _ t₀ t₁ => t₀.leaves + t₁.leaves
  | .nodeB _ t₀ t₁ => t₀.leaves + t₁.leaves

/-- The transcript: the bits sent on inputs `x, y`, in order.
Public — both parties observe all of it. -/
def Protocol.transcript : Protocol n → (Fin n → Bool) → (Fin n → Bool) → List Bool
  | .leaf _, _, _ => []
  | .nodeA f t₀ t₁, x, y =>
      f x :: (if f x then t₁.transcript x y else t₀.transcript x y)
  | .nodeB f t₀ t₁, x, y =>
      f y :: (if f y then t₁.transcript x y else t₀.transcript x y)

/-- The label of the leaf a transcript leads to, if the
transcript is complete and consistent with the tree. The output
is a function of the transcript alone — this is the
both-parties-know convention made formal. -/
def Protocol.leafAt : Protocol n → List Bool → Option Bool
  | .leaf b, [] => some b
  | .leaf _, _ :: _ => none
  | .nodeA _ _ _, [] => none
  | .nodeA _ t₀ _t₁, false :: addr => t₀.leafAt addr
  | .nodeA _ _t₀ t₁, true :: addr => t₁.leafAt addr
  | .nodeB _ _ _, [] => none
  | .nodeB _ t₀ _t₁, false :: addr => t₀.leafAt addr
  | .nodeB _ _t₀ t₁, true :: addr => t₁.leafAt addr

/-- A protocol computes a function when its output agrees with
the function on every input pair. -/
def Protocol.Computes (P : Protocol n)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, P.eval x y = f x y

/-- DISJOINTNESS: `DISJ n x y = true` iff `x` and `y`, as
subsets of `Fin n`, are disjoint — no coordinate is `true` in
both. -/
def DISJ (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (∀ i, x i = false ∨ y i = false)

/-- The complement bitvector. -/
def compl (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !(x i)

/-- The fooling-set pairs: `(x, xᶜ)` for each `x`. Every such
pair is disjoint, so `DISJ` takes value `true` on all of them;
the fooling property is that any two distinct pairs have a
cross pair that is not disjoint. -/
def foolingPair (x : Fin n → Bool) : (Fin n → Bool) × (Fin n → Bool) :=
  (x, compl x)

/-- The set of costs at which some protocol computes `f`. -/
def costs (n : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Set ℕ :=
  {c | ∃ P : Protocol n, P.Computes f ∧ P.depth = c}

/-- Deterministic communication complexity: the least cost of
a protocol computing `f`. (`Nat`'s `sInf` of the empty set is
`0`; the set is nonempty for every `f` — a protocol always
exists — which the upper-bound proof exhibits.) -/
noncomputable def D (n : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : ℕ :=
  sInf (costs n f)

/-! ## The statements (for sign-off; no proofs yet) -/

/-- Upper bound: a protocol of depth at most `n + 1` computes
`DISJ n` — Alice sends her `n` bits, Bob sends the answer. -/
def UpperBound (n : ℕ) : Prop :=
  ∃ P : Protocol n, P.Computes (DISJ n) ∧ P.depth ≤ n + 1

/-- Lower bound, leaf form (the fooling-set lemma's
conclusion): any protocol computing `DISJ n` has at least
`2^n + 1` leaves — the `2^n` fooling pairs occupy distinct
leaves, and the input `(a, a)` with `a ≠ ∅`, whose value is
`false`, cannot share a leaf with any of them. -/
def FoolingLeafBound (n : ℕ) : Prop :=
  ∀ P : Protocol n, P.Computes (DISJ n) → 2 ^ n + 1 ≤ P.leaves

/-- Lower bound, depth form: any protocol computing `DISJ n`
has depth at least `n + 1`. -/
def LowerBound (n : ℕ) : Prop :=
  ∀ P : Protocol n, P.Computes (DISJ n) → n + 1 ≤ P.depth

/-- The headline statement at length `n`. -/
def Headline (n : ℕ) : Prop :=
  D n (DISJ n) = n + 1

/-- **The theorem (final form, under the convention above).**
For every `n ≥ 1`, the deterministic communication complexity
of disjointness on `n`-bit inputs is exactly `n + 1`. The
hypothesis `1 ≤ n` is needed: at `n = 0` there is a single
input pair, a lone leaf computes `DISJ 0`, and the complexity
is `0`. -/
def TheoremStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → Headline n

/-! ## Stepping-stone lemma statements (proof phase) -/

/-- The output is determined by the transcript: equal
transcripts give equal outputs. -/
def EvalOfTranscript (n : ℕ) : Prop :=
  ∀ (P : Protocol n) (x₁ x₂ : Fin n → Bool) (y₁ y₂ : Fin n → Bool),
    P.transcript x₁ y₁ = P.transcript x₂ y₂ → P.eval x₁ y₁ = P.eval x₂ y₂

/-- The rectangle (mixing) property: if `(x₁, y₁)` and
`(x₂, y₂)` produce the same transcript, then the mixed input
`(x₁, y₂)` produces that transcript too — the inputs reaching
one leaf form a rectangle `X × Y`. -/
def Mixing (n : ℕ) : Prop :=
  ∀ (P : Protocol n) (x₁ x₂ : Fin n → Bool) (y₁ y₂ : Fin n → Bool),
    P.transcript x₁ y₁ = P.transcript x₂ y₂ →
    P.transcript x₁ y₂ = P.transcript x₁ y₁

end Disj
