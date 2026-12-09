# TARGET 1 — DISJ: definitions for David's sign-off

Prepared 2026-12-08, P vs NP room, under the pin record
`~/workspace/pnp-audit/TARGET-1-DISJ-2026-12-08.md`.
Definitions and the theorem's final statement only.
No proof work has been done or started.

**File:** `~/workspace/pnp-audit/disj-lane/DisjDefs.lean`
(box copy `~/brick1-v412/mathlib4/DisjDefs.lean`)
**SHA-256:** f646cfebb7c5b323cc722720d070a0d053092af02b3a4d26751a80cc646ef5c5
**Verdict:** build green at v4.12.0, exit 0, no warnings,
sorry census 0. Statements are `Prop`-valued definitions, so
the file is green before sign-off without any proof holes.

**Permanent label:** restricted-model separation —
deterministic communication complexity. Not P vs NP, and
never to be dressed as bearing on P vs NP.

## The convention (fixed first, per the pin's care point)

- Inputs are bitvectors of length `n`: Alice holds
  `x : Fin n → Bool`, Bob holds `y : Fin n → Bool`.
- A protocol is a binary tree. At each internal node exactly
  one party speaks, sending one bit that is a function of
  that party's own input. The node reached encodes the public
  transcript so far, so the bit may be any function of the
  speaker's input, chosen per node.
- The transcript is public: both parties observe every bit.
- A leaf carries the output bit, a function of the transcript
  alone (`Protocol.leafAt`). When the protocol ends, BOTH
  parties know the answer — the both-parties-know convention.
- Cost is depth: the worst-case number of bits sent
  (`Protocol.depth`).

Under this convention the trivial protocol costs `n + 1`:
Alice sends her `n` bits; the leaf is then determined by `x`
alone and cannot depend on `y`, so Bob must send one more
bit — the answer. The `n` vs `n + 1` split is exactly this
convention, fixed here before any proof.

## Definitions in the file

- `Protocol n` — inductive tree: `leaf b | nodeA f t₀ t₁ |
  nodeB f t₀ t₁`, the node functions `f : (Fin n → Bool) →
  Bool` of the speaker's input alone.
- `Protocol.eval` — the output bit on inputs `x, y`.
- `Protocol.depth` — cost. `Protocol.leaves` — leaf count.
- `Protocol.transcript` — the list of bits sent, in order.
- `Protocol.leafAt` — the leaf label a transcript leads to
  (the output as a function of the transcript alone).
- `Protocol.Computes P f` — `∀ x y, P.eval x y = f x y`.
- `DISJ n x y` — `decide (∀ i, x i = false ∨ y i = false)`:
  true iff no coordinate is true in both.
- `compl x` — the complement bitvector; `foolingPair x =
  (x, compl x)` — the fooling set's pairs.
- `costs n f` — the set of depths of protocols computing
  `f`; `D n f = sInf (costs n f)` — deterministic
  communication complexity.

## The theorem, final form (under the convention)

```
TheoremStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → D n (DISJ n) = n + 1
```

Working forms, stated separately for the proof phase:

- `UpperBound n` — `∃ P, P.Computes (DISJ n) ∧ P.depth ≤ n + 1`.
- `FoolingLeafBound n` — any protocol computing `DISJ n` has
  `2^n + 1 ≤ P.leaves`: the `2^n` fooling pairs occupy
  distinct leaves, and an input `(a, a)` with `a ≠ ∅` (value
  false) cannot share a leaf with any of them (value true).
- `LowerBound n` — any protocol computing `DISJ n` has
  `n + 1 ≤ P.depth` (from the leaf bound and
  `leaves ≤ 2^depth`).

Stepping-stone statements banked with the definitions:
`EvalOfTranscript` (equal transcripts give equal outputs)
and `Mixing` (the rectangle property: if `(x₁, y₁)` and
`(x₂, y₂)` produce the same transcript, so does `(x₁, y₂)`).

## Choices flagged for sign-off

1. **Bitvectors as `Fin n → Bool`** (functions, not
   `Finset (Fin n)` or `List Bool`): complements and the
   `2^n` count are cleanest here.
2. **Cost = depth**, output = leaf label as a function of
   the transcript alone — the both-parties-know convention,
   per the pin.
3. **`D` via `sInf`** of the costs set (nonempty for every
   `f`; the upper-bound proof exhibits a member).
4. **The hypothesis `1 ≤ n`.** At `n = 0` there is one input
   pair and a lone leaf computes `DISJ 0`, so the complexity
   is `0 ≠ 0 + 1`; the classical statement is for `n ≥ 1`
   and the definitions say so.
5. Statements as `Prop`-valued definitions in one
   definitions file; the proof phase replaces each with a
   theorem of the same statement, in this lane, at the pin.

## Status

Definitions banked and compile-verified. Awaiting David's
sign-off. No proof work begun; nothing pushed, merged,
minted, or filed. The Lindemann lane (Stage 1, HermiteBound
next) is untouched by this pin and stands as it was.
