# Probabilistic — computation that flips coins

Many of the fastest known algorithms toss coins: test a number for primality by trying random bases, and repeat until the chance of error is smaller than the chance of a hardware fault. This area defines the classes for that style of computation — BPP (fast, small error both ways), RP and coRP (error on one side only), ZPP (no error, fast on average), and PP (majority vote) — together with the amplification principle: repeat a coin-flipping test enough times and the error shrinks exponentially.

## What's in it

- `ProbabilisticComplexity.lean` — one file: the class definitions, the amplification bricks (how repetition drives error down), and the shapes of the two famous inclusions, Adleman's BPP ⊆ P/poly and the Sipser–Lautemann BPP ⊆ PH.

## What is proved here

The definitions, and the amplification facts that follow from them. The two famous inclusions are present as theorems, but their proofs run through this tree's loose class model (see the Towers README — in this model, the relevant classes are universal, so the inclusions hold by the definitions' shape).

## What it is not

Adleman's theorem and the Sipser–Lautemann theorem are **not** proved here as literature results, and nothing in this repository cites the versions in this file as those theorems. They stand as correctly-shaped statements about this tree's own definitions, awaiting a repaired model in which they would become real work.
