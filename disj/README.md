# Disj — Target 1: the communication complexity of disjointness

**Permanent label: this is a restricted-model separation — deterministic communication complexity. It is not P vs NP, and it does not bear on P vs NP.** That label is in both Lean files' headers and in the definitions document, and it travels with anything taken from this folder.

Target 1 measures the disjointness function DISJ: Alice holds `x : Fin n → Bool`, Bob holds `y`, and a protocol — a binary tree in which one party speaks one bit at a time, the transcript public, cost counted as depth — must decide whether the two sets are disjoint. Under the both-parties-know convention fixed in the definitions (when the protocol ends, both parties know the answer), the trivial protocol costs `n + 1`, and the theorem of this folder is that nothing does better: `D (DISJ n) = n + 1` for `n ≥ 1`.

## What's in it

- `DEFINITIONS.md` — the definitions document prepared for David's sign-off (2026-12-08): the convention, the definitions, and the theorem's final statement, with the lane's pin record. Definitions were signed off before any proof work began.
- `DisjDefs.lean` — the signed definitions and statement-definitions (`Prop`-valued, so the file built green with no proof holes before sign-off). SHA-256 `f646cfeb…`, imported unmodified by the proof file.
- `DisjProof.lean` — the proof phase: the rectangle (mixing) property and the stepping stones, up to the proof of the signed statements — `D (DISJ n) = n + 1` for `n ≥ 1`, with the same statements as the definitions file.

## Gate state

Pin Lean / Mathlib v4.12.0. Sorry census 0; no axiom declarations; no `native_decide` (counted on this tree). The lane's pin record is `../records/TARGET-1-DISJ-2026-12-08.md`.

## The path

This folder is a calibration lane of the P vs NP programme: a complete, exact separation inside a restricted model, kept precisely labelled so it is never dressed as more than it is. It feeds nothing in `worlds/` or `Towers/`, and nothing there depends on it. Its place in the programme is the standing example of the difference between a separation a model *can* prove and the Clay statement, which no result here touches.
