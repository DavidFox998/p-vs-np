# Niven — π is irrational, from scratch

Niven's 1947 proof that π is irrational, formalized in three files at the v4.12.0 pin — from scratch, because Mathlib at this pin has no `irrational_pi`. The closing theorem is named accordingly: **`irrational_pi_v4120`**, not the Mathlib name, by design.

The proof's shape, as the files divide it: for `f_n(x) = x^n (a − bx)^n / n!`, the alternating sum of even derivatives `F_n` satisfies `∫₀^π f_n sin = F_n(0) + F_n(π)`; the endpoint values are integers, so the integral is a positive integer — and for large `n` the integral lies strictly between 0 and 1. No such integer exists, so π cannot be rational.

## What's in it

- `NivenPoly.lean` (file 1 of 3) — the polynomial and its core facts: `f_n ≥ 0` on `[0, π]`, vanishing at both endpoints, every derivative at 0 and at π an integer, and the bound `f_n ≤ (π a)^n / n!`.
- `NivenIntegral.lean` (file 2 of 3) — `F_n`, the alternating sum of even derivatives; the identity `∫₀^π f_n sin = F_n(0) + F_n(π)`; positivity of the integral, and its smallness for large `n`.
- `NivenPi.lean` (file 3 of 3) — the contradiction: `F_N(0) + F_N(π)` is a positive integer (File 1's integrality through File 2's `F`) and equals an integral in `(0, 1)` for the `N` chosen from File 2 — hence `irrational_pi_v4120`.

## Gate state

Axiom-Zero, stated in each file's header: no axiom declarations, no sorry, no `native_decide` — and counted so on this tree (each count zero). Pin: Lean v4.12.0, Mathlib commit `809c3fb3…`.

## The path

This lane is closed: the three files are the whole build, and the theorem stands at the name above. It is the companion transcendence-adjacent lane to `../lindemann/` (whose Stage 1 plan records this lane's environment as its own starting point) — irrationality here, transcendence there, each proved at the same pin under the same gate.
