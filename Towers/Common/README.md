# Common — the conductor constants

This folder holds the shared arithmetic constants for the whole library, in one place, so every other area uses the same numbers.

The number at the centre is 143 = 11 × 13, the conductor of the elliptic curve 143a1 (the BSD programme's worked example). Around it sit the constants the programme uses again and again: Euler's totient φ(143) = 120, the genus 13 of the modular curve X₀(143), the class number 10 of ℚ(√−143), and a large prime, p5 = 3993746143633, used by the ConductorHash checker in the PvsNP area.

## What's in it

- `Conductor.lean` — the constants file. It defines a small data structure (`ConductorData`) holding the constants, states the totient value, the genus and class-number links, and the exceptional-prime set S₄ = {2, 3, 19, 191}.
- `Eutheos1419.lean` — a standalone derivation file (core Lean only, no Mathlib import): the isopsephia sum of εὐθέως — 5 + 400 + 9 + 5 + 800 + 200 — proved equal to 1419 by kernel `decide`, with the factorisation 1419 = 3 · 11 · 43 and the tunnel value 1419 mod 143 = 132 proved the same way. It has its own page beside it, `Eutheos1419-README.md` (marked draft there, not filed). It is not one of the library's 39 build modules; it stands in this folder because 1419 is built from this folder's constants (143 = 11 × 13 above).

## What is proved here

Small arithmetic, proved properly:

- `conductor_phi_link` — φ(143) = 120, proved by kernel computation (`decide`), with no axiom beyond the classical trio. This theorem is in the filing record.
- The genus and class-number links are stated as equalities between the stored constants and proved by `rfl` — they say the table is consistent with itself, nothing more.

## What it is not

This folder does not prove anything about elliptic curves, modular curves, or class numbers from first principles. The genus and class number are recorded values — the class number h(ℚ(√−143)) = 10 is proved in the BSD programme's own repository, not here. An earlier version of this README said the constants were proved by `native_decide`; that is no longer how the totient is proved, and `native_decide` proofs do not pass this project's axiom gate in any case.
