# BSD — a guest module from the BSD programme

This folder holds one arithmetic module that belongs, by subject, to the Birch and Swinnerton-Dyer programme — the author's separate, larger body of work on the elliptic curve 143a1. It sits in this repository because the P versus NP work and the BSD work share the conductor 143 and a handful of arithmetic facts.

In plain language: the module is about the field ℚ(√−143) and the curve E143. Two of its facts are small, exact, and proved; the rest of the BSD story — ranks, L-values, the conjecture itself — lives in the BSD repository, not here.

## What's in it

- `ClassNumberK143.lean` — one file. It defines the curve data and the field ℚ(√−143), states the class-number data, and proves the two arithmetic facts below.

## What is proved here

- `minPolyK_Q_irreducible` — the polynomial X² − X + 36 over ℚ (discriminant −143) is irreducible. Proved, no axiom beyond the classical trio. In the filing record.
- `E143_discriminant` — the discriminant of the curve E143 is −1859. Proved, trio-only. In the filing record.

## What it is not

This module does not prove the Birch and Swinnerton-Dyer conjecture, or any part of it, and nothing in this repository cites it as doing so. One statement in the file (`Cert_Minkowski_bound_K143`) has a contentless form — it holds for trivial reasons and is not cited anywhere as a Minkowski bound. The class number h(ℚ(√−143)) = 10 is recorded here as data; its proof is in the BSD programme's repository (`birch-swinnerton-dyer-143a1`), where the full balance sheet for 143a1 lives.
