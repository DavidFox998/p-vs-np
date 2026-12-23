# Lindemann — the transcendence lane: e, then π

Two classical transcendence proofs, formalized from scratch at the v4.12.0 pin, in two stages. Stage 1 is Hermite's proof that `e` is transcendental. Stage 2 is the Lindemann build — Hermite's machine at a nonzero algebraic exponent — closing with π transcendental. The lane's plans, progress logs, blocker, and re-scope plan are kept in `../records/`, and the stage verdicts below are taken from those records.

## Stage 1 — HERMITE (complete, banked 2026-12-08)

Four files, in order; each is imported by the next, not re-proved:

- `HermitePoly.lean` (file 1) — Hermite's polynomial over ℤ and the integrality package at 0: `(p−1)! ∣ F(k)` for `k ≤ d`, carried as divisibility.
- `HermiteIntegral.lean` (file 2) — the analytic package over ℝ: the telescope identity for the weight `e^{−t}`, the integral `∫₀^∞ e^{−t} q = F(0)`, and the shift identity the assembly consumes.
- `HermiteBound.lean` (file 3) — the sup bounds and the remainder estimate whose normalized form `C^p / (p−1)!` tends to 0 through primes.
- `HermiteE.lean` (file 4) — assembly only: the collision of Files 1–3, closing at **`transcendental_e_v4120 : Transcendental ℚ (Real.exp 1)`**.

Recorded at banking (SHA-256, from the stage log): HermitePoly `35646e71…`, HermiteIntegral `c1fc8062…`, HermiteBound `479b287c…`, HermiteE `7808a443…` — trio-only, zero sorry.

## Stage 2 — LINDEMANN (complete, 2026-12-09)

- `LindemannTransport.lean` (2A) — the transport line: if π is algebraic over ℚ, then `I·π` is algebraic over ℚ in ℂ, by polynomial reuse.
- `LindemannExp.lean` (2B) — Euler's identity in the form the assembly consumes, `exp (I * π) = -1`, bridged from Mathlib's statement, not rewritten.
- `LindemannData.lean` (2C-1) — the data package: for algebraic `α`, the primitive integer multiple `M` of its minimal polynomial, its leading coefficient and degree, and the basic facts.
- `LindemannPsi.lean` (2C-2) — the polynomial package: `ψ_k = k^d · M(x/k) ∈ ℤ[X]`, its factorization over ℂ, and the Hermite polynomial `g` with its node divisibility.
- `LindemannInteger.lean` (2C-3) — the divisibility package, the arithmetic heart of the build.
- `LindemannBoundC.lean` (2C-4) — the analytic core over ℂ: the Hermite identity, the remainder bound, and the limit `C^p / (p−1)! → 0`.
- `LindemannSymData.lean` (S-1), `LindemannSymPsi.lean` (S-2), `LindemannSymInteger.lean` (S-3) — the symmetrized route over the support `S`: the data, the auxiliary polynomial, and the integer package.
- `Lindemann.lean` (S-4) — the closing assembly: `lindemann_exp` (a nonzero algebraic exponent with algebraic exponential value is impossible) and **`transcendental_pi_v4120 : Transcendental ℚ Real.pi`**.

The original 2C-5 assembly route died at a blocker found 2026-12-09 — the failure was in the plan's bound step, not in any landed file (`../records/STAGE2C-BLOCKER-2026-12-09.md`) — and the symmetrized route (S-1 to S-4) replaced it the same day. Full Lindemann–Weierstrass was never needed: single-exponent Lindemann only.

## Gate state

Pin Lean / Mathlib v4.12.0 throughout. Per the stage records: all fourteen files landed build-green at the pin, census 0, every declaration trio-only. Sorry, `native_decide`, and axiom-declaration counts on this tree are each zero.

## The path

Stage 3 of the lane (GAP) is **held** behind David's word, per the standing stage gates; the stage records state it and nothing here opens it. The lane is otherwise closed: Stage 1 and Stage 2 are complete, and the lane's theorem output — `transcendental_e_v4120` and `transcendental_pi_v4120` — stands at the names above, distinct from any Mathlib names by design.
