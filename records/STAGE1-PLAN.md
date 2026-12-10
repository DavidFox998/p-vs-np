# Lindemann Lane — Stage 1 Plan: HERMITE (e transcendental)

Fired by David 2026-12-06 ~19:43 PST (FIRE LINDEMANN).
Pin v4.12.0, box 64190817, workspace ~/brick1-v412/mathlib4
(same env as the Niven lane). Working tree only; no
commit, no push, no mint, no filing, no cut. Stages 2–3
held until Stage 1 banks. B4 / Band 23 / flashlight
untouched by this lane.

## Preconditions verified before the first line of code

- Target head: ~/workspace/eutheos-property/GapNature-12.4.lean
  SHA-256 = 431fb2fb87d791e5… — matches the fire's
  431fb2fb… exactly. Origin has not moved.
- Niven lane intact on the box: NivenPoly f3a075ea…,
  NivenIntegral 80ef18ca…, NivenPi b6cf8432… — all match
  the banked verdict hashes; oleans present.
- Pin audit (Mathlib @ 809c3fb3): Transcendental exists
  only as a definition (RingTheory/Algebraic, Liouville);
  NO transcendence theorem for e (or π) exists at the pin.
  The rebuild is the only route; the fire's "no Mathlib
  transcendence lemma imported" is satisfiable by
  construction.

## Target

`transcendental_e_v4120 : Transcendental ℚ (Real.exp 1)`
(name chosen not to shadow any future Mathlib name),
trio-only, zero sorry. Hermite 1873, rebuilt from
scratch; no newer Mathlib proof text read.

## The classical argument (skeleton)

Suppose Σ_{k=0}^{d} a_k e^k = 0, a_k ∈ ℤ, a₀ ≠ 0, d ≥ 1.
For a prime p (chosen large), Hermite's polynomial
over ℤ:

  g_p(x) = x^{p−1} · ∏_{k=1}^{d} (x − k)^p,   F = Σ_j g_p^{(j)}.

Integrality package (all over ℤ, (p−1)! carried as
divisibility, exactly the NivenPoly shape):
- (p−1)! ∣ F(k) for every integer k ∈ {0,…,d}
  (at 0: g^{(j)}(0) = j!·c_j and c_j = 0 for j < p−1;
   at m ≥ 1: shift — g(x+m) has an X^p factor, so
   g^{(j)}(m) = 0 for j < p and p! ∣ g^{(j)}(m) for j ≥ p).
- F(0)/(p−1)! ≡ (−1)^{dp} (d!)^p (mod p) — nonzero for
  p ∤ d!; and p ∣ F(k)/(p−1)! for k = 1,…,d.
- Hence S := Σ_k a_k · F(k)/(p−1)! ∈ ℤ and
  S ≡ a₀ · (−1)^{dp} (d!)^p ≢ 0 (mod p) for p ∤ a₀·d!;
  so S ≠ 0.

Analytic package:
- Telescope identity (the NivenIntegral machinery with
  weight e^{−t}): ∫₀^A e^{−t} f(t) dt = F_f(0) − e^{−A} F_f(A)
  for f = g_p/(p−1)! over ℝ; tail e^{−A}F_f(A) → 0.
- Shift identity: e^k · ∫₀^∞ e^{−t} f(t) dt combines
  with Σ a_k e^k = 0 to give S = −(remainder), with
  |remainder| ≤ C^p/(p−1)! · (Σ|a_k| e^k) → 0 as
  p → ∞ through primes. So S = 0 for large p —
  contradicting S ≢ 0 (mod p). ∎

## File decomposition (mirrors the Niven lane)

1. HermitePoly.lean — g_p, F, degree bound, integrality
   and mod-p package over ℤ.
2. HermiteIntegral.lean — telescope identity, tail
   limit, shift identity over ℝ.
3. HermiteBound.lean — sup bounds for f and F_f on
   [0, ∞) pieces; remainder → 0 through primes.
4. HermiteE.lean — assembly: IsAlgebraic ℚ (exp 1) →
   relation over ℤ → contradiction;
   transcendental_e_v4120.

Each file: build green → audit (#print axioms on every
declaration) → hash + verdict line banked before the
next file starts. Stage gate per the fire: if any stage
needs an axiom beyond the trio, STOP, bank FAIL, do not
proceed.
