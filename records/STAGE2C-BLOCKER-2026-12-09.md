# Stage 2C — BLOCKER at the 2C-5 assembly step (found 2026-12-09)

Status: 2C-1, 2C-2, 2C-3 LANDED and true. 2C-4 not built.
2C-5 assembly AS PLANNED cannot close. The failure is in
`STAGE2C-PLAN.md`'s bound step, not in any landed file.

## The plan's claim that fails

Plan, "Bounds" bullet: with `S_z = ℓ^D Σ_k b_k F(kz)/(p-1)!`
for `z` ranging over the roots of `M_α` (the conjugates of
`α`), the plan asserts `|σ(S)| ≤ ℓ^D C^p` for a constant `C`
independent of `p`, so that `|N(S)| = ∏_z |S_z| → 0` along
primes, contradicting `N(S) ∈ ℤ`, `N(S) ≢ 0 (mod p)`.

This is false in general. Hermite's identity at the node
`kz` gives

  `Σ_k b_k F(kz) = F(0) · B(e^z) − Σ_k b_k R_{kz}`,

where `B = linM β` is the relation polynomial of `β = e^α`.
`B(e^z) = 0` holds at `z = α` (that is the assumption
`B(β) = 0`) and nowhere else in general: `e^z` for a
conjugate `z ≠ α` of `α` is not a root of `B`. So for
`z ≠ α` the term `F(0) · B(e^z)` survives, and
`F(0)/(p-1)! = T₀` is factorially large: the `j = D` term
of `F(0) = Σ_j g^{(j)}(0)` alone is `D! · ℓ^{np}`
(`g^{(D)}` is the constant `D! · lc(g)`), with
`D = (p-1) + n·d·p`. Hence `|S_z|` grows like
`D!/(p-1)!` in general — no bound of the shape `ℓ^D C^p`
exists. The product `∏_z |S_z|` does not tend to 0; the
contradiction does not follow. 2C-3's `N(S)` is a genuine
nonzero integer for suitable `p` — it is simply too large
to collide with the remainder bound.

## Evidence (exact arithmetic, not float)

Toy case `α = √2`, `M = X² − 2`, `n = 2`, computed in exact
arithmetic over `ℚ(√2)` (integer polynomial coefficients,
exact derivative evaluation):

| p  | D  | log \|F(−√2)\| / p | log (D!) / p |
|----|----|--------------------|--------------|
| 2  | 9  | 5.56               | 6.40         |
| 3  | 14 | 7.87               | 8.40         |
| 5  | 24 | 10.66              | 10.96        |
| 7  | 34 | 12.44              | 12.65        |
| 11 | 54 | 14.81              | 14.94        |
| 13 | 64 | 15.67              | 15.78        |

`log |F(−√2)| / p` is unbounded (tracking `log(D!)/p`), so
`|F(z)| ≤ C^p` fails at a single node already; a fortiori
the plan's `|σ(S)| ≤ ℓ^D C^p` fails. (A float64 first pass
gave the same table; the table above is the exact
recomputation. The largeness is the `e^z F(0)` term, not
roundoff.)

## What still stands

- 2C-1, 2C-2, 2C-3: every theorem true as banked; the
  integrality and congruence package (`S` integral,
  `N(S) ∈ ℤ`, `N(S) ≡ c^d (mod p)`) is correct — it is the
  analytic bound on the conjugates that is missing, and
  no bound of the planned shape can replace it.
- The Hermite identity over ℂ and the remainder bound
  `|R_z| ≤ C^p` on bounded segments are true, and are
  needed by every correct route (they were 2C-4's core).
- Stage 1, 2A, 2B untouched. The target theorem
  (single-exponent Lindemann, hence `Transcendental ℚ π`)
  is true and classical.

## The correct route (Baker / Evertse symmetrization)

The standard proof does not take the norm of the
single-`α` quantity `S`. It first symmetrizes the assumed
relation: from `B(e^α) = 0`, form the product over all
embeddings `σ` of `ℚ(α)` of `Σ_k b_k e^{k·σ(α)}`; one
factor (`σ = id`) is `0`, so the product is `0`. Expanding
gives a Galois-invariant exponential sum
`Σ_{γ ∈ S} δ_γ e^γ = 0` with `S` a finite
conjugate-closed set of exponents (integer combinations
of the conjugates of `α`), `δ_γ ∈ ℤ` constant on
conjugacy classes. The Hermite machine is then run on
`(S, δ)`: the auxiliary value at `γ ∈ S` is
`−Σ_{γ' ∈ S} δ_{γ'} F(γ')` — summed over the WHOLE
support — so the Hermite identity collapses it to a sum
of remainders at every `γ` simultaneously (smallness
`≤ C·c^p/(p-1)!` for every conjugate at once), while
integrality gives `≡ −δ_γ A_γ^p (mod p)`, nonzero for
large `p`. The norm over `S` then collides. References:
Evertse, Diophantine Approximation, ch. 4 §4.2
(Thm 4.11, Lemmas 4.12–4.15); Baker's special form
(Isabelle AFP Hermite_Lindemann, Eberl). This is
Lindemann's single-exponent theorem — NOT full
Lindemann–Weierstrass — but the auxiliary construction
is at the exponent-set level, i.e. new data/psi/integer
files at the scale of 2C-2/2C-3 redone over `S`, reusing
2C-1's root data and the 2C-4 analytic core.

## Decision needed (David's word)

A. RE-SCOPE 2C to the symmetrized route: bank this
   blocker, write a new plan for the exponent-set build,
   2C-4 analytic core (identity over ℂ, `|R_z|` bound,
   limit) built first as it is route-independent.
B. Build 2C-4's analytic core now and hold the re-scope
   decision until it lands.
C. Bank as NEEDS-WEIERSTRASS-style stop and hold Stage 2
   (not recommended: the symmetrized route is strictly
   weaker than full LW and is the standard proof of the
   fired theorem).

No 2C-4/2C-5 work was started after this blocker was
found. Working tree unchanged; nothing committed/pushed.
