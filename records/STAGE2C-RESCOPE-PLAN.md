# Stage 2C — RE-SCOPE PLAN: the symmetrized (Baker/Evertse) build

Written 2026-12-09, after David's call (09:15 PST):
re-scope 2C to the symmetrized route, 2C-4 analytic core
first. 2C-4 LANDED same morning (SHA `44088794…`).
This plan covers the remaining files. NOTHING here is
built yet; the symmetrized files await their own word.

## Why this shape

The old assembly died on one step (blocker record
`STAGE2C-BLOCKER-2026-12-09.md`): at a conjugate
`z ≠ α`, `Σ_k b_k F(kz)` keeps the term
`F(0)·B(e^z) ≠ 0`, and `F(0)/(p-1)!` is factorially
large. The fix is to never evaluate at a lone conjugate:
symmetrize the assumed relation FIRST, so the vanishing
exponential sum is Galois-invariant, and let the
Hermite machine run on the whole exponent set at once.
Then the `F(0)`-term is killed at every conjugate
simultaneously by the single identity `expEval = 0`.

## Setup (from landed files)

- `α : ℂ`, `IsAlgebraic ℚ α`, `α ≠ 0`; assume
  `β := Complex.exp α` is algebraic (for contradiction).
- From 2C-1: `M := linM α` (primitive integer poly,
  degree `d ≥ 1`), `ℓ := linL α`; roots of `M_ℂ` listed
  as `z_1, …, z_d` (distinct — `M` separable over ℚ).
  One of them is `α` itself.
- From 2C-1 applied to `β`: `B := linM β` (degree `n`),
  `b_k := B.coeff k`, `Σ_k b_k β^k = 0`, `b_0 ≠ 0`.

## The symmetrized data

- Tuple exponents: for `κ : Fin d → Fin (n+1)`,
  `γ(κ) := Σ_i κ_i • z_i`, weight
  `δtuple(κ) := ∏_i b_{κ_i} ∈ ℤ`.
- Product identity (pure expansion, `Fintype.prod_sum`):
  `∏_i B(e^{z_i}) = Σ_κ δtuple(κ) • e^{γ(κ)}`, and the
  left side is `0` because the factor at `z_i = α` is
  `B(e^α) = B(β) = 0`.
- Support: `S : Finset ℂ := {γ(κ) : δ(γ) ≠ 0}` where
  `δ(γ) := Σ_{κ : γ(κ) = γ} δtuple(κ) ∈ ℤ` (preimage
  sum). Every `γ ∈ S` has `δ(γ) ≠ 0` BY CONSTRUCTION —
  this is what the mod-`p` step needs. Collapsed form:
  `expEval : Σ_{γ ∈ S} δ(γ) • e^γ = 0`.
- Field of definition: all `γ ∈ S` lie in the normal
  closure `K` of `ℚ(α)` inside ℂ (splitting field of
  `M`); every `σ : K →ₐ[ℚ] ℂ` permutes the roots of
  `M`, hence permutes `S` and fixes `δ` (integers).

## The Hermite machine over `S` (per prime `p`, large)

- Distinguished-point polynomial, for `γ₀ ∈ S`:
  `f_{γ₀} := ℓ^D • (X - γ₀)^{p-1} • ∏_{γ ∈ S, γ ≠ γ₀}
  (X - γ)^p ∈ K[X]`, `D` chosen so the values below are
  algebraic integers (ℓ-scaling as in 2C-2/2C-3: `ℓγ`
  is an algebraic integer for every `γ ∈ S`, since
  `γ = Σ κ_i z_i` and `ℓ z_i` is integral by 2C-3's
  `linL_mul_isIntegral_of_mem_roots`).
- `F_{γ₀} := linFC f_{γ₀}` (2C-4's derivative sum).
- Auxiliary value:
  `A(γ₀) := -Σ_{γ ∈ S} δ(γ) • F_{γ₀}(γ)`.
- Smallness (2C-4, route-independent): Hermite at each
  `γ` gives `F_{γ₀}(γ) = e^γ F_{γ₀}(0) - R_γ`; summing
  against `δ` kills `F_{γ₀}(0)` via `expEval = 0`, so
  `A(γ₀) = Σ_γ δ(γ) • R_γ`, and `norm_linRem_le` bounds
  every `|R_γ|`. With the `(p-1)!` normalization carried
  by the integrality side (as in 2C-3), the bound has
  the shape `|A(γ₀)| ≤ C • c^p / (p-1)!` — tends to `0`
  along primes by 2C-4's limit theorems. NOTE: this is
  smallness at EVERY `γ₀ ∈ S` at once — the point the
  old plan could not reach.
- Integrality + congruence (2C-3 pattern): with the
  `(p-1)!` normalization, `A(γ₀)` is an algebraic
  integer and
  `A(γ₀) ≡ -δ(γ₀) • A_{γ₀}^p (mod p)`, where
  `A_{γ₀} = ℓ^D • ∏_{γ ≠ γ₀} (γ₀ - γ) ≠ 0` (the
  `j = p-1` derivative at `γ₀`; every other term carries
  a factor `p`: multiplicity `p` at `γ ≠ γ₀`, and
  `j!/(p-1)!` divisible by `p` for `j ≥ p`).
  For `p` larger than `|δ(γ₀)|` and `|N(A_{γ₀})|`,
  `A(γ₀) ≢ 0 (mod p)`.
- Norm: `N := ∏_{γ₀ ∈ S} A(γ₀)`. Embeddings permute
  `S` and send `A(γ₀) ↦ A(σ γ₀)` (since `σ f_{γ₀} =
  f_{σ γ₀}` by the invariance above), so `N` is fixed
  by every embedding of `K`; `N` is an algebraic
  integer, hence `N ∈ ℤ`; `N ≡ ∏ (-δ A^p) ≢ 0 (mod p)`,
  so `|N| ≥ 1`; but `|N| ≤ ∏ |A(γ₀)| → 0`. Contradiction.
  Hence `β` is transcendental: `lindemann_exp`. Then
  `transcendental_pi_v4120` from File 2B's `stage2B`.

## File decomposition

- **S-1 `LindemannSymData.lean`** — roots list of `M`
  with the root at `α` identified; tuple exponents
  `γ(κ)`, weights `δtuple`, the product/expansion
  identity, `expEval = 0` in collapsed support form;
  `δ(γ) ≠ 0` on `S`; `ℓγ` integral for `γ ∈ S`;
  `S ⊆ K`, invariance of `S` under embeddings of `K`.
- **S-2 `LindemannSymPsi.lean`** — `f_{γ₀}` over ℂ from
  `S`; degree bound; multiplicity vanishing at
  `γ ≠ γ₀` (order `p`) and at `γ₀` (order `p-1`);
  `linFC` values; the `(p-1)!`-normalized integrality
  of `F_{γ₀}(γ)` in `integralClosure ℤ ℂ` (2C-3's
  `linNode_integral` pattern, with `ℓ^D` scaling).
- **S-3 `LindemannSymInteger.lean`** — `A(γ₀)` integral;
  the congruence `A(γ₀) ≡ -δ(γ₀) A_{γ₀}^p (mod p)`;
  conjugation `σ(A(γ₀)) = A(σ γ₀)`; the norm product
  `N ∈ ℤ`, `N ≢ 0 (mod p)` for large prime `p`.
- **S-4 `Lindemann.lean`** (rebuilt 2C-5) — assembly:
  `|A(γ₀)|` bound from 2C-4 (`norm_linRem_le` +
  `coeffBoundC` estimates for `f_{γ₀}`), `|N| → 0`
  along primes vs `|N| ≥ 1`; `lindemann_exp`;
  `transcendental_pi_v4120` via 2B. Then
  STAGE2-PROGRESS.md updated (the 2D record); Stage 2
  banks. Stage 3 GAP still held for its own word.

## Flagged design risks (named now, not discovered mid-build)

- **R1 — fixed-by-all-embeddings ⇒ rational.** S-3's
  `N ∈ ℤ` step needs: an element of the normal closure
  `K` fixed by every `σ : K →ₐ[ℚ] ℂ` lies in ℚ.
  Mathlib support at the pin (Galois fixed-field /
  `IsGalois` intermediate-field correspondence) must
  be verified before S-3 is designed in detail;
  fallback route: minimal-polynomial argument (a
  second root of `minpoly ℚ N` in `K` would give an
  embedding moving `N`). If BOTH routes are absent at
  the pin and cannot be built inside the lane, STOP
  and name it — that would be a genuine
  NEEDS-lemma stop, reported before any S-3 code.
- **R2 — `coeffBoundC` of `f_{γ₀}`.** The smallness
  bound needs `coeffBoundC f_{γ₀} ≤ C^p`-shaped control
  in `p` (with `C` independent of `p` and `γ₀`). `f`
  is a product of `~|S|` linear factors to powers
  `p-1`/`p`; the factored-form bound (2C-2's Vieta /
  esymm pattern, as in Stage 1's factor bound) is the
  expected route, but the exponent bookkeeping over
  the support (rather than over `k = 1..n`) is new.
  Verify the shape on paper before S-4.
- **R3 — support size.** `|S| ≤ (n+1)^d` enters the
  constants (`D`, `C`, the norm's factor count) but
  never the `p`-asymptotics; no risk to the argument,
  only to constant bookkeeping.

## What is reused, what is dead

- REUSED: 2C-1 (root data, `linL_mul_isIntegral`),
  2C-3's integrality *patterns* (statements re-proved
  over `S` where needed), 2C-4 wholesale (identity,
  remainder bound, limits, `linFC` bridge).
- STANDS BUT NOT ON THE ROUTE: 2C-2/2C-3's single-`α`
  grouping (`linPsi`, `linG`, `linVal`, `linNorm`) —
  true as banked, not used by the assembly.
- DEAD: the old 2C-5 assembly. Do not build it.
