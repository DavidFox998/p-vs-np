# Lindemann Stage 2 — File 2C plan (the Lindemann build)

Fired by David 2026-12-09 ("FIRE Lindemann build").
Target theorem (single-exponent Lindemann, Hermite's
method at an algebraic exponent): for `α : ℂ` with
`IsAlgebraic ℚ α` and `α ≠ 0`, `Complex.exp α` is not
algebraic over `ℚ`. Capstone: `Transcendental ℚ Real.pi`
via File 2B's `stage2B`. Pin v4.12.0, box 64190817,
working tree only, no commit / push. Bar per file: build
green, exit 0, no warnings, sorry census 0, trio-only,
no native_decide, path + hash + verdict banked.

## The route (classical, Hermite 1873 generalized by Lindemann 1882)

Assume `α ≠ 0` algebraic over ℚ and `β := exp α`
algebraic over ℚ; contradiction. Data: `m = minpoly ℚ α`,
`d = m.natDegree ≥ 1`, `M ∈ ℤ[X]` the primitive integer
multiple of `m`, `ℓ = M.leadingCoeff`, so `ℓα` is an
algebraic integer. `N_b ∈ ℤ[X]` the primitive integer
multiple of `minpoly ℚ β`, `n = N_b.natDegree`,
`b_k = N_b.coeff k`, `Σ b_k β^k = 0`, `b_0 ≠ 0`.

For a large prime `p`, with `D = (p - 1) + n·d·p`:

- `ψ_k ∈ ℤ[X]`, `ψ_k = k^d · M(x/k) = ℓ · ∏_i (X - k·α_i)`
  over ℂ (the `α_i` are the roots of `M` in ℂ).
- `g = X^{p-1} · ∏_{k=1}^n ψ_k^p ∈ ℤ[X]`, `F = Σ_j g^{(j)}`
  (Stage 1 shape). Over ℂ, `g = ℓ^{np} X^{p-1} ∏_{k,i}
  (X - k α_i)^p`.
- Hermite identity over ℂ (segment integral):
  `exp(z) F(0) = F(z) + R_z`,
  `R_z = ∫₀^z exp(z - t) g(t) dt`.
- ℤ-side at 0 (Stage 1 argument): `(p-1)! ∣ F(0)` in ℤ and
  `T₀ := F(0)/(p-1)! ≡ ((n!)^d · M(0))^p ≢ 0 (mod p)` for
  `p ∤ (n!)^d · M(0)`.
- Algebraic-integer side at the nodes `kα` (`k ≥ 1`):
  `ℓ^D · F(kα)/(p-1)! ∈ p · integralClosure ℤ ℂ`, from:
  `g` has a root of multiplicity `p` at `kα` over ℂ
  (derivatives of order `< p` vanish there), Taylor
  coefficients `t_j = g^{(j)}(kα)/j!` satisfy
  `t_j · ℓ^D ∈ integralClosure ℤ ℂ` (each `t_j ℓ^D` is a
  ℤ-polynomial in `ℓα`), and `(p-1)! ∣ j!` with quotient
  divisible by `p` for `j ≥ p`.
- `S := ℓ^D Σ_k b_k F(kα)/(p-1)! ∈ adjoin ℚ {α}` is an
  algebraic integer; every conjugate `σ(S)` (σ running
  over the embeddings of `adjoin ℚ {α}` into ℂ, i.e. over
  the roots `α_i`) satisfies `σ(S) ≡ ℓ^D b_0 T₀ (mod p)`
  in `integralClosure ℤ ℂ`, by the same node argument at
  `k α_i`.
- Norm: `N(S) = ∏_σ σ(S) ∈ ℤ` and `N(S) ≡ (ℓ^D b_0 T₀)^d
  ≢ 0 (mod p)` for large `p` (also `p ∤ ℓ b_0`), so
  `N(S) ≠ 0`, hence `|N(S)| ≥ 1`.
- Bounds: `|S| = ℓ^D |Σ b_k R_{kα}|/(p-1)! ≤ ℓ^D C^p/(p-1)!`
  and `|σ(S)| ≤ ℓ^D C^p` for a fixed `C` (File 3's
  coeffBound machinery, over ℂ at the finitely many
  nodes), so `|N(S)| ≤ ℓ^{D d} C^{dp} · poly(p)/(p-1)! → 0`
  along primes — contradicting `|N(S)| ≥ 1`. ∎

## File decomposition

- **2C-1 `LindemannData.lean`** — the data package: `M`,
  `ℓ`, `d`; `M ≠ 0`, `M(α) = 0` over ℂ, `ℓ ≠ 0`,
  `natDegree M = d`, roots of `M` in ℂ number `d`,
  `M.coeff 0 ≠ 0`, `IsIntegral ℤ (ℓ • α)`.
- **2C-2 `LindemannPsi.lean`** — `ψ_k` (ℚ-definition,
  ℤ-image by coefficients, ℂ-factorization over the
  roots), `g`, `F`; multiplicity-`p` vanishing of
  derivatives at the nodes `kα_i` over ℂ.
- **2C-3 `LindemannInteger.lean`** — the divisibility
  package: ℤ-side at 0; Taylor-coefficient integrality;
  `ℓ^D F(kα)/(p-1)! ∈ p · integralClosure ℤ ℂ` for
  `k ≥ 1`; `S` integral; the conjugate congruences;
  `N(S) ∈ ℤ`, `N(S) ≢ 0 (mod p)`.
- **2C-4 `LindemannBoundC.lean`** — Hermite identity over
  ℂ (parametrized segment integral), `|R_z|` bound,
  coeffBound over ℂ for integer polynomials, `|F|` bounds
  at the nodes, the limit `C^p·poly(p)/(p-1)! → 0`.
- **2C-5 `Lindemann.lean`** — assembly: norm product over
  embeddings, the contradiction, `lindemann_exp`, and
  `transcendental_pi_v4120` from File 2B. Then
  STAGE2-PROGRESS.md updated (2D record); Stage 2 banks;
  Stage 3 GAP still held for its own word.
