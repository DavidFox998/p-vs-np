# Lindemann Stage 2 — progress record

Stage 2 (π transcendental), RE-SCOPED 2026-12-08 (Talitha's
ruling, accepted and banked by David as the Stage 2 scoping
note): 2A transport, 2B exponential identity, 2C REPLACED —
not assembly but the Lindemann build (Hermite's machine at
a nonzero algebraic exponent), 2D this record. Working
tree only — no commit, no push until all three Lindemann
stages bank.

## File 2A — LindemannTransport.lean — LANDED (2026-12-08 ~21:15 PST)

- Path (box): `~/brick1-v412/mathlib4/LindemannTransport.lean`
  (box 64190817); local copy `LindemannTransport.lean` in
  this folder, byte-identical (cmp-verified).
- SHA-256: `3a5d8cf78ca4846f2100ce8af27a4c186e465f8615faa7ed94fa108d6a26d053`
  (both houses agree).
- Build: green at v4.12.0, exit 0, no warnings.
- Sorry census: 0. No `native_decide`.
- Axiom audit: 5/5 declarations trio-only
  (propext, Classical.choice, Quot.sound).

What it shows:

- `isAlgebraic_I` — I is algebraic over ℚ, via X² + 1
  (nonvanishing by the constant-coefficient argument:
  coeff 0 = 1).
- `isAlgebraic_coe_pi` — THE TRANSPORT LINE: if π is
  algebraic over ℚ as a real, then (π : ℂ) is algebraic
  over ℚ, same polynomial. The build-check line
  `simpa [aeval_def] using hp` was tried first, per the
  scoping note, and MISSED (`eval₂ (algebraMap ℚ ℝ) π p = 0`
  does not simp to the ℂ goal). The fallback that landed
  is the same polynomial-reuse through the hom:
  `Polynomial.map_aeval_eq_aeval_map` with φ = RingHom.id ℚ,
  ψ = algebraMap ℝ ℂ, the tower identity
  `IsScalarTower.algebraMap_eq ℚ ℝ ℂ`, closed by
  `Complex.coe_algebraMap`. (The scoping note's named
  vehicle `Complex.ofRealHom` does not exist at this pin;
  the substance — same polynomial through the AlgHom, the
  `isAlgebraic_algebraMap` route rejected — stands as
  ruled.)
- `isAlgebraic_I_mul_pi` — I * π algebraic, via the `.mp`
  conversions fed to `IsIntegral.mul` as terms (the
  draft's `rw ... at isAlgebraic_I` form replaced, per
  the scoping note).
- `I_mul_pi_ne_zero` — π ≠ 0 implies I * π ≠ 0.
- `stage2A` — the combined payload: IsAlgebraic ℚ (I * π)
  ∧ I * π ≠ 0.

Pin facts earned in File 2A:

- `isAlgebraic_iff_isIntegral` exists at the pin
  (Mathlib/RingTheory/Algebraic.lean:211), as does
  `IsIntegral.mul` — the IsAlgebraic → IsIntegral → mul
  route elaborates cleanly over ℚ → ℂ.
- Mathlib at the pin has NO `isAlgebraic_I` — the X² + 1
  proof is ours, as drafted.
- `simpa [aeval_def]` does not bridge the algebraMap
  tower ℚ → ℝ → ℂ; `map_aeval_eq_aeval_map`
  (Mathlib/Algebra/Polynomial/AlgebraMap.lean:360) is the
  transport lemma at this pin.

## File 2B — LindemannExp.lean — LANDED (2026-12-08 ~23:35 PST)

- Path (box): `~/brick1-v412/mathlib4/LindemannExp.lean`
  (box 64190817); local copy `LindemannExp.lean` in this
  folder, byte-identical (cmp-verified).
- SHA-256: `1e350c604079f2db90d83a99a8e068ba57d5c5d351f034f77f9895878927cb48`
  (both houses agree).
- Build: green at v4.12.0, exit 0, no warnings — first
  build, no fixes needed.
- Sorry census: 0. No `native_decide`.
- Axiom audit: 3/3 declarations trio-only.

What it shows:

- `exp_I_mul_pi` — `exp (I * ↑π) = -1` in ℂ, bridged from
  `Complex.exp_pi_mul_I` (stated for ↑π * I at the pin,
  Trigonometric/Basic.lean:1146) by `mul_comm` — bridged,
  not rewritten, per the scoping note.
- `isAlgebraic_neg_one` — −1 algebraic over ℚ in ℂ, via
  X + 1 (nonvanishing by the same constant-coefficient
  argument as 2A).
- `stage2B` — the combined payload: assuming π algebraic
  over ℚ, the identity holds at an algebraic nonzero
  exponent (transport imported from File 2A's `stage2A`,
  at `Real.pi_ne_zero`) and its value −1 is algebraic —
  the exact input set File 2C consumes.

## Standing after 2B

- 2C: the Lindemann build (Hermite's machine at the
  nonzero algebraic exponent I * π, over ℂ) — NEXT in the
  re-scoped order, fires on David's word. Not fired.
- Stage 3 GAP: held behind Stage 2.

---

# File 2C — the Lindemann build (fired 2026-12-09)

Plan: `STAGE2C-PLAN.md` (this folder) — single-exponent
Lindemann by Hermite's method at an algebraic exponent;
file decomposition 2C-1 … 2C-5.

## File 2C-1 — LindemannData.lean — LANDED (2026-12-09 ~07:50 PST)

- Path (box): `~/brick1-v412/mathlib4/LindemannData.lean`
  (box 64190817); local copy `LindemannData.lean` in this
  folder, byte-identical (cmp-verified).
- SHA-256: `11668293b506166972d2baae8a21eeccef9a32e8ce4521c2d07efe6903fbaed0`
  (both houses agree).
- Build: green at v4.12.0, exit 0, no warnings.
- Sorry census: 0. No `native_decide`.
- Axiom audit: 9/9 theorems trio-only.

What it shows (namespace `Lindemann`, `α : ℂ` algebraic
over ℚ): `linM α` = the primitive integer multiple of
`minpoly ℚ α` (via `IsLocalization.integerNormalization`),
`linD α` its degree, `linL α` its leading coefficient ℓ.
Facts: the spec `(M.coeff i : ℚ) = b * (minpoly.coeff i)`
for a nonzero integer `b`; `aeval α M = 0`; `M ≠ 0`;
`natDegree M = d`; `ℓ ≠ 0` (indeed `(ℓ : ℚ) = b`);
`d ≥ 1`; `M.coeff 0 ≠ 0` when `α ≠ 0` (no conjugate of α
is 0, via `minpoly.dvd`); the roots of `M` in ℂ number
exactly `d` (`natDegree_eq_card_roots` +
`IsAlgClosed.splits_codomain`); and `linL_mul_isIntegral`:
`ℓ • α` is an algebraic integer, via the explicit monic
`linP α = X^d + Σ_{j<d} (M.coeff j · ℓ^{d-1-j}) X^j`,
whose value at `ℓα` is `ℓ^{d-1} · M(α) = 0`.

Pin facts earned in File 2C-1: `integerNormalization`
lives in the `IsLocalization` namespace, with `M` an
explicit first argument; a `variable` hypothesis used
only in a term-mode proof is NOT in scope at this pin
(the `include`/explicit-argument discipline applies);
`minpoly.dvd` (field version) takes the field and the
element as explicit arguments before the vanishing
hypothesis; `roots_C_mul` takes the polynomial first,
then the scalar-nonzero hypothesis, with no
polynomial-nonzero hypothesis; `coeff_X_pow`'s if is
`coeff_index = power`; `aeval` goals from an `IsIntegral`
refine display as `eval₂` — a defeq `show` restores the
`aeval` form for `aeval_eq_sum_range`.

## Standing after 2C-1

- 2C-2 (`LindemannPsi.lean`: ψ_k, g, F, multiplicity
  vanishing at the nodes): NEXT in the build.
- 2C-3 (divisibility package), 2C-4 (bounds over ℂ),
  2C-5 (assembly + capstones): queued in order.
- Stage 3 GAP: held behind Stage 2.

## File 2C-2 — LindemannPsi.lean — LANDED (2026-12-09 ~08:35 PST)

- Path (box): `~/brick1-v412/mathlib4/LindemannPsi.lean`
  (box 64190817); local copy `LindemannPsi.lean` in this
  folder, byte-identical (cmp-verified).
- SHA-256: `bf616d250781d494154f25d8a1e9e247de1efeb26a8b6cfc7b604137f4e3a749`
  (both houses agree).
- Build: green at v4.12.0, exit 0, no warnings.
- Sorry census: 0. No `native_decide`.
- Axiom audit: 12/12 theorems trio-only.

What it shows (namespace `Lindemann`): `linPsi α k ∈ ℤ[X]`
defined coefficient-wise (`coeff j = M.coeff j · k^{d-j}`
for `j ≤ d`, else 0); `natDegree ψ_k ≤ d`; `ψ_k ≠ 0`;
the factorization over ℂ,
`ψ_k = C ℓ * ∏_{z ∈ roots of M} (X - C (k·z))`
(Vieta + a proved esymm scaling lemma,
`esymm_map_mul_left`); `linG α n p = X^{p-1} ∏_{k=1}^n ψ_k^p`,
`linF` its derivative sum up to `linDeg α n p = (p-1) + n·d·p`;
`g ≠ 0`; `natDegree g ≤ D`; the ℂ-images of `g` and `F`;
node divisibility `(X - C (k·β))^p ∣ g_ℂ` for every root
`β` of `M` and `k ∈ Icc 1 n`; and the vanishing
`(derivative^[j] g_ℂ).eval (k·β) = 0` for `j < p`
(via `le_rootMultiplicity_iff` +
`isRoot_iterate_derivative_of_lt_rootMultiplicity`).

Pin facts earned in File 2C-2: at v4.12.0
`natDegree_map` is the field version (source a
division ring) — for ℤ → ℂ use
`natDegree_map_of_leadingCoeff_ne_zero` or
`natDegree_map_eq_of_injective`; `natDegree_X_pow`,
`natDegree_prod_le`, `coeff_map` take their
polynomial/finset arguments explicitly;
`eq_intCast` (root namespace) rewrites ring-hom
applications of ℤ-cast homs; `Int.coe_castRingHom` is a
simp `rfl` lemma; `Multiset.card` does not support dot
notation (write `Multiset.card s`); a rewrite of a
`set`-defined polynomial inside its own roots must be
scoped (`conv_lhs`), since `rw [← h]` rewrites every
occurrence including inside `Mc.roots`.

## Standing after 2C-2

- 2C-3 (`LindemannInteger.lean`: the divisibility
  package — ℤ-side at 0, Taylor-coefficient integrality
  at the nodes, `ℓ^D F(kα)/(p-1)! ∈ p · integralClosure`,
  `S` integral, conjugate congruences, `N(S) ∈ ℤ`,
  `N(S) ≢ 0 (mod p)`): NEXT in the build.
- 2C-4 (bounds over ℂ), 2C-5 (assembly + capstones):
  queued in order.
- Stage 3 GAP: held behind Stage 2.

## File 2C-3 — LindemannInteger.lean — LANDED (2026-12-09)

Path: box `~/brick1-v412/mathlib4/LindemannInteger.lean`,
local copy `~/workspace/pnp-audit/lindemann-lane/LindemannInteger.lean`,
byte-identical (cmp-verified).
SHA-256: `5d127ec7de34d3003a568fad3b6175c562794e8b52a099c82139fee6c53073a7`
(47,008 bytes; both houses agree).
Verdict: build green at v4.12.0 (olean refreshed), exit 0,
no warnings; sorry census 0; no native_decide;
**26/26 theorems trio-only** (propext, Classical.choice,
Quot.sound — #print axioms on every theorem).

What it shows (namespace `Lindemann`):
- ℤ-side at 0: `linH = ∏_{k ∈ Icc 1 n} (linPsi α k)^p`;
  the Leibniz split of `g`'s derivatives at 0;
  `(p-1)! ∣ F(0)`; `linT0 = F(0)/(p-1)!` with
  `F(0) = (p-1)! · T₀`; all positive derivatives of
  `linH` at 0 are divisible by `p` (proved in
  `(ZMod p)[X]`: `derivative (q^p) = 0` in
  characteristic `p`); `linH(0) = ((linM α).coeff 0 ^ n
  * (n!) ^ linD α) ^ p`; and the congruence
  `linT0_modEq : T₀ ≡ (linM α).coeff 0 ^ n
  * ((n!) ^ linD α) (mod p)` — stated with `Int.ModEq`
  over `ℤ` (the `Nat.factorial` spelling throughout;
  primality is NOT needed for the congruence and the
  statement carries no `p.Prime` hypothesis).
- Roots: every root `z` of `M` over `ℂ` has
  `minpoly ℚ z = minpoly ℚ α`, and `ℓ·z` is an
  algebraic integer (`linL_mul_isIntegral_of_mem_roots`).
- Taylor integrality at the nodes:
  `linG_derivative_eval_scaling` — for a root `z`,
  every `j`, `ℓ^D · g^{(j)}(k·z) = j! · B` with
  `B ∈ integralClosure ℤ ℂ`, via
  `coeff_iterate_derivative` and
  `descFactorial (m+j) j = j! · choose (m+j) j`;
  assembled into `linNode_integral`: for
  `k ∈ Icc 1 n`, `1 ≤ p`,
  `ℓ^D · F(k·z) = (p · (p-1)!) · w`, `w` an algebraic
  integer (the `j < p` terms vanish by 2C-2, the
  `j ≥ p` terms absorb `p · (p-1)! ∣ j!`).
- The conjugate sums: `linQ α β p ∈ ℚ[X]`,
  `linVal α β p w = aeval w (linQ α β p)`, and the
  evaluation formula `factorial_mul_linVal`:
  `(p-1)! · S_w = ℓ^D · Σ_k b_k · F(k·w)` over `ℂ`.
  `linVal_integral`: `S_α` is an algebraic integer
  (term-wise via `linU_exists`). `linVal_eq_add_mul`:
  at every root `z` of `M`, `S_z = c + p·W` with
  `W ∈ integralClosure ℤ ℂ` and
  `c = ℓ^D · b₀ · T₀ ∈ ℤ`.
- The norm: `prod_map_add_mul` (multiset product of
  `c + p·W` terms is `c^(card) + p·W'`);
  `linNorm_exists` / `linNorm` / `linNorm_spec`:
  `N := Algebra.norm ℚ (aeval (gen) (linQ α β p))`
  lies in `ℤ` (via `Algebra.isIntegral_norm` and
  `IsIntegrallyClosed.isIntegral_iff`), its cast to
  `ℂ` is the product of the `S_z` over the roots of
  `M` (via `Algebra.norm_eq_prod_embeddings` and
  `PowerBasis.liftEquiv'` onto the `aroots`, which
  equal `M`'s roots), and `linNorm_modEq`:
  `N ≡ c^(linD α) [ZMOD p]` in `ℤ` (the error term
  `W` is rational by the norm equation and integral,
  hence in `ℤ`).

Pin facts earned in File 2C-3: the `n !` / `(p - 1)!`
notation does not parse in cast-ascription positions
at the pin (use `Nat.factorial` spellings, as in
Stage 1); `ZMod.intCast_zmod_eq_zero_iff_dvd` is the
`ZMod`-namespaced iff; ℕ-interval card is
`Nat.card_Icc` (no `Finset.card_Icc`);
`Int.castRingHom` applications are defeq to
`Int.cast` but not syntactic (close with
`eq_intCast`/`rfl`-lemmas); a type ascription on a
`Polynomial.eval` application propagates the expected
ring into `eval` (write `(((q).eval 0 : ℤ) : ℂ)`);
`isIntegral_algHom_iff` ties integrality to the
AlgHom's OWN base ring (for a ℤ-reflection, build the
ℤ-AlgHom from the ℚ-AlgHom's ring hom by the
anonymous constructor, the commutes proof by
`eq_intCast` + `map_intCast`); `Algebra.isIntegral_norm`
takes the field `K` explicitly; the product in
`Algebra.norm_eq_prod_embeddings` uses the ambient
Fintype instance for the AlgHom type (available once
`FiniteDimensional` is an instance) — a locally
`haveI`'d `PowerBasis.AlgHom.fintype` instance
mismatches it and blocks `Finset.prod_congr`;
`Polynomial.nodup_roots` is the separable-roots lemma
name (not `Separable.nodup_roots`);
`IntermediateField.minpoly_gen` is the minpoly-of-gen
lemma (not under `AdjoinSimple`);
`IsScalarTower.algebraMap_apply` states
`algebraMap R A x = algebraMap S A (algebraMap R S x)`;
`Finset.prod_multiset_map_count` is the
multiset-to-toFinset product bridge (with
`Multiset.count_eq_one_of_mem (hs : Nodup) (h : mem)`);
in `linT0_modEq` primality is genuinely unused (the
ZMod-derivative argument needs only `ZMod.natCast_self`).

## Standing after 2C-3

- 2C-4 (`LindemannBoundC.lean`: Hermite identity over
  ℂ, `|R_z|` bound, coeffBound over ℂ, `|F|` bounds at
  the nodes, the limit `C^p · poly(p)/(p-1)! → 0`):
  NEXT in the build.
- 2C-5 (assembly + capstones `lindemann_exp`,
  `transcendental_pi_v4120`): queued.
- Stage 3 GAP: held behind Stage 2.

## BLOCKER at the 2C-5 assembly (found 2026-12-09, before 2C-4 was started)

- Record: `STAGE2C-BLOCKER-2026-12-09.md` (this folder),
  SHA-256 `15d4fc894f908e6ae6b69c9902dbc04dab4b5a2444d2fc8957732f2c10ab50a4`.
- The plan's conjugate bound `|σ(S)| ≤ ℓ^D C^p` is
  FALSE in general: for a conjugate `z ≠ α`,
  `Σ_k b_k F(kz) = F(0)·B(e^z) − Σ_k b_k R_{kz}` with
  `B(e^z) ≠ 0`, and `F(0)/(p-1)! = T₀` is factorially
  large (the `j = D` term alone is `D!·ℓ^{np}`). Exact
  arithmetic in the `α = √2` toy: `log|F(−√2)|/p` grows
  5.56 → 15.67 over `p = 2..13`, tracking `log(D!)/p`.
  So `∏_z |S_z|` does not tend to 0 and the planned
  assembly cannot close. 2C-1/2C-2/2C-3 stand as true;
  the Hermite identity over ℂ, the `|R_z|` bound and
  the limit are true and route-independent.
- Correct route: Baker/Evertse symmetrization — expand
  `∏_σ Σ_k b_k e^{k·σ(α)} = 0` to a Galois-invariant
  exponential sum over an exponent set `S`, run the
  Hermite machine on `(S, δ)` with auxiliary values
  summed over the whole support. That is a re-scope of
  2C (new data/psi/integer files over `S`), NOT full
  Lindemann–Weierstrass. Awaiting David's word:
  (A) re-scope, 2C-4 analytic core first; (B) build
  2C-4 core now, decide after; (C) hold Stage 2.
- RESOLVED 2026-12-09 09:15 PST (David's live word):
  option (A) — re-scope 2C to the symmetrized route,
  2C-4 analytic core first, fired in the same order.
  Old 2C-5 assembly DEAD, not to be built.

## File 2C-4 — LindemannBoundC.lean — LANDED (2026-12-09)

- Path: box `~/brick1-v412/mathlib4/LindemannBoundC.lean`,
  local copy `~/workspace/pnp-audit/lindemann-lane/LindemannBoundC.lean`,
  byte-identical (cmp-verified via hash).
- SHA-256:
  `44088794e8595517590f9ee379d59ffdf0cab0d1476c9f90fb5c54b311aeae5a`
  (21,467 bytes).
- Build: green at v4.12.0 (olean refreshed), exit 0,
  NO warnings; sorry census 0 (grep); no native_decide;
  **17/17 theorems trio-only** (`#print axioms` run
  2026-12-09 on every theorem).
- Contents (namespace `Lindemann`, imports Mathlib +
  LindemannPsi) — exactly the analytic core the blocker
  confirmed as true and route-independent. NO conjugate
  bound, NO assembly:
  - Coefficient bounds over ℂ: `coeffBoundC`
    (`ℓ¹` coefficient norm, real-valued), nonneg,
    `sum_norm_coeff_le_coeffBoundC`,
    `sum_norm_coeff_succ_le_coeffBoundC`,
    `norm_eval_le_coeffBoundC`,
    `coeffBoundC_derivative_le`,
    `natDegree_iterate_derivative_le_C`,
    `coeffBoundC_iterate_derivative_le`.
  - Derivative sum: `linFC q = ∑_{j ≤ deg q} q^{(j)}`,
    telescope `derivative_linFC : derivative (linFC q)
    = linFC q - q`; bridge `linFC_map_linG` (the lane's
    `linF` mapped to ℂ IS `linFC` of `linG` mapped to
    ℂ); `norm_eval_linFC_le` (`|F(z)|` bound via
    coeffBoundC).
  - Hermite identity over ℂ: `linRem q z` = segment
    integral `∫₀¹ z·e^{z(1-u)}·q(u·z) du`
    (real-parametrized), `hasDerivAt_antiderivC`,
    `exp_mul_linFC_eval_zero : exp z * (linFC q).eval 0
    = (linFC q).eval z + linRem q z`.
  - Remainder bound: `norm_linRem_le : ‖z‖ ≤ R, 1 ≤ R
    → ‖linRem q z‖ ≤ ‖z‖ * Real.exp R * coeffBoundC q
    * R ^ q.natDegree`.
  - Limits: `tendsto_abs_pow_div_factorial_pred`,
    `tendsto_pow_div_factorial_pred` (`C^p/(p-1)! → 0`),
    `tendsto_poly_pow_div_factorial_pred`
    (`p^m·C^p/(p-1)! → 0`),
    `exists_prime_pow_div_factorial_pred_small`.
- Pin facts earned in 2C-4:
  - `Finset.norm_sum_le` does NOT exist at the pin; the
    lemma is root-namespace `norm_sum_le (s) (f)`.
  - `natDegree_map_le` takes `f` and `p` EXPLICITLY:
    `natDegree_map_le _ _`.
  - `Finset.sum_range_add_sum_Ico (f) {m n} (h : m ≤ n)`
    — `f` explicit, endpoints implicit, hypothesis last.
  - **`Ι a b` at this pin is `Set.uIoc`, NOT
    `Set.uIcc`** (notation in
    Mathlib/Order/Interval/Set/UnorderedInterval.lean);
    `intervalIntegral.norm_integral_le_of_norm_le_const`
    quantifies over `Set.uIoc a b`. For `0..1` membership
    use `Set.uIoc_of_le`, giving `0 < u ∧ u ≤ 1`.
  - `HasDerivAt.congr_of_eventuallyEq` keeps the SAME
    derivative; change the derivative value afterwards
    by `convert h using 1` + the telescope rewrite.
  - `(hE.mul hH).neg`'s function is `fun u => -(e * F)`;
    the target `fun u => -e * F` is reached by the
    eventuallyEq with pointwise `simp only [neg_mul]`
    (plain `rw [neg_mul]` fails under the unreduced
    lambda applications).
  - `Complex.ofRealCLM.hasDerivAt` + `simpa` gives
    `HasDerivAt (fun u : ℝ => (u:ℂ)) 1 s`; the exp
    chain `(Complex.hasDerivAt_exp _).comp s h1` works
    over the real parameter directly.
  - `Complex.norm_eq_abs` + `Complex.abs_exp` give
    `‖exp w‖ = Real.exp w.re`; `Complex.re_le_abs`
    bounds `w.re ≤ ‖w‖` through `(norm_eq_abs _).symm`.
  - `tendsto_zero_iff_abs_tendsto_zero` is
    ∀-quantified in the function: apply as
    `(tendsto_zero_iff_abs_tendsto_zero _).mpr`, and
    the congr step needs `simp only [Function.comp_apply,
    abs_div, abs_pow, Nat.abs_cast]`.
  - `pow_mul` at the pin states `a ^ (m * n) = (a ^ m) ^ n`
    (product in the exponent on the LEFT); the
    `(2^p)^(m+1) = 2^(p*(m+1))` step is
    `(pow_mul _ _ _).symm`.
  - `rw [Nat.abs_cast]` rewrites only the FIRST cast
    instantiation it abstracts (e.g. `|↑p|`, leaving
    `|↑(p-1).factorial|`); rewrite the factorial abs
    via a standalone `have` equation with the concrete
    term, then `rw` that.

## Standing after 2C-4

- Stage 2 RE-SCOPED (second time, 2026-12-09): the
  symmetrized Baker/Evertse route over the exponent
  set `S`. 2C-1 root data REUSED; 2C-2/2C-3 stand as
  true but their single-`α` grouping is not the
  assembly route; 2C-4 analytic core LANDED.
- RE-SCOPE PLAN BANKED (2026-12-09):
  `STAGE2C-RESCOPE-PLAN.md` (this folder). File
  decomposition: S-1 `LindemannSymData.lean`
  (tuple exponents `γ(κ) = Σ κ_i z_i` over the roots
  of `M`, weights `δtuple(κ) = ∏ b_{κ_i}`, expansion
  identity `∏_i B(e^{z_i}) = Σ_κ δtuple(κ) e^{γ(κ)} = 0`,
  support `S = {γ : δ(γ) ≠ 0}` with `δ` the preimage
  sum, `expEval = 0` over `S`, invariance under
  embeddings of the normal closure); S-2
  `LindemannSymPsi.lean` (`f_{γ₀}` over `S`,
  multiplicity vanishing, normalized integrality);
  S-3 `LindemannSymInteger.lean` (`A(γ₀)` integral,
  congruence `≡ -δ(γ₀) A_{γ₀}^p (mod p)`, conjugation,
  norm `N ∈ ℤ`, `N ≢ 0 (mod p)`); S-4 `Lindemann.lean`
  (rebuilt assembly, `lindemann_exp`,
  `transcendental_pi_v4120`). Three design risks
  flagged in the plan: R1 fixed-by-all-embeddings ⇒
  rational (Mathlib Galois support at the pin to be
  verified before S-3; minpoly fallback named; a
  double failure is a STOP, reported before S-3 code);
  R2 `coeffBoundC f_{γ₀} ≤ C^p` shape (factored-form
  bound, verify on paper before S-4); R3 support size
  `(n+1)^d` touches constants only.
- NEXT (awaiting their own word): S-1, per the plan.
- Stage 3 GAP: held behind Stage 2.

## File S-1 — LindemannSymData.lean — LANDED (2026-12-09)

Fired by David's live word 2026-12-09 10:13 PST
("Fire S-1 — LindemannSymData.lean", full spec in the
order). Path: box `~/brick1-v412/mathlib4/
LindemannSymData.lean`, local copy
`~/workspace/pnp-audit/lindemann-lane/
LindemannSymData.lean`, byte-identical.
**SHA-256
`ba1d326315921dff44696030abe41059d1af1b5431ce6ef80f950bfdbe1de6a9`**
(10,860 bytes). Build green v4.12.0 (olean refreshed),
exit 0, no warnings; census 0; no native_decide;
**14/14 theorems trio-only** (#print axioms run
2026-12-09 on every theorem; audit scratch
`auditS1.lean` on the box). Imports Mathlib +
LindemannInteger + LindemannBoundC. Namespace
`Lindemann`. DATA ONLY — no psi, no integer package,
no assembly, as ordered.

Contents:
- Roots reused from 2C-1: `linRoots α` (roots of
  `linM α` over ℂ as a finset), `mem_linRoots`,
  `self_mem_linRoots` (α is a root, via 2C-1's
  `mem_roots_linM`), `linRoots_card` (card = `linD α`;
  nodup via `PerfectField.separable_of_irreducible`
  on the minpoly, transferred through the
  `C b • minpoly` form), `linM_map_natDegree`
  (natDegree of `M` mapped to ℂ is `linD`).
- Tuples: `linTuple α β := linRoots α → Fin (linD β + 1)`;
  `linGamma α β κ = ∑ z, (κ z) • z`;
  `linDeltaTuple α β κ = ∏ z, (linM β).coeff (κ z)`.
- Relation factor: `linRelFactor β z = (linM β)_ℂ.eval
  (exp z)` — NOTE it depends only on `β` (an early draft
  carried a dummy `α` argument; the linter caught it and
  the argument was dropped). `linRelFactor_eq_sum`
  (expansion over `k = 0..n`),
  `linRelFactor_alpha_eq_zero` (the factor at `z = α`
  is `B(e^α) = B(β) = 0`, via 2C-1's
  `linM_aeval_eq_zero`).
- **Expansion identity** `prod_relFactor_eq_sum`:
  `∏ z : linRoots α, linRelFactor β z
  = ∑ κ, (δtuple κ : ℂ) * exp (γ(κ))`, via
  `Fintype.prod_sum`; `prod_relFactor_eq_zero`: the
  product is `0`, the `α`-factor vanishing named.
- Collapsed weight and support: `linDelta α β γ`
  (preimage sum over the fiber `γ(κ) = γ`),
  `linSupport α β` (image of `γ` filtered by
  `δ ≠ 0`), `mem_linSupport`,
  **`linDelta_ne_zero_of_mem_support`** — nonzero
  weight by construction, as ordered.
- **`expEval_eq_zero`** (the symmetrized vanishing):
  `∑ γ ∈ linSupport α β, (δ γ : ℂ) * exp γ = 0`, via
  `sum_support_eq_sum_tuples` (fiber decomposition,
  `Finset.sum_fiberwise_of_maps_to`) and the expansion
  identity.
- Integrality: `linL_mul_gamma_isIntegral`
  (`ℓ • γ(κ)` integral, from 2C-3's
  `linL_mul_isIntegral_of_mem_roots` + `IsIntegral.sum`
  / `.nsmul`); `linL_mul_isIntegral_of_mem_support`.

Deferred by design (noted, not silent): invariance of
`S` under embeddings of the normal closure — in the
plan's S-1 sketch but NOT in David's must-show list for
this fire; it belongs to the R1 gate before S-3 design
and is held there.

Pin facts earned in S-1:
- `linRelFactor`'s dummy-argument lesson: a def
  argument unused in the body triggers the unused
  variable linter in every theorem mentioning it —
  drop dummy arguments at the def.
- `eval_eq_sum_range` at the pin produces `*` terms
  directly (no `•`): after `coeff_map` + `eq_intCast`
  the summand is closed; adding `smul_eq_mul` to the
  rewrite chain FAILS (pattern absent).
- In `hfiber`-style steps, the collapsed weight's cast
  blocks `Finset.sum_mul`: rewrite `Int.cast_sum`
  first, then `Finset.sum_mul`.
- `Finset.prod_eq_zero` over a subtype Fintype: give
  `s` and `i` explicitly and apply — the bare term-mode
  application timed out on defeq (cascade from earlier
  errors in the same build; the apply form is safe).
- `mem_roots`-to-finset transport: `mem_linRoots` is
  `linRoots ↔ roots`; the root side is `.1` applied to
  a subtype's `.2` property (direction matters).
- First-build timeouts at the two declarations after
  a failed rewrite were cascade, not independent
  failures — fix upstream errors first.

## Standing after S-1

- Symmetrized route: S-1 LANDED. NEXT (awaiting their
  own word): S-2 `LindemannSymPsi.lean` per the
  re-scope plan. S-3 gated on R1 verification (before
  S-3 design). S-4 after S-3.
- Stage 3 GAP: held behind Stage 2.

## File S-2 — LindemannSymPsi.lean — LANDED (2026-12-09)

Fired by David's live word 2026-12-09 10:24 PST
("You have the word" — answering the S-1 landing
report's "S-2 psi over S — awaiting word"). Path: box
`~/brick1-v412/mathlib4/LindemannSymPsi.lean`, local
copy `~/workspace/pnp-audit/lindemann-lane/
LindemannSymPsi.lean`, byte-identical.
**SHA-256
`d3f09492a2867cbbaad8d44c8ddc2f9ef8d62bc2f02932ec0797b99f08eeffd7`**
(8,264 bytes). Build green v4.12.0 (olean refreshed),
exit 0, no warnings; census 0; no native_decide;
**10/10 theorems trio-only** (#print axioms run
2026-12-09 on every theorem; audit scratch
`auditS2.lean` on the box). Imports Mathlib +
LindemannSymData. Namespace `Lindemann`. No integer
package, no assembly, as scoped.

Contents:
- `linAux α β p γ₀ : ℂ[X] :=
  (X - C γ₀)^(p-1) * ∏ γ ∈ (linSupport α β).erase γ₀,
  (X - C γ)^p` — multiplicity `p-1` at the distinguished
  exponent, `p` at every other support point.
  `linAuxF := linFC (linAux …)` (2C-4's derivative sum).
- `linAux_ne_zero`; `linAux_natDegree_le`:
  `deg ≤ (p - 1) + |S| * p`.
- Helper `iterate_derivative_X_sub_C_pow`:
  `((X - a)^n)^{(j)} = C (descFactorial n j) * (X - a)^(n-j)`
  for `j ≤ n` (induction; `Nat.descFactorial_succ`).
- Divisibility + multiplicity:
  `X_sub_C_pow_dvd_linAux_self`, `X_sub_C_pow_dvd_linAux_of_ne`,
  `linAux_le_rootMultiplicity_self` (`≥ p - 1`),
  `linAux_le_rootMultiplicity_of_ne` (`≥ p`), via
  `le_rootMultiplicity_iff`.
- Vanishing: `linAux_derivative_eval_eq_zero_self`
  (`j < p - 1` at `γ₀`),
  `linAux_derivative_eval_eq_zero_of_ne` (`j < p` at
  `γ ∈ S`, `γ ≠ γ₀`), via
  `isRoot_iterate_derivative_of_lt_rootMultiplicity`.
- **Residue value** `linAux_iterate_derivative_eval_self`:
  `(f^{(p-1)})(γ₀) = ((p-1)! : ℂ) * ∏ γ ∈ S.erase γ₀,
  (γ₀ - γ)^p` — Leibniz (`Polynomial.iterate_derivative_mul`,
  range form over `range (p-1).succ`); only the `k = 0`
  term survives, the rest killed by the helper's
  `(γ₀ - γ₀)^(positive) = 0`.

Pin facts earned in S-2:
- `natDegree_mul_le` and `natDegree_pow_le` at the pin
  take NO explicit arguments (implicit `{p q}`, `{p n}`);
  `natDegree_prod_le` takes `(s) (f)` explicitly.
  `Finset.card_erase_le` is likewise argument-free.
- `Polynomial.derivative_C_mul` does NOT exist at the
  pin — route through `derivative_mul` + `derivative_C`.
- `Polynomial.eval_finset_sum (s) (g) (x)` is the
  finset-sum eval lemma; plain `eval_sum` is the
  `Polynomial.sum` (support) version and does not match
  a `Finset.sum` goal.
- Eval of an ℕ-smul on a polynomial:
  `(n • q).eval x = (n : ℂ) * q.eval x` by
  `← Nat.cast_smul_eq_nsmul ℂ`, `Polynomial.eval_smul`,
  `smul_eq_mul` (probed clean before use). There is no
  `Polynomial.eval_nsmul` at the pin.
- `iterate_derivative_mul` sums over
  `range (p - 1).succ`; bridge to `range p` with
  `(p - 1).succ = p` (`by omega`) under `1 ≤ p`.
- `Finset.sum_le_sum` in a `.trans` chain cannot infer
  the middle function — state the intermediate sum
  bound as an annotated `have` first.
- The unused-variable linter flags a `∑ γ ∈ s, (const)`
  binder in a *statement* (the constant summand's
  binder) — name it `_γ`.

## Standing after S-2

- Symmetrized route: S-1, S-2 LANDED. NEXT: the R1
  verification (Mathlib Galois fixed-field support at
  the pin, minpoly fallback) — it gates S-3's design;
  a double failure is a STOP reported before any S-3
  code (David's order, 2026-12-09). S-3 itself NOT
  fired. S-4 after S-3.
- Stage 3 GAP: held behind Stage 2.

## R1 VERIFICATION — PASS via Route A (2026-12-09)

Fired by David's live word in main chat 2026-12-09
16:05 PST (the full close-plan §3 sequence fired end
to end; urgency does not waive the gates). Verified
on the box at the pin in scratch `probe38.lean`
(build clean, no errors): every declaration below
depends only on [propext, Classical.choice,
Quot.sound]. The minpoly fallback (Route B) was NOT
needed — no double failure, the STOP does not
trigger, S-3 design is unblocked.

Route A as verified, for `α : ℂ` algebraic over ℚ:
- `linK α : IntermediateField ℚ ℂ :=
  adjoin ℚ ((minpoly ℚ α).rootSet ℂ)` — the splitting
  field of the minimal polynomial, inside ℂ.
- `linK_finiteDimensional`: finite-dimensional over ℚ
  (`IntermediateField.finiteDimensional_adjoin`;
  rootSet elements are integral via `mem_rootSet`).
- `linK_normal`: `Normal ℚ (linK α)` via
  `adjoin_rootSet_isSplittingField` +
  `Normal.of_isSplittingField`.
- `linK_isGalois`: `IsGalois ℚ (linK α)` —
  separability from `Algebra.IsIntegral.of_finite` +
  the char-0 instance `Algebra.IsSeparable.of_integral`.
- `fixingSubgroup_bot`:
  `fixingSubgroup (⊥ : IntermediateField ℚ K) = ⊤` for
  any ℚ-field K (automorphisms fix the base field,
  `AlgEquiv.commutes` + `IntermediateField.mem_bot`).
- **`exists_rat_of_forall_embed_fixed`** (the
  load-bearing lemma): `x ∈ linK α` fixed by every
  `τ : (linK α) →ₐ[ℚ] ℂ` ⇒ `∃ q : ℚ, (q : ℂ) = x`.
  Proof: an automorphism is an embedding (val ∘ σ),
  so x is fixed by all automorphisms, i.e.
  `x ∈ fixedField ⊤`; `fixedField ⊤ =
  fixedField (fixingSubgroup ⊥) = ⊥` by
  `IsGalois.fixedField_fixingSubgroup`; `⊥` membership
  is the ℚ-range (`mem_bot`).
- Bonus, also verified trio-only: `linK_map_le`
  (every embedding maps `linK α` into itself, by
  `adjoin_induction` — S-3's conjugation uses it) and
  `self_mem_linK` (`α ∈ linK α`).

Pin facts earned in R1:
- TC synthesis through the `linK` definition is
  expensive: the file needs
  `set_option synthInstance.maxHeartbeats 400000`.
- Dot notation `(linK α).val` fails to elaborate
  (stuck `Algebra ?m ?m`) — write
  `IntermediateField.val (linK α)` in full.
- `Polynomial.aeval_algHom_apply (f) (x) (p)` —
  argument order is f, x, p; pass the element with an
  explicit type ascription `(⟨z, hz⟩ : linK α)` or the
  elaborator leaves the domain a metavariable.
- `IsGalois.fixedField_fixingSubgroup` takes the
  intermediate field as a named/explicit `K` argument:
  `(K := (⊥ : IntermediateField ℚ (linK α)))`.
- fixedField membership `intro g` gives
  `g : ↥(⊤ : Subgroup _)` and `g • y = g.1 y` by rfl.
- `IntermediateField.coe_algebraMap_apply (S) (x)`:
  the intermediate field is the first explicit
  argument.

## Standing after R1

- R1 PASS (Route A). S-3 design unblocked; S-3 fired
  by the same 16:05 PST word (full §3 sequence).
  Disj proof phase fired in parallel (its own lane).
- Stage 3 GAP: held behind Stage 2.

## S-3 — LindemannSymInteger.lean — LANDED (2026-12-09)

- File: box `~/brick1-v412/mathlib4/LindemannSymInteger.lean`,
  local copy `~/workspace/pnp-audit/lindemann-lane/LindemannSymInteger.lean`,
  byte-identical.
- **SHA-256 `ce013244f55e6bea0c940a2cb861e6c9892086c52cabffa548293550509fc4b5`**
  (77,401 bytes).
- Build: green at v4.12.0, exit 0, no warnings.
- Sorry census: 0 (grep `sorry` and `native_decide` both 0;
  audit output has 0 `sorryAx`).
- Axioms: **96/96 declarations trio-only** — every one
  depends on exactly `[propext, Classical.choice,
  Quot.sound]` (audit scratch `auditS3.lean` on the box,
  96 lines, NONTRIO count 0).
- Contents by section: §K (R1 field `linK α`, normal
  closure of the minpoly root set; `exists_rat_of_forall_embed_fixed`),
  §data (scaled aux polynomial `linAuxL`, degree and
  derivative facts), §integrality (coefficient condition
  E1, derivative-value integrality E2′, `linAuxVal`
  integral and in `K`), §congruence (`linAuxVal_congr`:
  Ã(γ₀) = −δ(γ₀)·B(γ₀) + p·w), §conjugation
  (`linRootsEquiv`, `linDelta_map`, `tau_mem_support`,
  `linAuxValK` with `val_linAuxValK` and
  `tau_linAuxValK`), §norm (`linNormVal` integral, in K,
  fixed by every embedding, hence an integer;
  `linDisc` D₁ integral, in K, fixed, a nonzero integer;
  `prod_congr_prime`; final `linNormVal_congr`:
  N = (−1)^|S| · (∏ δ) · L^{(p−1)|S|} · D₁^p + p·W
  as complex values, with W integral).
- Next in the fired §3 sequence: S-4 rebuilt assembly
  (`Lindemann.lean`) after the R2 paper check, then the
  Stage 2 record (2D). Stage 3 GAP held behind Stage 2.

## Disj lane (parallel, fired by the same 16:05 word) — COMPLETE

- `DisjProof.lean` SHA-256
  `de2d34a09668004783cf80986666ea699abc88b0ce9860cf66a751e214798ea4`;
  `DisjDefs.lean` untouched at `f646cfeb…`.
- Verified independently by this seat (2026-12-09):
  rebuild from clean oleans exit 0; census 0; 22/22
  declarations trio-only or propext-only (audit scratch
  `auditDisj.lean`).
- `Disj.headline` / `Disj.theoremStatement`:
  D(DISJ_n) = n + 1 for n ≥ 1. **A restricted-model
  separation — not P vs NP.**
- Statement-form note stands as recorded in
  `~/workspace/pnp-audit/disj-lane/PROOF-PROGRESS.md`:
  `FoolingLeafBound` / `LowerBound` proved under the
  signed `1 ≤ n` hypothesis (bare forms are false at
  n = 0); signed definitions unaltered.

## S-4 — LANDED (2026-12-09, fired by the 16:05 word)

- File `Lindemann.lean` (rebuilt assembly over S): box
  `~/brick1-v412/mathlib4/Lindemann.lean`, local copy
  `~/workspace/pnp-audit/lindemann-lane/Lindemann.lean`,
  byte-identical. **SHA-256
  `4ef1343be327d346238c35436e3e9f4a8a19b004d1355018045d8dbcf9eb871e`**
  (34,676 bytes).
- Gate: build green v4.12.0, exit 0, no warnings; olean
  built; census 0 (sorry 0, native_decide 0, admit 0);
  axiom audit scratch `auditS4.lean`: **17/17 declarations
  trio-only** (16 on the full trio;
  `prime_not_dvd_of_natAbs_lt` on [propext, Quot.sound]),
  0 sorryAx.
- Imports Mathlib + LindemannSymInteger + LindemannExp.
  Namespace `Lindemann`. Contents: §A coefficient bounds
  (`linRootBound`, `coeffBoundC_linAuxL`: coeffBoundC of
  the scaled aux polynomial ≤ (|L|·(1+M))^{D′}); §B
  support nonempty (`linSupport_nonempty`, extremal
  functional / minimal-index tuple argument); §C
  smallness (`linAuxVal_eq_remainder` from
  expEval = 0, `norm_linAuxVal_le` via 2C-4's remainder
  bound); §D assembly (`lindemann_exp`: at a large prime
  p the norm integer N satisfies ‖N‖ < 1, hence N = 0,
  while the S-3 congruence puts N ≡ (−1)^s·(∏δ)·
  L^{(p−1)s}·d^p ≢ 0 (mod p) in ZMod p — contradiction);
  §E capstone `transcendental_pi_v4120 :
  Transcendental ℚ Real.pi` via 2B's `stage2B`.
- **R2 VERDICT (banked with S-4, verified on paper
  2026-12-09 from 2C-4's exact statements): PASS.**
  Factored-form bound: for q a product of linear factors
  with scalar, ‖coeff k‖ ≤ |c|·2^D·W^D and coeffBoundC
  q ≤ (D+1)·|c|·2^D·W^D; for linAuxL γ₀ this gives
  coeffBoundC ≤ (sp+1)·(|L|·2·M)^{sp}. The plan's literal
  "≤ C^p" shape is really C^{sp}·poly — the normalized
  smallness (poly p)·C^p/(p−1)! → 0 is killed by 2C-4's
  `tendsto_poly_pow_div_factorial_pred`, with the extra
  p-factor folded via p ≤ 2^p into
  `exists_prime_pow_div_factorial_pred_small`. No
  assembly shortcut was needed or taken.

## STAGE 2 — COMPLETE (2D record, 2026-12-09)

- Stage 2 (Lindemann) is **complete**: 2A
  LindemannTransport, 2B LindemannExp, 2C-1
  LindemannData, 2C-2 LindemannPsi, 2C-3
  LindemannInteger, 2C-4 LindemannBoundC, S-1
  LindemannSymData, S-2 LindemannSymPsi, S-3
  LindemannSymInteger, S-4 Lindemann — all landed
  build-green at the v4.12.0 pin, census 0, every
  declaration trio-only, all pushed to branch
  `lane/pnp-close` with fetch-back hash verification.
- Capstone in hand: **`transcendental_pi_v4120 :
  Transcendental ℚ Real.pi`** (S-4, SHA above). The old
  2C-5 assembly stays dead per the 2026-12-09 blocker
  ruling; the symmetrized route replaced it. Full
  Weierstrass was never needed — single-exponent
  Lindemann only, so the NEEDS-WEIERSTRASS stop never
  triggered.
- With Stage 1 (Hermite, `transcendental_e_v4120`) and
  the Disj lane (D(DISJ_n) = n + 1, a restricted-model
  separation — not P vs NP), the close-plan §3 sequence
  fired 2026-12-09 16:05 PST is **complete end to end**.
- Next gate is David's: the merge question for
  `lane/pnp-close` reaches him with this record. Stage 3
  GAP remains held behind his word, per the standing
  stage gates.
