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
