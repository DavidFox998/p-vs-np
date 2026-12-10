# Lindemann Lane — Stage 1 Progress Log

Fire: David, 2026-12-06 ~19:43 PST. Stage 1 (HERMITE) firing;
Stages 2–3 held behind their gates. Plan: STAGE1-PLAN.md.

## Preconditions (verified 2026-12-06 ~19:44–19:47 PST)

- GapNature-12.4.lean SHA = 431fb2fb87d791e5… = the fire's
  target head. Origin unmoved; no stop triggered.
- Niven lane intact, hashes match the banked verdict on the
  box AND locally (~/workspace/pnp-audit/niven-lane/):
  NivenPoly f3a075ea…, NivenIntegral 80ef18ca…, NivenPi
  b6cf8432…; oleans present in mathlib4/.lake/build/lib.
- Pin audit: Mathlib @ 809c3fb3 has Transcendental only as a
  definition — no e/π transcendence theorem at the pin.
  Rebuild is the only route.

## Banked chunks

### HermitePoly.lean (core) — 2026-12-06 ~19:47 PST
SHA-256 cdd7a2b3172ef541df9418e1b5298454184311ecaccb0c229691bd4ac4c75e54
(build log hermitepoly_build4.log on the box, exit 0; audit
hermitepoly_audit.log, exit 0; sorry census 0).
Declarations, all trio-only [propext, Classical.choice, Quot.sound]:
- hermiteG / hermiteF (definitions: g_p over ℤ; F = sum of
  derivatives truncated at (d+1)p + 1)
- eval_zero_iterate_derivative_int : (derivative^[k] q).eval 0
  = (k ! : ℤ) * q.coeff k
- hermiteG_coeff_eq_zero_of_lt : coeff j = 0 for j < p − 1
- fact_dvd_deriv_eval_zero : (p−1)! ∣ g^{(j)}(0) for all j
- fact_dvd_hermiteF_eval_zero : (p−1)! ∣ F(0)
Pin facts earned: factorial spelled `Nat.factorial` (the `!`
postfix misparses before a cast colon at this pin);
`Function.iterate_succ_apply` (no prime) is the f^[k] (f x)
form; coeff vanishing below an X-power goes through
coeff_mul + coeff_X_pow + simp, not coeff_X_pow_mul.

### HermitePoly.lean (shifted package + S capstone) — 2026-12-07 ~07:40 PST
RESUMED on David's word. File extended by append only; the
banked core is byte-identical at the head (first 2536 bytes
hash to cdd7a2b3…). New SHA-256:
35646e71f186974aee52779760cd29380dd75715db2c4dc6b13509b460040a06
(build green at v4.12.0, exit 0, no warnings; audit
hermitepoly_shift_audit.lean, exit 0; sorry census 0).
New declarations, all trio-only [propext, Classical.choice,
Quot.sound] (17/17 audited including the core four):
- iterate_derivative_comp_X_add_C : the shift x ↦ x + m
  commutes with iterated derivatives (via derivative_comp)
- eval_iterate_derivative_at : g^{(j)}(m) = j! · (shifted coeff j)
- hermiteG_comp_X_add_C_factor : g(x+m) = X^p · r for m ∈ [1,d]
- hermiteG_shift_coeff_eq_zero_of_lt : shifted coeffs vanish < p
- eval_iterate_derivative_at_mem_eq_zero : g^{(j)}(m) = 0 (j < p)
- fact_dvd_eval_iterate_derivative_at_mem : p! ∣ g^{(j)}(m)
- fact_dvd_hermiteF_eval_at_mem : p! ∣ F(m), m ∈ [1,d]
- fact_pred_dvd_hermiteF_eval_at_mem : (p−1)! ∣ F(m)
- prod_Icc_one_eq_factorial : ∏_{k=1}^d k = d! over ℤ
- hermiteG_coeff_pred : coeff (p−1) of g = (−1)^{dp} (d!)^p
- hermiteF_eval_zero_mod : F(0) = (p−1)!·T₀ with
  T₀ ≡ (−1)^{dp} (d!)^p [ZMOD p]
- dvd_T_at_mem : p ∣ T_m at shifted points
- hermiteS_ne_zero : S = Σ a_k T_k ≠ 0 for prime p with
  p ∤ a₀ and p ∤ d!
**HermitePoly.lean is COMPLETE** — the whole integrality and
mod-p package of the plan, file 1 of Stage 1 landed.
Pin facts earned: oleans live in .lake/build/lib — a plain
`lake env lean File.lean` does NOT refresh the importable
olean; rebuild with `lake env lean -o .lake/build/lib/X.olean`;
Finset.prod_Icc_eq_prod_range does not exist at the pin
(induction via prod_Icc_succ_top instead); Nat.card_Icc is
the Icc card lemma (not Finset.card_Icc); Finset.prod_pow
at the pin states ∏ (f i ^ n) = (∏ f i) ^ n (forward use);
Finset.sum_ite_eq' is the variable-first form; by_contra on
a ≠ goal hands over the equation directly.

### HermiteIntegral.lean — 2026-12-07 ~10:35 PST
File 2 landed whole. SHA-256:
c1fc8062a0a70cb960fb70885b58cae4f30c2b95d624509b44f79b9f80c74d84
(build green at v4.12.0, exit 0, no warnings; audit
hermiteintegral_audit.lean, exit 0; sorry census 0; local
copy in the lane folder, hash matches the box).
Generic over q : ℝ[X]; F := hermiteFReal q = sum of all
derivatives (truncated at natDegree + 1). 11 declarations,
all trio-only [propext, Classical.choice, Quot.sound]:
- derivative_hermiteFReal : F' = F − q (polynomial telescope)
- hasDerivAt_antideriv(_shift) : d/dt [−e^{c−t} F(t)] = e^{c−t} q(t)
- telescope_integral : ∫₀^A e^{−t} q = F(0) − e^{−A} F(A), exact
  remainder (FTC-2 on [0, A])
- tendsto_exp_neg_mul_hermiteFReal_eval : remainder → 0
  (via Polynomial.tendsto_div_exp_atTop)
- integrableOn_exp_neg_mul_eval : e^{−t} q integrable on Ioi 0
  (finite monomial sum; each monomial is the Gamma integrand
  at s = j+1, Real.GammaIntegral_convergent)
- integral_Ioi_exp_neg_mul_eval : ∫₀^∞ e^{−t} q = F(0)
  (FTC-2 on Ioi via integral_Ioi_of_hasDerivAt_of_tendsto')
- iterate_derivative_comp_X_add_C_real, hermiteFReal_comp_X_add_C :
  the File-1 shift carried to ℝ; F commutes with x ↦ x + a
- integral_Ioi_exp_neg_mul_eval_add : ∫₀^∞ e^{−t} q(t + a) = F(a)
- exp_mul_hermiteFReal_eval_zero : e^k F(0) = F(k) + ∫₀^k e^{k−t} q
  for k ≥ 0 — the combination identity Hermite's assembly
  consumes (Ioi split at k proved by ext; the (k, ∞) piece is
  the same antiderivative trick, no substitution lemma needed)
Pin facts earned: a plain `lake env lean` does not refresh
.lake/build/lib oleans (use -o); IntegrableOn.congr_fun at
this pin takes a MeasurableSet argument; congr_of_eventuallyEq
takes two arguments; IntegrableOn's function-sum is NOT defeq
to the pointwise sum (state sums pointwise or whnf times out);
the Bochner constant-multiple lemma is integral_smul
(smul_eq_mul bridges); Polynomial.derivative does not take
dot notation (write derivative (p)); Continuous.exp is
deprecated for Continuous.rexp.

### HermiteBound.lean (File 3) — 2026-12-08 ~09:40 PST
Fired by David 2026-12-08 08:44 PST ("Fired. HermiteBound —
BUILD."). LANDED whole.
Path (box): ~/brick1-v412/mathlib4/HermiteBound.lean; local copy
banked in this lane folder, byte-identical.
SHA-256 479b287c3ab6b9c82c3ee7518ef7884bdb4af50705ab87c4f855c8d4b3219f1e
Verdict: build green at v4.12.0, exit 0, no warnings; sorry
census 0; 26/26 theorems trio-only [propext, Classical.choice,
Quot.sound]; no native_decide, no borrowing.
Contents, in the fired order:
- Coefficient machinery: coeffBound (ℓ¹ norm of coefficients
  over range (natDegree + 1)); eval bound
  |q.eval t| ≤ coeffBound q · m^natDegree for |t| ≤ m, 1 ≤ m;
  derivative bound coeffBound (derivative q) ≤ natDegree ·
  coeffBound q, iterated to (natDegree)^j; product bound
  coeffBound (q·r) ≤ (natDegree q + natDegree r + 1) ·
  (coeffBound q · coeffBound r) (lossy explicit factor);
  sharp factor bounds coeffBound ((X − C a)·q) ≤ (1 + |a|) ·
  coeffBound q, coeffBound ((X − C a)^p) ≤ (1 + |a|)^p,
  coeffBound (X^m) = 1.
- hermiteGReal d p = (hermiteG d p).map (Int.castRingHom ℝ),
  with the product formula over ℝ; natDegree g ≤ (d + 1)·p;
  coeffBound of the factor product ≤ ((d:ℝ)·p + 1)^d ·
  (d + 2)^{d·p} (induction on d), hence coeffBound g ≤
  ((d + 1)·p + 1) · (((d:ℝ)·p + 1)^d · (d + 2)^{d·p}).
- Sup bounds on [0, d]: |g(t)| ≤ (d + 1)^{(d+1)p} from the
  factor form (every factor ≤ d + 1 there); derivative bound
  |(g^{(j)})(t)| ≤ ((d+1)p)^j · coeffBound g · (d + 1)^{(d+1)p};
  F bound |F(t)| ≤ ((d + 1)p + 1) · (((d + 1)p + 1)^{(d+1)p} ·
  coeffBound g · (d + 1)^{(d+1)p}), and the at-nat corollary
  for |F(k)|, k ≤ d — the numbers the assembly consumes.
- Remainder: hermiteRemainder d p k = ∫₀^k e^{k−t} g(t) dt
  (File 2's integrand); |R_k| ≤ e^k · k · (d + 1)^{(d+1)p} via
  norm_setIntegral_le_of_norm_le_const_ae''; assembled sum
  |Σ a_k R_k| ≤ (Σ |a_k| e^k) · d · (d + 1)^{(d+1)p}.
- Limit: d · (d + 1)^{(d+1)p} / (p − 1)! → 0 (squeeze against
  (2C)^p / p! → 0, Real.tendsto_pow_div_factorial_atTop);
  through primes: ∀ ε > 0, ∀ M, ∃ prime p ≥ M with the
  normalized bound < ε (Nat.exists_infinite_primes);
  assembly corollary exists_prime_sum_remainder_small:
  arbitrarily large primes with |Σ a_k R_k| / (p − 1)! < 1 —
  against File 1's S, a nonzero integer, |S| ≥ 1. That
  collision is HermiteE's to assemble.
Pin facts earned: card of Icc over ℕ is Nat.card_Icc (no
Finset.card_Icc at the pin); the ENNReal `∞` token does not
parse in this file's scope (write < ⊤); pow_le_pow_right and
abs_eval-style bounds take a 1 ≤ base hypothesis (positivity
does not discharge 1 ≤ goals); Nat.exists_infinite_primes
returns Nat.Prime directly; div_lt_one is the iff form;
calc over Finset.sum_le_sum with a tactic-block hole leaves
the target summand a metavariable — state the intermediate
sum bound as a `have` with its full type first; simp
[natDegree_X_sub_C] normalizes C ↑(d + 1) past the lemma's
pattern (use rw + (mul_one p).le instead).

### HermiteE.lean (File 4, assembly) — 2026-12-08 ~09:35 PST
Fired by David 2026-12-08 09:09 PST ("Fired. HermiteE —
BUILD."). LANDED whole. **Stage 1 HERMITE banks with this
file.**
Path (box): ~/brick1-v412/mathlib4/HermiteE.lean; local copy
banked in this lane folder, byte-identical.
SHA-256 7808a4430c5d0c763d8ab3c0bf4b0425c9715e767b1649da20ee4768bcbd6f14
Verdict: build green at v4.12.0, exit 0, no warnings; sorry
census 0; 7/7 declarations trio-only [propext,
Classical.choice, Quot.sound]; no native_decide; Files 1–3
imported, not re-proved.
Contents:
- Bridges (assembly glue only): derivative commutes with
  the ℤ→ℝ map (induction on the iterate, generalizing the
  polynomial); hermiteFReal (hermiteGReal d p) =
  (hermiteF d p).map (Int.castRingHom ℝ) — the two
  truncations agree since derivatives vanish past
  natDegree ≤ (d + 1) * p; evaluated form at naturals;
  File 3's remainder = File 2's interval integral
  (intervalIntegral.integral_of_le).
- hermite_core: the collision. For an integer relation
  Σ a_k e^k = 0 with a₀ ≠ 0, take the prime from File 3's
  exists_prime_sum_remainder_small at
  M = max (natAbs (a 0)) d + 1 (so p ∤ a₀ and p ∤ d!);
  T k := F(k) / (p−1)! by ediv (File 1's divisibility at 0
  and at [1, d]); S := Σ a_k T k ≠ 0 (hermiteS_ne_zero);
  the combination identity summed against a gives
  (p−1)! · S = −Σ a_k R_k over ℝ; hence
  (p−1)! ≤ (p−1)! · |S| = |Σ a_k R_k| < (p−1)! —
  contradiction.
- hermite_relation_contradiction: reduction to a₀ ≠ 0 —
  the first nonzero coefficient (Nat.find), factor out
  e^m ≠ 0, apply hermite_core at degree d − m.
- transcendental_e_v4120 : Transcendental ℚ (Real.exp 1).
  A nonzero q : ℚ[X] vanishing at e (IsAlgebraic at this
  pin is ∃ p ≠ 0, aeval = 0 — no monicity needed) is
  cleared to an integer relation by
  N = ∏ (coeff k).den, a k := (coeff k).num · (N / den);
  the leading coefficient gives a nonzero a at
  natDegree; the shifted contradiction closes it.
Pin facts earned: a type ascription on a `Polynomial.eval`
application propagates the expected ring into eval's ring
parameter (write `Int.cast (q.eval (k : ℤ))`, never
`((q.eval (k : ℤ) : ℤ) : ℝ)` with the outer cast first);
`(Int.castRingHom ℝ) x = (x : ℝ)` is `rfl` but rw's
auto-rfl does not close it (end the chain with an explicit
`rfl`); `Nat.Prime.dvd_factorial` at the pin takes
`Nat.Prime` itself; `Function.iterate_succ_apply'` is the
`f (f^[n] x)` form here; `Finset.sum_range_add_sum_Ico`
states pieces = whole (use `.symm`); a `← hnd` rewrite of
`Rat.num_div_den` hits `q.coeff k` inside its own
`.num`/`.den` projections — restrict it with `conv_lhs`;
`Int.cast_abs` takes no argument.

## Stage 1 status
COMPLETE — banked 2026-12-08. All four files landed whole
at the bar: HermitePoly (35646e71…), HermiteIntegral
(c1fc8062…), HermiteBound (479b287c…), HermiteE
(7808a443…). `transcendental_e_v4120 : Transcendental ℚ
(Real.exp 1)`, trio-only, zero sorry. Working tree only —
no commit, no push.
- Stage 2 LINDEMANN (π transcendental): OPENED 2026-12-08
  17:44 PST, RE-SCOPED the same evening (Talitha's ruling,
  accepted and banked by David as the Stage 2 scoping
  note; draft stays unbuilt, nothing fired). 2A/2B stand
  as drafted — isAlgebraic_coe_pi keeps its
  `simpa [aeval_def] using hp` build-check line (the
  isAlgebraic_algebraMap route is REJECTED: it algebraizes
  base-ring elements, it does not transport ℝ → ℂ; real
  fallback is map_aeval through Complex.ofRealHom
  restricted to ℚ). 2C is REPLACED: not assembly — Stage
  1's capstone covers exponent 1 only, so 2C is the
  Lindemann build itself (Hermite's machine at a nonzero
  algebraic exponent: g from the conjugates of I·π,
  denominators cleared via the minimal polynomial's
  leading coefficient, S integral by symmetry, bounds
  over ℂ). Single-exponent Lindemann is inside the fire's
  scope ("Lindemann only, not full Lindemann–Weierstrass")
  — the NEEDS-WEIERSTRASS stop does NOT trigger. 2A fires
  on David's word; not fired.
- Stage 3 GAP: HELD behind Stage 2.
