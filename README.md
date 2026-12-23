[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22049027.svg)](https://doi.org/10.5281/zenodo.22049027)

**Version:** tag `p1-exposition-2026-12-01-v2` · DOI [10.5281/zenodo.24734681](https://doi.org/10.5281/zenodo.24734681) · Supersedes DOI 24734350 and DOI 24733913

# P versus NP — a conditional core, a model finding, an open study

> **Opera Numerorum ensemble** — 19 repos · chain `7472f4e5` · [REPOS.md →](https://github.com/DavidFox998/rh-p5-bridge-14/blob/main/REPOS.md)

**N=143=11×13 phi=120 g=13 h=10 p5=3993746143633 S₄={2,3,19,191} — ORCID 0009-0008-1290-6105**

Lean 4.12.0 / Mathlib v4.12.0 · Axiom-Zero record: 0 axiom declarations · 0 real sorrys · every cited theorem at the classical trio or less

## The close — Stage 1 + Stage 2 complete on main (2026-12-09)

On 2026-12-09 the close landed on `main`: merge `9bdfa46` (lane tip `d2f5e0f` as second parent). What landed is a transcendence record and a restricted-model bound, built from scratch at the pin — **not a separation, and not a claim about P versus NP itself**, which remains open exactly as the exposition below states.

**Stage 1 — Hermite (complete).** `transcendental_e_v4120 : Transcendental ℚ (Real.exp 1)` — e is transcendental. Files in `lindemann/`: HermitePoly, HermiteIntegral, HermiteBound, HermiteE.

**Stage 2 — Lindemann (complete).** `lindemann_exp` (a nonzero algebraic α with e^α algebraic is impossible) and the capstone `transcendental_pi_v4120 : Transcendental ℚ Real.pi` — π is transcendental. Single-exponent Lindemann, by symmetrization over the conjugate-closed exponent set; full Lindemann–Weierstrass was not needed. Files in `lindemann/`: LindemannTransport, LindemannExp, LindemannData, LindemannPsi, LindemannInteger, LindemannBoundC, LindemannSymData, LindemannSymPsi, LindemannSymInteger, Lindemann.

**Niven lane (complete).** `irrational_pi_v4120 : Irrational π`, proved from scratch at the pin. Files in `niven/`: NivenPoly, NivenIntegral, NivenPi.

**Disj (complete, label intact).** `D(DISJ_n) = n + 1` for n ≥ 1, in `disj/` (DisjDefs, DisjProof). **This is a restricted-model separation — the deterministic communication complexity of disjointness. It is not P vs NP, and it does not bear on P vs NP.** Separation is out of this pipeline.

**Gate, verified on the merged tree (2026-12-09).** All 24 Lean files of the close rebuilt end to end from main's bytes at Lean / Mathlib v4.12.0: exit 0, sorry 0, no `native_decide`, 730/730 declarations with axiom footprints at the classical trio or less, `sorryAx` nowhere. The 19 lane files build warning-free; the 5 Brick files carry 12 pre-existing linter warnings from their signed landing (2026-12-06), bytes unchanged. The repo's own CI (`lake build`, Towers library) is green on the merge commit. Steward counting mirror verified hash-identical in both repos at the close: Pym pin index `f465b38e…`, Quran 002 pair file `9f3463f7…`.

Principal files (SHA-256):

- `lindemann/Lindemann.lean` — `4ef1343be327d346238c35436e3e9f4a8a19b004d1355018045d8dbcf9eb871e`
- `lindemann/LindemannSymInteger.lean` — `ce013244f55e6bea0c940a2cb861e6c9892086c52cabffa548293550509fc4b5`
- `lindemann/HermiteE.lean` — `7808a4430c5d0c763d8ab3c0bf4b0425c9715e767b1649da20ee4768bcbd6f14`
- `niven/NivenPi.lean` — `b6cf84329aada7b556719798960f1b047aec9710955913abd46fb936b1f313fb`
- `disj/DisjProof.lean` — `de2d34a09668004783cf80986666ea699abc88b0ce9860cf66a751e214798ea4`
- `disj/DisjDefs.lean` — `f646cfebb7c5b323cc722720d070a0d053092af02b3a4d26751a80cc646ef5c5`

The full per-file record is in `records/STAGE1-PROGRESS.md` and `records/STAGE2-PROGRESS.md`.

**Stage 3 — GAP: held.** The gap line (γ) is not fired; it waits on its own word, as before.

**Carried items.** γ (the gap, Stage 3 held) · B4 (`Separation_B4` — 0 theorems; the load, carried as the load) · Band 23 locked (banked state: counted as ordinary steward work — N = 876,126, minimum 16 — after the Two-House Test closed without pass or fail).


## About this work

This is an exposition — a clear, honest account of what we have built, what we have proved, and what is still open — on one of the biggest open questions in computer science: P versus NP.

In plain language: P versus NP asks whether every problem whose answer can be checked quickly can also be solved quickly. Nobody knows. This work does not answer that question. It does not claim to.

What this work does have is three parts, and it helps to keep them separate:

1. The machine — p-vs-np. This is the framework. It defines the question precisely, and it defines what a valid certificate — a proof — would have to look like. Think of it as the workbench.

2. The output — eutheos-property. This is what the machine produces when we run a study on it. The study looks at a particular witness, T = 1419, and a family around it. Think of it as one experiment on the workbench.

3. The route — brothers-desert-proof. This is a route we are exploring in the author's design, using a symmetry structure called the 35 brothers. It has not been audited. It is listed here as design only, and it is not cited as verified work.

What is proved in this version

One conditional core, proved in Lean with no axiom beyond the classical trio:

If SAT is NP-complete, and SAT is not in P, then P is not equal to NP.

That "if" matters. The second part — SAT is not in P — is the Clay problem itself, and it remains open. Nothing in this record discharges it.

Alongside that core is a short list of structural theorems — counting, reachability, order theory, and arithmetic — each proved in the same build, each with its Lean axiom footprint printed in the presentation.

What this version also finds

During the audit, we found that the tree's first complexity model was degenerate — in that model, the definitions were loose enough that every language counted as "in P" and "in NP." We proved that by compilation, quarantined the theorems that depended on it, and kept only what survives on a true, trio-only record. That finding is part of this exposition, not hidden from it. The theorems that relied on the loose model are not cited here as the famous results their names suggest.

What is still open

P versus NP itself. A derivation rule for why T = 1419 appears. Whether the witness study points to a real bypass. A repaired model with runtime-tied definitions — that rebuild is scoped separately, and nothing in this record waits for it or is rewritten by it.

What this filing is

This is an Exposition filing for JSP-000002, MathDB pilot #315853. It establishes priority and a public candidate record. It does not claim a Solution. It does not claim payment or proof.

Version

Fixed version: p-vs-np, tag p1-exposition-2026-12-01-v2, DOI 10.5281/zenodo.24734681. Supersedes DOI 24734350 and DOI 24733913.

Presentation: P1 HTML in this repo — [P1.html](P1.html).

Author: Fox, David — ORCID 0009-0008-1290-6105.

If you are a layperson, start with this About and §I of the presentation. If you are an engineer or programmer, check the theorem table and the Lean prints. If you are a doctor or researcher in another field, the structure is the same: what is proved, what is a finding about the model, what is an open study, what is still open. Nothing is asked to be taken on trust — every claim points to its file, theorem, and axiom footprint.

## Path B — the separation programme record

Alongside the exposition above, this repo now holds the complete paper record of the Path B separation programme (2026-12-04): four papers (Williams-style circuit bounds, meta-complexity, proof complexity, geometric complexity), four scouts, and a consequence map — each route tested against a single target, each closing with a named verdict. **No separation was proved.** The programme's standing results are that EutheosLanguage is in AC0 (retired as a separator), that EutheosDesc remains in NP and unproved outside P, and two banked consequences: Extended Frege has superpolynomial lower bounds on some (unnamed) tautology family if P ≠ NP (Cook–Reckhow), and P ≠ NP does not imply one-way functions. The record, including its reopen condition and a note on the BDP Phase Reversal repair now in verification, is in [papers/](papers/README.md). The Path B Lean units (repaired model, SAT in NP, the Eutheos language in NP, the stated separation goal — not proved) are in `Towers/PvsNP/` at `8a3ab68`.

## 0. The three parts — machine → output → route

1. **[p-vs-np](https://github.com/DavidFox998/p-vs-np) — this repo (the machine).** The framework: the complexity-class definitions, the conditional core above, the structural record, and the model finding. The presentation is [P1.html](P1.html).
2. **[eutheos-property](https://github.com/DavidFox998/eutheos-property) — the output, as open study.** The witness study: `1419 = 3×11×43` (`0x058B`, popcount 6, residue 153 mod 211), exact circuit complexity 9 by the exhaustive ladder, and a 35-element family sharing the stated properties. This is a study record. The link between the machine's definitions and this output is not closed — see §IV of the presentation.
3. **[brothers-desert-proof](https://github.com/DavidFox998/brothers-desert-proof) — the route, in the author's design.** The same 35 brothers appear in the author's design as a symmetry structure in a conditional route. That repo has not been audited, and nothing here cites it as verified work.

## 1. Constants — why 143

- `Towers/Common/Conductor.lean` — `S₄={2,3,19,191}` lives here as exceptional primes
- `N=143=11×13` — conductor `phi=120` — 120-cell — `g=13` genus `X₀(143)` — `h=10` `h(-143)=10` — `p5=3993746143633` boundary hash prime — these constants reappear in every voice of the Opera

## 2. The eleven areas + Seal

The Lean library lives under `Towers/`, in eleven areas. Each area has its own README, written in the same plain language as this one, saying what is in it and what state it is in.

| Area | What it holds |
|---|---|
| Common | The conductor constants for N = 143, shared by the other areas |
| PvsNP | The class definitions, the conditional core, the ConductorHash checker |
| Computability | Diagonalization and the arithmetical-hierarchy scaffolding |
| Continuum | Cardinal arithmetic — the tree's strongest structural mathematics |
| Space / Probabilistic / Interactive | Class definitions and scaffolding for space, randomized, and interactive computation |
| Approximation | Approximation-class definitions and gap reductions |
| BSD | A guest module from the BSD programme: the arithmetic of the curve 143a1 |
| ZFC | Independence scaffolding (partly quarantined — see `Quarantine/`) |
| ZProtocol | The honesty vocabulary: OPEN / CERT / CLAIM |
| Seal | Seal files from an earlier version — historical, see `Seal/README.md` |

See `Towers/README.md` for the full map, including what the audit found in each area.

## 3. The conditional core — the actual theorem

From `Towers/PvsNP/ClayStatement.lean`, verbatim:

```lean
def PNP_Gate1_CookLevin : Prop :=
  InNP SATLanguage ∧
  ∀ L : Language, InNP L →
    ∃ (f : BStr → BStr) (T : ℕ → ℕ), IsPolyBound T ∧
    ∀ w : BStr, w ∈ L ↔ f w ∈ SATLanguage

def PNP_Gate2_SATnotInP : Prop := ¬InP SATLanguage

theorem pnp_clay_combinator
    (h1 : PNP_Gate1_CookLevin)
    (h2 : PNP_Gate2_SATnotInP) :
    PNP_ClayStatement

#print axioms pnp_clay_combinator
-- [propext]
```

In words: if SAT is NP-complete (Gate 1) and SAT is not in P (Gate 2), then P ≠ NP. The implication is proved. Gate 2 is the Clay problem itself, and it is not discharged anywhere in this tree.

## 4. ConductorHash — the prefix checker

`Towers/PvsNP/ConductorHash.lean`

`ConductorHash S C` is a Boolean checker: it sorts the blocks of `C` by the seed `S` and asks whether every block's seed value is 0 modulo the prime `p5`. The Axiom-Zero tree proves the checker's characterisation — the check returns true exactly when every seed value in the list is divisible by `p5`. Two prose theorems that once sat in this file are quarantined (see `Quarantine/`); the checker and its characterisation are what remain, and they are proved.

## 5. 1419 — the witness study, stated as a study

`1419 = 3×11×43 = 0x058B` · popcount 6 · `1419 mod 211 = 153`.

The study record: T = 1419 has exact circuit complexity 9 by the exhaustive ladder, and a 35-element family shares its stated properties (residue 153 mod 211, popcount 6, exact CC 9). A pre-declared test — Rock ∧ exact CC 9 ∧ non-large — has exactly one pass in its slice: 1419. That is the study's outcome, recorded in the companion repo **[eutheos-property](https://github.com/DavidFox998/eutheos-property)**.

What is not claimed: the predicate that would certify the witness inside this repo's definitions, `rock_is_ground`, does not elaborate in Lean. No compiling artifact yet connects the study to the machine's definitions. The study stands as an open study — interesting, recorded, and not yet Lean-closed. In the author's design, the same 35 brothers form a symmetry structure in **[brothers-desert-proof](https://github.com/DavidFox998/brothers-desert-proof)**; that route is design only, not audited, not cited as verified.

## Opera Numerorum — ensemble map

**[arakelov-positivity-rh-core](https://github.com/DavidFox998/arakelov-positivity-rh-core)** — Core — RH positivity, `ω² = 48/13 > 0` — the root every repo connects to

*The bridge: RH positivity from the core flows through the keystone, which reduces the infinite exceptional set `S(α₀)` to the finite `S₁₄` and carries the ensemble chain lock. Every repo below works from the bridge.*

**[rh-p5-bridge-14](https://github.com/DavidFox998/rh-p5-bridge-14)** — Keystone bridge — ensemble manifest (`REPOS.md`) and chain lock

**[riemann-hypothesis-four-routes](https://github.com/DavidFox998/riemann-hypothesis-four-routes)** — Four routes — the RH routes working from the bridge (public workspace)

**[birch-swinnerton-dyer-143](https://github.com/DavidFox998/birch-swinnerton-dyer-143)** — BSD — BSD for curve 143a1, off the same bridge — recorded OPEN

**[poincare-spectral](https://github.com/DavidFox998/poincare-spectral)** — Poincaré — spectral gap for the homology sphere `S³/I*`

**[lindelof-hypothesis-143](https://github.com/DavidFox998/lindelof-hypothesis-143)** — Lindelöf — `μ = 0` for X₀(143) via S₄ = {2, 3, 19, 191}

**[navier-stokes](https://github.com/DavidFox998/navier-stokes)** — Navier–Stokes — global regularity formalization

**[yang-mills-gap](https://github.com/DavidFox998/yang-mills-gap)** — Yang–Mills — SU(3) lattice mass gap at `β₀ = ln 8`

**[p-vs-np](https://github.com/DavidFox998/p-vs-np)** — P vs NP — **This Repo** — the machine; conditional core `SAT ∉ P → P ≠ NP` as an implication, model finding, open witness study

**[eutheos-property](https://github.com/DavidFox998/eutheos-property)** — Eutheos — witness study `T = 1419` — open study; the link to the machine is not yet closed

**[bost-connes](https://github.com/DavidFox998/bost-connes)** — Bost–Connes — arithmetic hub; `C(S₄) = 11.422 > 2√13`

**[zerobeacon](https://github.com/DavidFox998/zerobeacon)** — Zerobeacon — 1,003 MCP operations + REST endpoints for agent tooling

**[beal-conjecture](https://github.com/DavidFox998/beal-conjecture)** — Beal — Beal conjecture formalization; MCOM submission track

**[birch-swinnerton-dyer-143a1](https://github.com/DavidFox998/birch-swinnerton-dyer-143a1)** — BSD worked example — Heegner point `(4,6)`, `L(143a1,1) ≠ 0`

**[hodge-abelian-boundaries](https://github.com/DavidFox998/hodge-abelian-boundaries)** — Hodge — measured (2,2)-class obstructions on CM abelian varieties

**[morningstar-project](https://github.com/DavidFox998/morningstar-project)** — Certification — machine certification for GRH(X₀(143)) and BSD(J₀(143))
---

**Ensemble:** `sha256:e1617bc96018da4577f153f2e0cd8cc4eda1183434a9624b6cefaedc655db6c5` · hub [`rh-p5-bridge-14`](https://github.com/DavidFox998/rh-p5-bridge-14) · anchor `d04e4bd1`

## Author

David J. Fox · Independent researcher · Aberdeen, WA
ORCID: [0009-0008-1290-6105](https://orcid.org/0009-0008-1290-6105) · Opera Numerorum — 2026


## Honest P vs NP test set

“This test set measures algorithms. It does not prove P ≠ NP or P = NP. T3 routing via flip-enumeration is O(n²) — T3 does not separate P from NP.”

Files (in `testset/`):

- `honest_p_vs_np_test_set_v1.json` — SHA-256 `a93d36dd39e6c6fbef7215bb013b32472c449de74f74316f375b8bd1661975cf`
- `honest_p_vs_np_test_set_v1.csv` — SHA-256 `a59f8f64e76cd5c5cd31bac6b6e01333c8d5ea96b328fa442c91e49716176e98`
- `honest_p_vs_np_test_set_v2_errata.md` — SHA-256 `207761886148c2547ce3fb46fb97df91c82f69aa7b6ceefe04c29ce87678a880`
- `honest_p_vs_np_test_set_v2_test_report.md` — SHA-256 `d056fba6c7f765dcba10f5f9b3e8325887ad432e7ec7a3062df8c5d10bced00e`

---

## Postscript (2026-12-22) — the machinery, and what a barrier is

A barrier is usually told as a story. Relativization, natural proofs, algebrization — each is a reason, given in prose, why a whole family of proof attempts must fail. The stories are true, but a story cannot be checked; it can only be believed or argued with.

This programme builds the barrier as a machine instead.

At its centre is a single deterministic evaluator: one explicit table machine that runs quantified Boolean formulas and halts with their truth values. Around it, other machines are carried inside it and it inside them, by composition alone — hosts within hosts, each stage's behaviour pinned by a complete run characterization before the next stage is built on it. Because the evaluator's runs can be tabulated in full, the oracle world of the relativization barrier stops being an intuition and becomes a construction: a world, built out of the machine's own tables, in which the collapse of P to NP is not asserted but *computed*. The theorem that no relativizing argument can separate the classes is then a theorem about a concrete object — stated exactly, and checked by the kernel like everything else here.

That is what the barrier machine is: the fence, built as an artefact, so that "you cannot prove it this way" is itself proved.

What is published here is the machine as it stands, gated stage by stage. What remains is a sequence of further stages, each already specified, each of which either banks under the same gate or stops the line in the open — nothing advances on a promise. When the last of them banks, the conditional theorem at the root of this repository loses its hypothesis, and the collapse stands unconditional in the world the machine builds. The stages are named in the record for those who read the record. Their construction is the work, and the work is not given away in advance of its banking.
