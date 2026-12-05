# METHODS × TARGETS SCOUT — Cells M6×T1 and M3×T3

Fired 2026-12-04 (FIRE M6×T1 + M3×T3 — live). One round, first gates only, paper only, no Lean.
Standing record: Papers B, A, D, C all miss. Scout C, D, E all miss. Scaling scout no bullet. Four walls are method-shaped, not instance-shaped.

## CELL M6×T1 — MISS

- Target: **TENSORRANK** = { (T, 1^r) : T is a 3-tensor over a finite field F_q, given by its entries, and rank(T) ≤ r }. In NP: the certificate is a decomposition of T into r rank-1 tensors, checked by addition in poly time. NP-complete over finite fields (Håstad). One concrete language, written out.
- Geometric object: **named.** The rank-≤r locus is governed by the r-th secant variety of the Segre variety Seg(P V₁ × P V₂ × P V₃); deformation theory is native here — border rank is *defined* by degeneration (limits of rank-r tensors along curves), and intersection theory enters through dimension theory of secant varieties (expected dimension vs. defective cases). These are moduli-flavoured / deformation / intersection objects, not GCT orbit-closure obstructions per se.
- Ambient space: **named.** The projective tensor space P(V₁ ⊗ V₂ ⊗ V₃), with GL(V₁) × GL(V₂) × GL(V₃) acting. Recorded plainly: this is the first target in the entire programme that has what EutheosDesc lacked — a non-trivial algebraic group, a fixed ambient space, and genuine orbits. Paper 4's target defect is fixed by T1.
- Tied to hardness: **no.** The secant stratification is a property of *tensors*, not of the *cost of deciding membership*. The geometry names the strata (rank, border rank, their ideals, dimensions, singularities) and is silent on algorithmic decision cost: a rank-1 tensor and a maximum-rank tensor sit in the same stratification, and nothing in the geometry grades how hard it is to tell which stratum a given tensor occupies. Where the geometry does touch hardness, it is the hardness of *explicit tensor rank lower bounds* — a famous open problem of *arithmetic circuit* complexity. And the target's actual NP-completeness (Håstad) was proved by combinatorial reduction from satisfiability-type problems; it owes algebraic geometry nothing.
- Crypto price: **none.**
- Landing: **misses — lands on algebraic complexity (VP-world / arithmetic circuit lower bounds), not NP vs P.** Paper 4's class-landing miss in new clothes: fixing the target's geometry moved the landing from "no space at all" to "the algebraic analogue classes," which the programme's gate names as a miss.
- Bullet: **NO BULLET.**
- Reason: T1 is the right-shaped target and M6's objects genuinely exist for it — this cell gets further than Paper 4 did. It dies at the clause Paper 4 never reached: tied to hardness. Secant varieties, deformations, and intersection numbers describe where tensors sit, not what it costs to decide where a tensor sits; the only hardness the geometry has ever touched is arithmetic-circuit hardness, which lands on VP vs VNP, the wrong classes for this programme. Geometry that is true for easy and hard instances alike is, by the cell's own gate, decorative with respect to separation — beautiful, real, and not a bullet.

## CELL M3×T3 — MISS

- Target: **UNKNOT** = { knot diagrams K : K represents the unknot }. In NP: certificates exist (normal-surface certificates, Hass–Lagarias–Pippenger; polynomial Reidemeister-move bounds, Lackenby). Also in coNP. One concrete language, written out.
- Invariant: **named, two of them, failing in opposite directions.** (i) Betti numbers / homology of an associated complex: computable in polynomial time for *every* instance (boundary matrices + Gaussian elimination / Smith normal form). (ii) Khovanov homology — which does detect the unknot (Kronheimer–Mrowka) — and the Jones polynomial: no polynomial algorithm on easy instances either; exponential in crossing number in general.
- Computable for easy, not hard: **no — the required asymmetry does not exist.** Homology is easy for all; Khovanov/Jones are hard for all. The gate needs an invariant whose cost tracks the instance's hardness; topology offers invariants at the two extremes and none in between. Worse, the detecting invariant (Khovanov) is *harder than the decision problem it would certify*: an invariant more expensive than the problem cannot witness the problem's hardness against P, which is free to decide UNKNOT by any other means (and the known NP ∩ coNP certificates are combinatorial checks, not invariant computations).
- Lands on P vs NP: **no — lands on #P and BQP.** Where topological-invariant hardness is a theorem, it is counting-shaped or quantum-shaped: exact Jones polynomial evaluation is #P-hard (Jaeger–Vertigan–Welsh); approximate Jones evaluation is BQP-complete (Aharonov–Jones–Landau). Those are real hardness results — for the wrong classes, Paper 2's mirror miss again. The remaining M3 hope, topology of *solution spaces* (Betti numbers of random CSP solution spaces and their phase transitions), consists of ensemble statements about random instances; no theorem ties an individual instance's solution-space topology to its worst-case decision cost, and computing that topology presupposes access to the solution space itself.
- Crypto price: **none.**
- Bullet: **NO BULLET.**
- Reason: Method and target match in kind, as advertised — and the match is the problem. Topology's invariants are either polynomial-time for everyone (homology) or exponential for everyone (Khovanov, exact Jones), so the easy/hard asymmetry the gate requires is absent; and the hardness topology genuinely possesses lives in #P and BQP, not in lower bounds against P. A hard topology problem in NP is, per the target gate's own warning, not thereby a P vs NP bullet. Cell closes.

## METHODS×TARGETS — FINAL VERDICT
- M6×T1: **MISS** (object and space named — a programme first — but not tied to decision hardness; lands on algebraic complexity)
- M3×T3: **MISS** (invariants named; asymmetry absent; hardness lands on #P / BQP)
- Bullets: **none**
- **Overall: NO BULLET — close and bank.** Programme stays closed under the policy reopen condition. Banked as MISS, stored with Papers 1–4, Scout C+D+E, and the Scaling scout.
