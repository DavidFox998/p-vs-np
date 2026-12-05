# SCALING SCOUT — the ratio r as the object

Fired 2026-12-04 (FIRE SCALING — live). One round, first gates only, paper only, no Lean.
Definition locked (Option A): **r = s / log₂(x)** — description bits per instance bit. Used everywhere below; not switched.

Type specimen check: 1419 has log₂(1419) ≈ 10.47 and a 6-bit B3 certificate, so r(1419) ≈ 0.57 — mid-band, not tiny. Recorded because it disciplines the intuition: the AC0 result was never about one instance's r. It was about a one-value language. r is a property of instances; regimes are properties of families as x grows.

## TASK 1 — The three regimes

**Small r — where AC0 holds, and where the construction breaks.**
For every *fixed* s, the slice { (x, 1^s) : K_arith(x) ≤ s } is a finite set of values (finitely many descriptions, each accepting essentially one value, up to encoding padding) — a finite union of "value = v" predicates, each in AC0 by Paper 1's construction. The Paper-1-style construction for growing s is an OR over all ≤ 2^{s+1} descriptions, each checked by a constant-depth verifier circuit: total size 2^s · poly(n), where n = |x| + s is the input length. That is polynomial iff s = O(log n). So the construction's boundary is a scaling law, not a constant:
- **r_AC0 (construction): s\* = Θ(log n)**, i.e. with m = log₂(x), r ≈ (log₂ m)/m → 0 as x grows. Below s\*: AC0 by construction. Above s\*: this construction is exponential — and no replacement construction is known.
- Stated with the discipline the bullet check will need: a construction failing is **not** AC0 failing. No lower bound (parity-style or otherwise) for EutheosDesc at any s is in hand. r_AC0 names where our *proof of easiness* dies, not where easiness dies.

**Middle r — no phase-transition candidate.**
Counting gives the middle no structure: descriptions of size ≤ s number ≤ 2^{s+1}; m-bit values number 2^m; even if every description accepted a distinct value, the covered fraction is ≤ 2^{s+1−m} = 2^{m(r−1)+1} — exponentially small for every fixed r < 1, with no internal threshold. Density, symmetry count, and description count all vary smoothly through the middle band. Nothing in the programme's record and nothing in the meta-complexity literature grades hardness by description ratio. **r_middle candidate: none.** The middle is one undifferentiated band between the construction threshold (s = Θ(log n)) and triviality (r → 1).

**Large r — triviality.**
Every x has its own prime factorization as a description, of size ≤ log₂(x) + O(log log x) (sum of factor bit-lengths, plus lower-order bookkeeping). So for s ≥ log₂(x) + O(log log x) — **r_trivial ≈ 1**, approached from above with lower-order slack — every instance is a YES instance and EutheosDesc is trivially everything. Named.

**Task 1 verdict: PASS** — regimes mapped; the small-r boundary is a named scaling law for the construction, the middle honestly has no candidate, triviality is named at r ≈ 1.

## TASK 2 — The three banks vs r

**2a — Symmetry vs r: ruled out.**
Growth first, honestly: an instance with k distinct prime factors carries factor-permutation group S_k, |S_k| = k!. A description of size s can name at most k distinct primes with k log k ≲ s (the i-th prime costs ≈ log i + log log i bits; the first k primes cost ≳ k log k in total), so k = O(s / log s) = O(r·m / log(r·m)) and |S_k| grows superexponentially in r·m / log(r·m). The group really does grow with r. The limit question: does it converge to a continuous group GCT can grip? The candidate limits exist as mathematics — S_k embeds in GL_k as permutation matrices at every k (an embedding, not a limit), and representation stability / Deligne's interpolation categories give a rigorous sense in which Rep(S_k) stabilizes as k grows. Neither supplies the grip, for the reason Scout C already banked: GCT's grip is not the instance's own symmetry group, however large — it is an ambient algebraic group action on a fixed space of polynomials that *preserves the hard/easy distinction*, so orbit closures can be compared. Scaling k changes none of that: a general element of GL_k mixes factor variables into linear combinations corresponding to no factorization (the predicate is not preserved — Scout C, Candidate 1), instances of different sizes still live in different spaces with no family-wide orbit problem, and the representation-stability limit is a limit of *categories of representations of the instance groups*, not an action on the problem. **Scaling limit: ruled out — the growth is real, the convergence that matters (to a predicate-preserving ambient action) does not occur at any r.**

**2b — Crypto price vs r: never drops.**
Liu–Pass is an equivalence about a *problem* (average-case Kt), not about an r-band of a language; it has no r-grading, and restricting EutheosDesc to an r-band produces a different problem to which the equivalence simply does not apply — which avoids the price only by also avoiding any hardness the equivalence could certify. Krajíček–Pudlák is a property of the *proof system* (feasible interpolation for Extended Frege), uniform over instances: T_{x,s} at larger s are larger formulas about more descriptions, and the interpolation barrier applies to the system at every size. Nothing in either result cheapens as descriptions grow; if anything the combinatorial content at large r is *less* structured (counting, Task 1: the middle is featureless), not more. **r_crypto: does not exist — the price never drops, because both prices are charged by methods, not by instances, and methods do not scale with r.**

**2c — Landing vs r: all four miss at all r.**
- **B (Williams):** Paper 1's landing failure was local-vs-global assumption structure — the transfer needs a global hypothesis (NEXP ⊆ ACC0 shape). Restricting to an r-band keeps the assumption exactly as local. Misses at all r.
- **A (Meta-complexity):** its target already was EutheosDesc at all r. Circularity is r-independent (assuming an r-band's hardness assumes that band's separation); the Liu–Pass relocation is r-independent (2b); easiness⇒lower-bounds lands on EXP/NEXP vs P/poly at every r. Misses at all r.
- **D (Proof complexity):** D.3 Step 2 is missing uniformly over the family — no Extended Frege lower bound is known for T_{x,s} at any s, nor for any other family at any scale; there is no r-band where the open problem is easier, because the barrier (interpolation ⇒ crypto break) is scale-free. Misses at all r.
- **C (GCT):** the grip failure was predicate-preservation and the missing ambient space — both r-independent (2a). Misses at all r.

**Task 2 verdict: PASS** — all three banks mapped against r; every map is negative, and each negative has its reason named.

## TASK 3 — Bullet check

Candidate bullet conditions, tested in order:
1. *AC0 breaks provably at r\*:* **Not met.** Task 1 named where the AC0 *construction* breaks (s = Θ(log n)). A construction failing is not a lower bound; AC0 is not proved to fail for EutheosDesc at any r. Letting the construction threshold wear the bullet's clothes would be exactly the kind of claim this programme exists to refuse.
2. *Symmetry converges to a continuous group at r\*:* **Not met** — ruled out in 2a; the limits that exist (permutation-matrix embeddings, representation stability) do not preserve the predicate and create no ambient orbit problem.
3. *Crypto price drops to zero at r\*:* **Not met** — 2b: the price is charged by methods, never drops.
4. *A route lands at r\* that missed at fixed r:* **Not met** — 2c: B, A, D, C each miss at all r, each for an r-independent reason.

- r* candidate: **none**
- Proof / argument: the maps in Tasks 1–2 are the argument; every bullet condition fails at a named step.
- Bullet: **NO BULLET**

## SCALING — FINAL VERDICT
- Task 1 Regimes: PASS (construction boundary s = Θ(log n) named as a scaling law; middle candidate: none, by counting; triviality at r ≈ 1)
- Task 2a Symmetry: PASS (mapped — growth real, grip-limit ruled out)
- Task 2b Crypto: PASS (mapped — price never drops; charged by methods, not instances)
- Task 2c Landing: PASS (mapped — B, A, D, C miss at all r, each r-independent)
- Task 3 Bullet: **NO BULLET**
- **Overall: NO BULLET — close and bank.** The scaling re-read was worth doing: it converted four yes/no misses into one map — easiness provable only below s = Θ(log n), triviality at r ≈ 1, and between them a single featureless band in which every wall from Papers 1–4 stands at every r, because every wall is a property of a method, and methods do not scale with the instance ratio. Programme stays closed. Banked as MISS, stored with Papers 1–4 and Scout C+D+E.
