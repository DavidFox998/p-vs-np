# BRIDGE HUNT — structure ⇒ cost, first gates only

Fired 2026-12-04 (FIRE BRIDGE HUNT — live). One round, first gates only, paper only, no Lean.
Bridge definition (locked): a proved or precisely statable implication S ⇒ C, where S states a property without mentioning cost, and C states a cost fact about deciding membership. If S mentions cost, circular. If C is not about cost, decorative.

Standing record: Papers B, A, D, C all miss. Scout C, D, E all miss. Scaling no bullet. Matrix M6×T1 + M3×T3 no bullet. M6×T1's lesson: target gates can all pass and the cell still misses for want of a bridge from "the locus is understood" to "membership is expensive."

## B1 — Secant / border-rank bridge: MISS
- Bridge: S = "tensor T has border rank > r (lies off the r-th secant variety of the Segre)" ⇒ C = "deciding rank(T) ≤ r requires superpolynomial Boolean cost."
- Exists: **ruled out.** No theorem links secant geometry to Boolean decision cost. What geometry-adjacent hardness exists is (a) lower bounds on the rank of *explicit* tensors — a famous open problem, stuck at small cases, and a statement about arithmetic circuits even if solved; and (b) the NP-completeness of TENSORRANK itself, proved by combinatorial reduction. Between (a) and C there is no transfer theorem: arithmetic-circuit lower bounds do not imply Boolean time lower bounds (the VP/VNP world and the P/NP world are analogues, and the programme has banked that distinction three times — Papers 2 and 4, Matrix M6×T1).
- Circular: no — S is cost-free. The bridge fails on existence, not circularity.
- Lands on P vs NP: no — lands on arithmetic complexity, where it lands anywhere.
- Crypto price: none.
- Bullet: NO BULLET.
- Reason: B1 is M6×T1's missing bridge, hunted directly and not found. The secant stratification is fully cost-free as a premise and fully silent as a conclusion: every theorem in the area either describes the locus (no cost content) or prices arithmetic circuits (wrong cost). The transfer theorem the bridge needs — geometry ⇒ Boolean decision cost — does not exist in the literature and cannot be stated more precisely than the wish itself.

## B2 — Topological bridge: MISS
- Bridge: S = "the solution space (or knot) has topology Z" ⇒ C = "deciding membership requires superpolynomial cost."
- Exists: **ruled out.** No worst-case theorem of this form exists. The positive results in the area are (a) ensemble statements — Betti numbers of *random* CSP solution spaces undergo phase transitions — which the gate explicitly excludes, and (b) complexity results about computing the invariants themselves (exact Jones #P-hard, approximate Jones BQP-complete), which price the invariant, not the decision problem. A theorem pricing the *invariant* cannot be run backwards into a theorem pricing *membership*: P is free to decide membership without ever computing the invariant (and for UNKNOT it does — the NP ∩ coNP certificates are combinatorial).
- Circular: no. Fails on existence for worst-case instances.
- Lands on P vs NP: no — lands on #P / BQP (invariant computation), or on average-case ensembles.
- Crypto price: none.
- Bullet: NO BULLET.
- Reason: B2 is M3×T3's missing bridge, hunted directly and not found. Topology prices its own invariants and describes random ensembles; neither is a worst-case cost statement about deciding membership, and no theorem converts one into the other.

## B3 — Interpolation bridge: MISS (exists — priced, load-bearing crypto)
- Bridge: S = "the tautology family T_f (encoding correct computation of a cryptographic function f) has no feasible interpolation" ⇒ C = "Extended Frege proofs of T_f require superpolynomial length."
- Exists: **proved** — this is the Krajíček–Pudlák bridge, the one genuine structure⇒cost bridge among B1–B6. Feasible interpolation for EF would yield attacks on DH/RSA-type primitives; contrapositively, if those primitives are secure, EF lacks feasible interpolation for the associated families, and lower bounds follow.
- Circular: no — S is cost-free as stated (it is a property of the proof system's interpolation behaviour on a family).
- Lands on P vs NP: no — lands on proof length in EF, and only *conditionally*: the conclusion is "EF lower bounds **or** the cryptography is broken." The bridge is usable exactly by paying its price.
- Crypto price: **named — security of Diffie–Hellman / factoring-type assumptions.** Load-bearing: remove the assumption and the bridge carries no traffic; this is Paper 3's wall, re-hunted and re-confirmed, not a new find.
- Bullet: NO BULLET.
- Reason: The hunt asked whether the one real bridge can be crossed without paying. It cannot: the crypto assumption is not a toll on the bridge, it is the bridge's far pier — the lower bound and the crypto security are the same statement read from two ends (a phase reversal, in this programme's own vocabulary: measure from the cheap end and the lower bound *is* the assumption). Banked already as Paper 3's D.3 Step 2 wall; the hunt adds the scope note that no r-grading or target change cheapens it (Scaling, 2b).

## B4 — Natural-proofs barrier: MISS as a bullet (scope named)
- Bridge: this is a barrier, not a bridge: S = "property Φ of Boolean functions is large (holds for ≥ 2^{-O(n)} fraction) + constructive (decidable in 2^{O(n)} time) + useful against P/poly" ⇒ C = "Φ cannot separate, if one-way functions exist."
- Exists: proved (Razborov–Rudich), conditional on OWF existence.
- Scope named: it rules out exactly the bridges whose S is a *natural property* — large, constructive, and useful. It leaves open, by its own statement: (i) non-large S (a property holding of one function or a thin family — e.g. a property of a single explicit language); (ii) non-constructive S (a property not decidable at the stated bound); (iii) bridges whose cost conclusion is about time rather than circuits, where usefulness is measured differently. Every bridge the programme has actually wanted (B1, B2) would, if it existed in usable form, need to be checked against all three escape hatches — the barrier does not close them.
- Lands on P vs NP: it is a barrier *about* P vs NP methodology; as a bullet it produces no separation.
- Crypto price: the barrier itself is conditional on OWFs — the same wall, seen from the other side.
- Bullet: NO BULLET (it is a scope result, banked).
- Reason: B4's value to the map is precision: the natural-proofs barrier is often quoted as "bridges are impossible under crypto," and that is an overclaim. It rules out one *shape* of bridge (large + constructive + useful) and names its own three exits. A future bridge that is thin, or non-constructive, or time-shaped is not refuted by Razborov–Rudich — it is merely not yet found. The hunt records the barrier at its true scope, neither wider nor narrower.

## B5 — Karchmer–Wigderson bridge: MISS
- Bridge: S = "the communication game for f (players holding x ∈ f⁻¹(0), y ∈ f⁻¹(1), seeking a coordinate where they differ) requires communication ≥ d" ⇒ C = "every formula for f has depth ≥ d."
- Exists: **proved** — KW is an exact theorem, an equality up to constants: formula depth = KW communication complexity. The cleanest bridge on the hunt.
- Circular: no.
- Lands on P vs NP: **no — lands on formula depth.** Formula depth lower bounds do not imply circuit-size or time lower bounds: formulas are a restricted model (no reuse of subcomputations), and superpolynomial formula lower bounds for explicit functions are known (e.g. Andreev / Håstad-style results for specific functions) without touching P vs NP. Extensions of KW-type games to general circuits price circuit *depth* in restricted settings, still not time. This is the mirror landing miss in miniature, exactly as the hunt brief suspected: a perfect bridge to the wrong shore.
- Crypto price: none.
- Bullet: NO BULLET.
- Reason: B5 is the hunt's control case — proof that bridges *can* exist, be exact, be cost-free in S, and still miss, because C must be the right cost. KW's C is formula depth; the programme needs time (or general circuit size). A bridge is only as good as its far shore.

## B6 — PCP / arithmetization bridge: MISS
- Bridge: S = "the NP verifier arithmetizes to a low-degree polynomial / admits a probabilistically checkable proof with O(log n) randomness and O(1) queries" ⇒ C = "P ≠ NP (or superpolynomial cost for NP languages)."
- Exists: the PCP theorem is proved — NP = PCP[O(log n), O(1)] — but **the direction is wrong for the hunt.** PCP is a *characterization* of NP, not a separation from P: it re-expresses membership, it does not price it. Its famous consequences (inapproximability of MAX-3SAT etc.) are conditional hardness results: "if P ≠ NP, then no poly algorithm approximates beyond the threshold." Run toward P vs NP, the bridge is circular: the cost conclusion is available only by assuming the cost conclusion.
- Circular: **yes, in the direction the hunt needs** — S is cost-free, but C does not follow; what follows is hardness *relative to* the unproved separation.
- Lands on P vs NP: no — lands on inapproximability, assuming P ≠ NP.
- Crypto price: none.
- Bullet: NO BULLET.
- Reason: B6 was Scout E1's near-pass, re-hunted under the bridge definition and closed properly: PCP's arithmetization genuinely breaks relativization (oracle proofs have no low-degree representation), which is why it felt like a bullet in the scout. But a characterization of NP is compatible with P = NP — if P = NP, PCP still holds, trivially. A bridge whose premise survives the collapse of its conclusion is not a bridge to that conclusion.

## B7 — Other bridge found: Williams' algorithm⇒lower-bounds bridge: MISS
- Bridge: S = "NEXP has a slightly-nontrivial SAT algorithm (satisfiability for circuits of size n decidable in 2^n / n^ω(1) time)" ⇒ C = "NEXP ⊄ ACC0" (and the method's family: faster SAT algorithms for a circuit class ⇒ lower bounds against that class).
- Exists: **proved** (Williams). This is the strongest real structure⇒cost-style bridge in the field, and the engine Paper 1 tried to run.
- Circular: **yes, under the hunt's locked definition** — S is an *upper-bound cost fact* (an algorithm's running time). The definition requires S cost-free; Williams' premise is entirely about cost. It is an algorithm-to-lower-bound bridge, not a structure-to-cost bridge: the "structure" side is empty. Naming this precisely matters: the one working engine in the area works by *assuming a cost fact about a larger class* and deriving a cost fact about a smaller one — cost in, cost out.
- Lands on P vs NP: no — lands on NEXP vs ACC0 (and analogues), the wrong classes and the wrong target, which is Paper 1's landing miss (B.3.4) stated as a bridge.
- Crypto price: none.
- Bullet: NO BULLET.
- Reason: B7 completes the hunt's picture. Every proved bridge in complexity is one of three kinds: cost⇒cost (Williams — premise is an algorithm), priced (Krajíček–Pudlák — pier is a crypto assumption), or exact-but-wrong-shore (Karchmer–Wigderson — C is formula depth; PCP — C is conditional inapproximability). No proved bridge anywhere in the hunt has a cost-free structural premise and an unconditional time-cost conclusion. That is not an accident of this programme's search: a bridge of exactly that shape, for an NP language, *would be* a separation proof — the bridge is the proof, and the hunt has re-derived, from the bridge side, why the programme keeps missing. The doors were never seven different doors. They are one door, described from seven sides.

## Erratum to B3 (2026-12-04, post-hunt, on David's "backwards" question)
My B3 text said: crypto secure ⇒ EF lacks feasible interpolation "and lower bounds follow." The last clause is wrong and is corrected here. Krajíček–Pudlák (1998): Extended Frege has no feasible interpolation **if RSA is secure** — the theorem's content is about interpolation, and it is *not a lower bound at all*, conditional or otherwise. The exact shape is a triad that cannot hold simultaneously: (a) the crypto tautology has a short EF proof (it does), (b) EF has feasible interpolation, (c) the interpolant circuit solves a hard problem. So the interpolation technique is blocked from *both* ends: if FI holds, the crypto premise the method needs is false; if FI fails, the method has no purchase. B3's verdict stands (MISS, no bullet), and its "price" language is sharpened: the crypto is not a toll that buys the lower bound — no payment route through KP reaches an EF lower bound. The stored copy (SHA-256 26749d1a…) predates this erratum; the erratum lives in this working file and in the chat record.

## BRIDGE HUNT — FINAL VERDICT
- B1 Secant: MISS (no transfer theorem; geometry prices arithmetic circuits only)
- B2 Topological: MISS (no worst-case theorem; invariant-pricing and ensemble results only)
- B3 Interpolation: MISS (bridge exists; crypto price named and load-bearing; already Paper 3's wall)
- B4 Natural-proofs barrier: MISS as bullet (scope named: large + constructive + useful ruled out under OWFs; thin / non-constructive / time-shaped bridges left open)
- B5 KW: MISS (bridge exact; lands on formula depth)
- B6 PCP: MISS (characterization, not separation; circular in the needed direction)
- B7 Other: MISS (Williams — cost⇒cost, fails the cost-free premise; lands on NEXP vs ACC0)
- Bullets: **none**
- **Overall: NO BULLET — close and bank.** Programme stays closed under the sharpened reopen condition: a reopen needs a bridge — a theorem-form link from a true structural fact to a cost fact, with a cost-free premise and an unconditional time-cost conclusion. The hunt's closing finding: every proved bridge in the field is cost⇒cost, crypto-priced, or wrong-shore; a bridge of the required shape would itself be the separation. Banked as MISS, stored with Papers 1–4, Scout C+D+E, Scaling, Matrix.
