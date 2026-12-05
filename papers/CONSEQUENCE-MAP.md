# CONSEQUENCE MAP — C ⇒ S, assumed cost fact, derived structure

Fired 2026-12-04 (FIRE CONSEQUENCE MAP — live). One round, first gates only, paper only, no Lean.
Honest name, locked: this is a consequence map, not a bullet hunt. Direction C ⇒ S: assume the cost fact, derive structure. No cell earns a separation; a cell that passes its gate earns a banked consequence theorem, with extra assumptions named, not hidden.

## C1 — Hardness ⇒ generators: MISS
- Assumed cost fact: P ≠ NP.
- Derived structural fact: **NONE FOLLOWS from P ≠ NP alone.**
- Extra assumption: **named, two different ones for two different generators.** (i) Cryptographic PRGs are *equivalent* to one-way functions (Håstad–Impagliazzo–Levin–Luby, plus the converse direction): a crypto-strength generator follows from OWFs, not from P ≠ NP. (ii) Derandomization PRGs (Nisan–Wigderson / Impagliazzo–Wigderson) follow from exponential worst-case circuit hardness *inside E* — a language in E requiring 2^{Ω(n)}-size circuits — which is more than P ≠ NP in strength (exponential, not superpolynomial) and in location (E, not NP).
- Follows from assumed fact alone: **no.**
- Consequence: MISS — generator named, assumptions named, gate failed as the cell's own rule prescribes.
- Reason: P ≠ NP is a superpolynomial worst-case statement about NP. Every known route from hardness to pseudorandomness needs strictly more: either average-case/one-way structure (crypto generators) or exponential uniform hardness (derandomization). Impagliazzo's worlds make the gap vivid: Heuristica and Pessiland are both consistent with everything currently known and both contain P ≠ NP — in one, NP is easy on average; in the other, average-case hard with no OWFs and hence no crypto generators. A premise consistent with the conclusion's negation derives nothing.

## C2 — Hardness ⇒ amplification: MISS
- Assumed cost fact: P ≠ NP (some NP language is worst-case hard).
- Derived structural fact: **NONE FOLLOWS in general.** Worst-case hardness does not amplify to average-case hardness for NP languages from P ≠ NP alone.
- Extra assumption / where it does work, named precisely: worst-case-to-average-case reductions exist for *specific algebraically structured* problems — the permanent over finite fields (Lipton's random self-reducibility; a #P object, not an NP consequence), lattice problems (Ajtai: worst-case SIVP ⇒ average-case SIS — the assumption there is worst-case *lattice* hardness, not P ≠ NP). Amplification theorems proper (Yao's XOR lemma, direct-product theorems) amplify *given* average-case hardness to stronger average-case hardness; they do not create average-case hardness out of worst-case hardness.
- Barrier, named: Feigenbaum–Fortnow and Bogdanov–Trevisan — no worst-case-to-average-case reduction for an NP-complete problem (non-adaptive, resp. adaptive under the stated conditions) unless the polynomial hierarchy collapses. And Heuristica is the standing consistency witness: P ≠ NP with every NP problem easy on average over samplable distributions is not ruled out by anything known.
- Follows from assumed fact alone: **no.**
- Consequence: MISS — language and reduction named where they exist (permanent, lattices), barrier named where they don't.
- Reason: Amplification is real mathematics with real gates, and the gate here is the premise: it needs average-case hardness, or algebraic self-reducibility, as *input*. P ≠ NP supplies neither. The consequence fails not for lack of theorems but because the theorems' hypotheses are exactly the extra structure the cell forbids hiding.

## C3 — Hardness ⇒ proof length: BANKED (existence-only)
- Assumed cost fact: P ≠ NP.
- Derived structural fact: **every propositional proof system — Extended Frege included — is not polynomially bounded: for each system there exists a tautology family requiring superpolynomial proofs in that system.** Existence-only. The family depends on the system and is *not named*; in particular it is **not** T_{x,s}, not the DH/RSA families, and not PHP (PHP has polynomial EF proofs — it is easy for EF).
- Extra assumption: none.
- Follows from assumed fact alone: **yes** — this is Cook–Reckhow: a polynomially bounded proof system for TAUT exists iff NP = coNP; P ≠ NP ⇒ NP ≠ coNP ⇒ no proof system is polynomially bounded.
- Consequence: **BANKED — "If P ≠ NP, then Extended Frege (and every other propositional proof system) has superpolynomial lower bounds on some tautology family, the family unnamed and system-dependent."**
- Reason: This is the one cell where the assumed cost fact is *exactly* strong enough, because the conclusion is exactly as weak as the premise permits: an unnamed family, somewhere. The map records the boundary precisely — P ≠ NP prices every proof system in aggregate and no family in particular. Paper 3's T_{x,s} gets nothing from this cell: its lower bound, if it exists, must be earned family-first, and the Krajíček–Pudlák barrier (B3 erratum) blocks the interpolation route to it. Existence is banked; specificity is not, and the difference is the whole content of the cell.

## C4 — Hardness ⇒ cryptography: BANKED (non-implication)
- Assumed cost fact: P ≠ NP.
- Derived structural fact: **NONE — and the non-implication is the banked content: P ≠ NP does not imply one-way functions.**
- Extra assumption needed for OWFs, named: **average-case hardness of NP** — precisely, hardness on average of a distributional NP problem with an efficiently samplable distribution (Impagliazzo–Levin: average-case hardness of DistNP yields one-way functions, via Levin's universal construction). Average-case hardness is strictly stronger than P ≠ NP and is not implied by it (C2 / Heuristica).
- Follows from assumed fact alone: the non-implication is the field's standing position — Pessiland (average-case-hard NP, no OWFs) is consistent with everything currently known; no proof from P ≠ NP to OWFs exists and the implication is believed false.
- Consequence: **BANKED non-implication — "P ≠ NP ⇏ OWFs. OWFs require average-case hardness of DistNP (Impagliazzo–Levin), an assumption strictly stronger than, and not implied by, P ≠ NP."**
- Reason: This is the cell the whole programme kept meeting from the other side. Papers 2 and 3 and bridge B3 all found crypto on the *premise* side — assumed, priced, load-bearing. The consequence map confirms from the C⇒S direction that crypto is not on the *conclusion* side either: the separation, if proved tomorrow, would not by itself mint a single one-way function. Crypto lives on the average-case axis, and P ≠ NP is a worst-case statement. Two axes, and the programme's recurring price tag was the shadow of that orthogonality.

## C5 — Hardness ⇒ structure of the two targets: MISS
- Assumed cost facts: EutheosDesc ∉ P; TENSORRANK ∉ P (the latter is *equivalent* to P ≠ NP, TENSORRANK being NP-complete).
- Derived structural fact: **NONE FOLLOWS, for either target.**
- Extra assumption: none named — the failure is not a missing assumption, it is the shape of hardness itself.
- Follows from assumed fact alone: **no.**
- Consequence: MISS — per target: none follows.
- Reason: Hardness is one bit — "no polynomial algorithm" — and one bit cannot imply a structural theorem. Every structural fact on record for EutheosDesc (the counting bound 2^{m(r−1)+1}, the AC0 slices at fixed s, triviality at r ≈ 1, the symmetry census) was proved *unconditionally*, with no hardness assumption, and would remain true in a world where EutheosDesc ∈ P. Likewise every structural fact for TENSORRANK (secant stratification, border rank, dimension theory) is unconditional algebraic geometry, untouched by its complexity status. Assuming the targets hard adds a cost fact and zero structure — the exact mirror of the bridge hunt, where structure added zero cost. The two directions of the programme close on the same point from opposite sides: **in everything we have examined, structure and cost vary independently; no implication between them, in either direction, is in hand for any target we own.**

## CONSEQUENCE MAP — FINAL VERDICT
- C1 Generators: MISS (crypto PRGs ⇔ OWFs; derandomization needs exponential E-hardness — both more than P ≠ NP)
- C2 Amplification: MISS (amplification needs average-case input or algebraic self-reducibility; FF/BT barrier for NP-complete problems)
- C3 Proof length: **BANKED** — existence-only (Cook–Reckhow): P ≠ NP ⇒ every proof system, EF included, is superpolynomial on some unnamed, system-dependent family; T_{x,s} not named, not implied
- C4 Cryptography: **BANKED non-implication** — P ≠ NP ⇏ OWFs; OWFs need average-case hardness of DistNP (Impagliazzo–Levin)
- C5 Targets: MISS (hardness of EutheosDesc / TENSORRANK implies no structural fact for either; all known structure is unconditional)
- Banked consequences: **two** — the Cook–Reckhow existence statement (C3) and the P ≠ NP ⇏ OWF non-implication with its named strengthening (C4)
- **Overall: MAP COMPLETE — consequences banked, no bullet, no separation.** Programme stays closed on separation. Banked with Papers 1–4, Scout C+D+E, Scaling, Matrix, Bridge Hunt.
