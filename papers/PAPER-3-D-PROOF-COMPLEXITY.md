# Paper 3 — D: Proof complexity

Banked 2026-12-04, verbatim as drafted. Paper only, no Lean.
Starts clean from Paper 1 + Paper 2 verdicts. No Eutheos-as-separator assumption carries over. Target is EutheosDesc.

Gate, written first: Paper 3 must pass a double landing gate. Miss either landing and it closes, no Lean.

Class landing: Must land on NP vs P, not EXP/NEXP vs P/poly. That was Paper 2's mirror miss.
Language landing: Must land on EutheosDesc tautologies, or a family that reduces to EutheosDesc. That was Paper 1's landing miss.

---

## D.1 — The candidate

Idea: Separate via proof length. If EutheosDesc is outside P, then tautologies encoding "`(x, 1^s)` is NOT in EutheosDesc" — i.e. "`x` has no arithmetic description of size ≤ `s`" — should require long proofs in a strong proof system. A superpolynomial lower bound on proof length for those tautologies, in a proof system that simulates P, would separate.

Formally, for each (x, 1^s):
T_{x,s} = "There is no B3-style arithmetic description of x of size ≤ s."
If (x, 1^s) ∉ EutheosDesc, then T_{x,s} is a tautology.
If (x, 1^s) ∈ EutheosDesc, then T_{x,s} is false — the description itself is a counterexample.

Paper 3 question: Is there a proof system S such that:
S simulates P — i.e. if EutheosDesc ∈ P, then T_{x,s} for true instances have polynomial-size `S`-proofs, and
T_{x,s} for true instances require superpolynomial-size `S`-proofs?

If both hold, EutheosDesc ∉ P. If either fails, Paper 3 misses.

Why this family, not a generic hard family:

Generic hard tautologies — pigeonhole, Tseitin, random 3-CNF — prove some language is hard. They do not prove EutheosDesc is hard. Paper 3 must use T_{x,s} itself, because only that family is tied to the target. Using pigeonhole would be Paper 1's landing miss in proof-complexity clothes.

## D.2 — Pick the proof system, justify it, do not switch

Paper 3 must pick one system and stay with it. Options, with trade-offs written out:

D-a: Resolution
Pros: Lower bounds are known, well-understood. Pigeonhole, Tseitin have exponential resolution lower bounds.
Cons: Resolution is weak. It does not simulate P. A resolution lower bound for T_{x,s} would not imply EutheosDesc ∉ P, because P can do things resolution cannot. Picking resolution is a class-landing miss by construction.
Verdict if picked: Paper 3 closes as MISS at D.2, wrong system.

D-b: Frege (bounded-depth Frege / `AC0`-Frege)
Pros: Stronger than resolution. Lower bounds known for bounded-depth Frege via switching lemmas.
Cons: Still does not simulate P. Polynomial-size Frege proofs do not capture all of P. A Frege lower bound separates from Frege, not from P.
Verdict if picked: MISS at D.2, wrong system.

D-c: Extended Frege
Pros: Extended Frege does simulate P — polynomial-size Extended Frege proofs correspond to P reasoning, modulo standard assumptions. This is the only system on this list that can land on NP vs P.
Cons: No superpolynomial lower bound is known for Extended Frege for any tautology family. Proving one for T_{x,s} would be a breakthrough on its own, stronger than P ≠ NP in the usual ordering. Paper 3 would have to prove what the field cannot.
Verdict if picked: Correct system, but the lower bound is the whole problem. Paper 3 must either exhibit the lower-bound argument or record that it is out of reach.

D-d: Algebraic — Polynomial Calculus / Nullstellensatz
Pros: Natural for arithmetic descriptions. T_{x,s} is arithmetic at heart. Lower bounds known for some families.
Cons: Algebraic systems do not cleanly simulate P. The translation from "EutheosDesc ∈ P" to "polynomial-size algebraic proofs exist" is not automatic. Paper 3 must write that translation out, or record it as unproved. Algebrization also bites hardest here — the system is algebraic, so the argument algebrizes by construction unless a non-algebraic step is named.

Pick, locked for Paper 3: D-c Extended Frege, with D-d as the fallback to test only if D-c misses.

Reason: D-c is the only system that can land on the right classes. Picking a weaker system to get a known lower bound is the mirror-landing miss. Paper 3 would rather miss honestly at the lower bound than prove a lower bound for the wrong system.

## D.3 — The diagonal / landing step, on paper

Assume, for contradiction:
Assumption (A): EutheosDesc ∈ P.
Then, under D-c:

Step 1 — Short proofs exist.
If EutheosDesc ∈ P, there is a polynomial-time decider for it. That decider, run on (x, 1^s), either finds a description of size ≤ s or proves none exists. The trace of that decider can be encoded as an Extended Frege proof of T_{x,s} when T_{x,s} is true, of size poly(|x| + s).

Paper 3 must write that encoding out. "P reasoning can be formalized in Extended Frege" is standard, but Paper 3 must state the exact size bound and the exact encoding of the B3-style arithmetic description checker. If the encoding blows up superpolynomially — e.g. because the arithmetic description checker needs to reason about all descriptions of size ≤ s, of which there are exponentially many — then Step 1 fails and Paper 3 misses at D.3.

Step 2 — Long proofs required.
Prove that T_{x,s} for true instances require superpolynomial-size Extended Frege proofs.

This is the whole problem. Paper 3 must either:
Exhibit a lower-bound argument — e.g. via interpolation, feasible interpolation, or a reduction from a known hard family to T_{x,s} — or
Record that no such argument is in hand.

Reduction option to test:
Reduce a known hard tautology family — e.g. pigeonhole or Tseitin — to T_{x,s} via a polynomial-size, Extended-Frege-preserving reduction.
If such a reduction exists, and the source family is hard for Extended Frege, then T_{x,s} is hard for Extended Frege.
But: no source family is known to be hard for Extended Frege. The reduction would transfer hardness we do not have. Paper 3 must not pretend otherwise.

Step 3 — Contradiction.
Step 1 says short proofs exist under Assumption (A). Step 2 says short proofs do not exist. Contradiction. Therefore Assumption (A) is false: EutheosDesc ∉ P.

Landing check for D.3:
Class landing: Extended Frege simulates P, so the contradiction lands on NP vs P. PASS, if Step 1's encoding is written.
Language landing: T_{x,s} is tied to EutheosDesc by definition. PASS, if Step 2 is about T_{x,s} itself, not a generic family.
If Step 2 is about a generic family with no reduction to T_{x,s}, language landing MISS.

## D.4 — Barrier checks, in writing

Relativization:
Add oracle A. Does the Extended Frege lower bound survive?
Extended Frege proofs can query A? The proof system with oracle gates is not the same system. Paper 3 must state whether the lower-bound argument uses any property that breaks with an oracle.
Feasible interpolation — the main tool for Extended Frege lower bounds — is known to relativize in some forms and not others. Paper 3 must name which form it uses, if any.
If the argument proves separation for all A, it fails. Name the oracle-break step, or record MISS.

Natural proofs:
A proof-complexity lower bound is not a natural proof in the Razborov–Rudich sense — it is not a property of random functions. Paper 3 escapes natural proofs the same way Paper 1 did: by giving up largeness.
But Paper 3 must state the give-up explicitly: the hard tautologies T_{x,s} are a vanishingly small, highly structured family. They are not large. The lower bound, if proved, would be for this family, not for a large set.
If Paper 3 claims a large family of hard tautologies, it fails. Name the give-up.

Algebrization:
This is the hardest barrier for Paper 3, because T_{x,s} is arithmetic.
If the lower-bound argument is purely algebraic — e.g. via Polynomial Calculus degree / size — it algebrizes. The algebraic extension preserves the arithmetic structure.
Paper 3 must name a non-algebraic step. Candidates to test:
Candidate 1: The description-size bound s is unary (1^s). Does algebraic extension preserve unary vs binary encoding? If it smears 1^s into a polynomial, that is a non-algebraic step. If it preserves it, candidate fails.
Candidate 2: The "no description exists" quantifier is universal over all descriptions. Does algebraic extension preserve universal quantification over a discrete set? Paper 3 must check.
If no candidate survives, Paper 3 misses at algebrization, same as Paper 1.

## D.5 — Verdict gate for Paper 3

Paper 3 passes to Lean only if all are written:

[ ] D.2: Extended Frege picked, justification written, no switch.
[ ] D.3 Step 1: P-to-Extended-Frege encoding written, size bound poly(|x|+s).
[ ] D.3 Step 2: Lower bound for T_{x,s} exhibited, or reduction to a known-hard family exhibited with that family's hardness proved.
[ ] D.4: Relativization oracle-break step named, natural-proofs give-up stated, algebrization non-algebraic step named.

If any box is unchecked, Paper 3 closes:
Paper 3 — MISS at [section] — [reason]. Move to Paper 4 (C — GCT).

---

## Talitha's checkpoint report — 2026-12-04

### CHECKPOINT 1 — D.2 + D.3 Step 1 (system pick + simulation direction)
- D.2: **PASS.** Extended Frege picked, justification written (the only listed system that simulates P), no switch. Resolution and bounded-depth Frege are correctly rejected in the draft as class-landing misses by construction; the D-d algebraic fallback is noted, not switched to.
- D.3 Step 1: **PASS — encoding written here.** T_{x,s} as a propositional formula: free variables are the description bits (≤ s positions over the certificate alphabet) together with the internal wires of the B3-style verifier circuit run on (x, description); the formula asserts the verifier rejects every description. Its size is poly(|x| + s): the verifier is polynomial-size, and s enters in unary, so "all descriptions of size ≤ s" costs s variable-blocks, not 2^s formula size — the exponential count of descriptions lives in the assignment space, not the formula. Now suppose a polynomial-time decider D for EutheosDesc exists. D has polynomial-size circuits (P ⊆ P/poly). Extended Frege proves the evaluation of a polynomial-size circuit with polynomial-size proofs — extension variables name the wires, each gate is one extension step — so D's rejecting computation on (x, 1^s), composed with the polynomial-time translation from (x, 1^s) to the formula T_{x,s}, yields an Extended Frege proof of T_{x,s} of size poly(|x| + s). The draft's worry — that the checker must "reason about all descriptions" — does not blow up the encoding: the decider never enumerates them, and neither does the proof; the universality is carried by the free description variables. Step 1 stands.
- Class landing: PASS (Extended Frege simulates P; the contradiction, if Step 2 existed, lands on NP vs P). Language landing, by design: PASS (T_{x,s} is EutheosDesc non-membership by definition — the first paper in the programme whose two landings are both well-posed before the hard step).

### CHECKPOINT 2 — D.3 Step 2 (the lower bound)
- Verdict: **MISS — no lower-bound argument in hand, and the obstruction is a named open problem, not a gap in effort.**
- No tautology family — not T_{x,s}, not pigeonhole, not Tseitin, not any family — is known to require superpolynomial-size Extended Frege proofs. Superpolynomial lower bounds are unknown even for (plain) Frege. This has been open for decades and is one of the central open problems of proof complexity.
- The reduction option fails for the draft's own stated reason, confirmed: a reduction transfers hardness, and there is no source hardness to transfer. Every family hard for weak systems (resolution, bounded-depth Frege, Polynomial Calculus) is easy for Extended Frege or unclassified, because Extended Frege can formalize the very counting/linear-algebra arguments those lower bounds are proved against.
- The interpolation option is blocked by a named barrier: feasible interpolation for Extended Frege would have cryptographic consequences (Krajíček–Pudlák: feasible interpolation for strong systems implies insecurity of Diffie–Hellman / RSA-type schemes). So the standard tool for Step 2 is not merely missing; using it successfully would break standard cryptography. Programme note: this is the *second* paper stopped by a cryptography wall — Paper 2 by the Liu–Pass equivalence (meta-hardness = one-way functions), Paper 3 by the interpolation barrier (proof lower bounds ⇒ broken key exchange). Two different doors, same wall.
- Step named: D.3 Step 2. Paper 3 misses here, before the barrier checks are even reached.

### CHECKPOINT 3 — D.4 (barriers)
- Relativization: **MISS (gate unmet).** No oracle-break step can be named, because there is no lower-bound argument in hand whose steps could be tested against an oracle — Checkpoint 2 closed first. Recorded as unmet, not as passed-over.
- Natural proofs: **PASS.** Give-up stated: the family { T_{x,s} } is a vanishingly small, highly structured set of tautologies, indexed by arithmetic non-membership; largeness is given up explicitly, exactly as in Paper 1's B.4.2. A proof-complexity lower bound is a statement about proof length for a named family, not a large constructive property of random functions.
- Algebrization: **MISS.** Candidate 1 (unary 1^s): FAILS — unary-vs-binary is an input-encoding convention, a parameter of the instance, not a step in any argument; algebraic extension acts on oracles/functions and does not rewrite instance encodings, so there is nothing here to break, and nothing that breaks. Candidate 2 (universal quantifier over descriptions): FAILS — in the propositional encoding the universal quantifier is already compiled away (free description variables in a polynomial-size verifier formula); in the algebraic reading it becomes quantification over a finite field set, which the algebraic systems (Polynomial Calculus / Nullstellensatz) are built to express. The quantifier survives extension in both readings. No non-algebraic step named.
- D.5 boxes: D.2 ✓; D.3 Step 1 ✓; D.3 Step 2 ✗; D.4 ✗ (relativization unmet, algebrization missed; natural proofs ✓ alone does not fill the box).

### PAPER 3 — FINAL VERDICT (Talitha, 2026-12-04)
- D.2: PASS (Extended Frege, justified, no switch)
- D.3 Step 1: PASS (encoding written, size poly(|x| + s); both landings well-posed — a programme first)
- D.3 Step 2: MISS (no Extended Frege lower bound known for any family; interpolation route blocked by the Krajíček–Pudlák cryptography barrier)
- D.4: MISS (relativization unmet; algebrization candidates both fail; natural proofs PASS alone)
- **Overall: MISS at D.3 Step 2 — earliest fatal. No Lean file earned. Move to Paper 4 (C — GCT), the last in the locked order.**
