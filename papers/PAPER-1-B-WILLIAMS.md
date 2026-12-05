# Paper 1 — B: Williams-style separation ingredient

Banked 2026-12-04, verbatim as drafted. Paper only, no Lean.
Goal: find a Williams-style ingredient for EutheosLanguage, or record exactly where it misses.
Verdict as drafted: MISS at B.3.4 (landing) and B.4.3 (algebrization). No Lean file earned. Move to Paper 2 (A).

---

## B.1 — What Williams actually did: NEXP ⊄ ACC0

Theorem (Williams, 2010–2011): NEXP is not contained in ACC0.

ACC0 here means constant-depth, polynomial-size circuits with AND, OR, NOT, and MOD_m gates for fixed m.

This is the only known proof that a standard complexity class is not contained in ACC0. It is the template for Paper 1 because it is the only separation proof that is known to escape the natural-proofs barrier in the way we need.

### B.1.1 — Why naive diagonalization fails

The naive attempt:
Enumerate all ACC0 circuits. Diagonalize against them. Get a language outside ACC0.
fails because the diagonal language is not obviously in NEXP. Diagonalizing against all poly-size ACC0 circuits naively takes exponential time in the circuit size, with no bound that lands in NEXP.

Williams' fix is not a better diagonal. It is a faster simulation that makes the diagonal cheap enough to live in NEXP.

### B.1.2 — The two ingredients

Ingredient 1 — A nontrivial SAT algorithm for ACC0.

Williams gave an algorithm for `ACC0`-SAT that beats brute force:

Brute force on n variables: 2^n time.
Williams' algorithm: 2^n / n^{ω(1)} time — faster by a superpolynomial factor in n in the denominator.

That is, it saves a superpolynomial factor, not an exponential one. That small saving is enough. It is the entire engine of the proof.

The algorithm works by:
Reducing `ACC0`-SAT to a problem about counting / evaluating low-degree polynomials over a finite field,
Using fast zeta / Möbius transforms and the fact that MOD_m gates have low-degree polynomial approximations,
Splitting variables and using memoization so the total work is 2^n divided by a growing function of n.

No property of a random function is used. No "large" set of functions is constructed. The algorithm is a concrete procedure on a given circuit.

Ingredient 2 — The Impagliazzo–Kabanets–Wigderson connection.

If NEXP ⊆ ACC0, then every NEXP computation can be simulated by a small ACC0 circuit. In particular:

NEXP collapses in a way that lets a fast `ACC0`-SAT algorithm speed up nondeterministic simulation.
A nondeterministic machine can guess an ACC0 circuit for its own computation, then verify that guess using the fast SAT algorithm.

That guess-and-verify step is what turns the SAT speedup into a time speedup for NEXP itself.

### B.1.3 — The proof, step by step

Assume, for contradiction:
NEXP ⊆ ACC0.
Step 1 — Speed up NEXP.
Using the fast ACC0`-SAT algorithm, show that every language in `NEXP can be decided in nondeterministic time significantly faster than the trivial bound. Concretely: NTIME[2^n] can be simulated in NTIME[2^n / n^{ω(1)}] under the assumption.

The mechanism: to simulate an NEXP machine on input x, guess an ACC0 circuit that encodes its computation, then use the SAT algorithm to check that the circuit is correct. The SAT speedup makes the check cheap enough that the whole simulation beats the naive bound.

Step 2 — Diagonalize inside the speedup.
Use the nondeterministic time hierarchy theorem to diagonalize against the sped-up simulation. Construct a language L_diag that:
Is in NTIME[2^n], hence in NEXP,
Differs from every language decidable in NTIME[2^n / n^{ω(1)}] on at least one input.

Step 3 — Contradiction.
By Step 1, under the assumption NEXP ⊆ ACC0, every language in NEXP — including L_diag — is decidable in NTIME[2^n / n^{ω(1)}].
By Step 2, L_diag is not decidable in that time.
Contradiction. Therefore the assumption is false: NEXP ⊄ ACC0.

### B.1.4 — Why this escapes natural proofs

A natural proof, in the Razborov–Rudich sense, needs a property that is:
Large — holds for a random function with non-negligible probability,
Constructive — decidable in polynomial time,
Useful — implies the function is outside the target class.

Williams' argument builds no such property.

It does not define a set of "hard" functions and show Eutheos-like functions lie in it.
It does not test a given function for hardness in polynomial time.
It uses a specific algorithm (fast `ACC0`-SAT) plus a specific simulation (guess-and-verify) plus a hierarchy diagonal.

The largeness leg is the one given up. "Has a fast SAT algorithm" is not a large property of functions. It is a property of a circuit class's satisfiability problem, not a test that picks out many hard functions.

That is the exact trade Paper 1 must replicate for EutheosLanguage: give up largeness, keep constructiveness and usefulness in the simulation sense, not in the property sense.

### B.1.5 — Where relativization and algebrization bite

Relativization — the honest caveat:

Williams' proof does not relativize in the naive sense, because the SAT algorithm uses the algebraic structure of ACC0 circuits — polynomial representations over finite fields — which does not survive adding an arbitrary oracle. Give every circuit an oracle gate, and the polynomial representation breaks. The fast SAT algorithm no longer applies.

That is why the proof can separate in the unrelativized world while Baker–Gill–Solovay oracles still exist where the corresponding classes collapse.

Paper 1 must preserve this feature: the Eutheos SAT speedup, if one exists, must break when an oracle is added. If the speedup still works with an oracle, the argument relativizes and fails.

Algebrization — the remaining limit:

Aaronson–Wigderson showed that Williams' style of argument, taken alone, algebrizes in a certain sense: if you extend oracles to their low-degree algebraic extensions, the polynomial method still goes through. That does not refute Williams — NEXP ⊄ ACC0 is true — but it shows that arithmetization alone is not enough to explain why the proof works where a P vs NP proof must also work.

For Paper 1, that means: the Eutheos argument cannot be "just arithmetize the B3 verifier and diagonalize." The B3 verifier is already arithmetic. If the whole argument is arithmetic, it algebrizes and fails the gate. Paper 1 must name a non-algebraic step — a step that breaks when the oracle is replaced by its algebraic extension — or record a miss at algebrization.

### B.1.6 — What B.1 does NOT give us for Eutheos

B.1 proves a separation for NEXP vs ACC0. It does not prove:

P ≠ NP,
EutheosLanguage ∉ P,
Anything about 1419, sphenic structure, or the 6-bit certificate, except that the B3 verifier is the object the SAT speedup would have to act on.

The translation to Eutheos is not automatic. The next section, B.2, has to do the real work: pick a circuit class, state the exact SAT speedup needed, and show whether that speedup exists or is merely hoped for.

If B.2 cannot state a known SAT speedup for its chosen class, Paper 1 closes as a miss at B.2, and we move to Paper 2 (A).

---

## B.2 — Eutheos analogue: ACC0 as the circuit class

Pick, locked for Paper 1: the target circuit class is ACC0.

Not because ACC0 is P. It is not. It is because ACC0 is the only class where a Williams-style SAT speedup is known, not hoped for. If the Eutheos argument cannot be run inside ACC0, Paper 1 records a miss at B.2 and we move to Paper 2. We do not switch classes mid-paper to save the argument.

### B.2.1 — The classes, fixed

ACC0:
Constant depth.
Polynomial size.
Gates: unbounded-fan-in AND, OR, NOT, plus MOD_m gates for a fixed m.
Depth is O(1). Size is n^{O(1)}. The MOD_m gates are what make ACC0 strictly stronger than AC0.

P / NP in circuit terms:
P = languages decided by polynomial-size, polynomial-depth circuits — equivalently, uniform polynomial-size circuits.
NP = languages where membership has a polynomial-size witness checkable by a polynomial-size circuit.

EutheosLanguage is in NP by B3. The Williams question is not "is Eutheos in ACC0?" It is: "can a Williams-style speedup + diagonal be run with EutheosLanguage playing the role of the diagonal language, inside ACC0?"

That distinction is the whole paper. Do not collapse it.

### B.2.2 — The Eutheos verifier, as the object the SAT algorithm acts on

From B3, fixed:

Language: EutheosLanguage — encodings of 1419-structure numbers.
Certificate: 6 bits. Fixed length, not growing with input.
Verifier: arithmetic-certificate verifier. On input x and certificate c, it checks the 1419 arithmetic and accepts iff c is the correct certificate for x.
Actual run: |x| + 2 steps in the B1 repaired model.
Witness pair: 1419 encoding in, 1420 out.

For B.2, fix the input convention on paper:

Let n = |x| = bit-length of the input encoding.
Let the verifier take n + 6 input bits: n bits of x, 6 bits of certificate c.
Let V(x, c) be the Boolean function: "`c` certifies x is in EutheosLanguage."

Claim to prove on paper, not assume:
V(x, c) is computed by an ACC0 circuit family of size n^{O(1)} and depth O(1).
This claim is not proved by B3. B3 proves the verifier runs in |x| + 2 steps in the B1 machine model. A B1 machine step is not an ACC0 gate. Paper 1 must either:
Prove the claim by exhibiting the ACC0 circuit for the 1419 arithmetic, gate by gate, or
Record that the claim is unproved and Paper 1 stops here.

Do not hand-wave this. The 1419 arithmetic is:
Sphenic factorization check: 1419 = 3 · 11 · 43.
Divisor / sigma checks: σ(1419) = 2112, divisor lattice checks. [Erratum corrected by Talitha 2026-12-04: the draft read 2113; σ(1419) = 2112, and 2113 is σ+1, the prime gate.]
Bit reconstruction: bits {0,1,3,7,8,10} reconstruct 1419, popcount 6.

Each of those must be expressed as constant-depth MOD_m + AND/OR. If any one needs depth growing with n, the ACC0 pick fails. That is a legitimate miss, not a failure of the programme.

[TALITHA: fill — B.2.2 gate-by-gate, filled 2026-12-04]

The circuit exists. Gate by gate:

- **Input match (the only n-dependent part).** Membership forces codeVal x = 1419. With x's bits b_0..b_{n-1}: 1419 has bits {0,1,3,7,8,10} set and every other bit 0. Circuit: NOT gates on the bits that must be 0, then one unbounded-fan-in AND over all n literals. Depth 2, size O(n). No MOD gates needed.
- **Sphenic factorization check 1419 = 3 · 11 · 43.** A fact about constants. The certificate supplies p = 3, q = 11 (constant decoding of 6 cert bits: constant-size, depth O(1)); r = 43 is derived; the product check multiplies numbers < 2^12. Constant size, constant depth, zero dependence on n.
- **Divisor / sigma checks.** σ(1419) = 2112 and the divisor lattice of a fixed integer are a constant table. Size O(1), depth O(1), no input dependence.
- **Bit reconstruction / popcount.** The bit set {0,1,3,7,8,10} of the constant 1419 is exactly the input match above; its popcount is the constant 6. Nothing is counted over the input beyond the AND already counted.
- **Certificate match.** c encodes (3, 11): an AND of 6 literals. Depth 1, size O(1).
- **Combine.** One final AND of (input match) ∧ (arithmetic package) ∧ (certificate match). Total: depth ≤ 4, size O(n). V ∈ ACC0 — in fact V ∈ AC0; no MOD_m gate is used anywhere.

Consequence, stated plainly: EutheosLanguage(x) = ∃c V(x, c) is an OR over the 64 constant certificates of an ACC0 circuit, so EutheosLanguage ∈ ACC0 as well (depth ≤ 5, size O(n)). Per B.2.4, that places Eutheos in P and kills it as a separator. Checkpoint 1 passing is itself evidence against the B4 goal for this language — the same fact as the brute-force observation (64 certificates × the |x|+2 verifier is a polynomial-time decider), seen from the circuit side.

### B.2.3 — The SAT speedup needed, stated exactly

Known theorem (Williams) — the only speedup Paper 1 may use:
There exists an algorithm for ACC0`-SAT on `n variables that runs in time 2^n / n^{ω(1)}.
That is: faster than brute-force 2^n by a superpolynomial factor in the denominator. Not exponential speedup. Superpolynomial denominator saving.

What Paper 1 needs from that theorem:

For the Eutheos verifier circuit V_n on n + 6 variables, we need:

SAT instance: "Does there exist a certificate c such that V(x, c) = 1?" — for fixed x, this is SAT over the 6 certificate variables, with x hard-coded.
Speedup applied: The Williams algorithm decides that SAT instance in time 2^{n+6} / (n+6)^{ω(1)} in the worst case — but the instance has only 6 free variables. Paper 1 must be explicit about what the speedup buys here.

The hard truth to write down in B.2:

A 6-bit certificate is too small for the Williams speedup to bite in the naive way. Brute-forcing 6 bits is 64 cases. No superpolynomial denominator saving on 64 cases gives a diagonal.

Therefore Paper 1 cannot apply Williams directly to "guess the 6-bit certificate." The SAT instance that needs speeding up must be larger. Paper 1 must pick one of these two reformulations, and defend it:

Reformulation B-a — SAT over the input, not the certificate:
Instance: "Does there exist an input x of length n such that V(x, c) = 1 for some c?"
Free variables: n + 6. Now the Williams speedup has room to act.
Cost: the diagonal language built this way is about existence of an input, not about EutheosLanguage itself. Paper 1 must show the diagonal language reduces to EutheosLanguage, or record a miss at B.3.

Reformulation B-b — SAT over the circuit description, not the input:
Instance: "Does there exist an ACC0 circuit of size s that decides EutheosLanguage on inputs of length n?"
Free variables: the circuit description, size poly(n).
This is the true Williams shape: guess-and-verify a circuit, use SAT to check it.
Cost: the guess-and-verify step needs the IKW-style connection — assuming Eutheos is in ACC0 must let us speed up nondeterministic simulation. Paper 1 must write that connection out, not cite it.

If neither reformulation can be written down without assuming what is to be proved, Paper 1 closes as a miss at B.2.

### B.2.4 — What "Eutheos in ACC0" would mean, and what it would not mean

Be precise, because this is where false conclusions creep in:

If EutheosLanguage were proved to be outside ACC0 by a Williams argument, that would not prove EutheosLanguage ∉ P. ACC0 is strictly weaker than P. A language can be outside ACC0 and still in P — parity is the classic example.
If EutheosLanguage were proved to be in ACC0, that would place it in P, which would be a negative result for the separation programme — it would kill Eutheos as a separator.
Therefore: B.2 alone cannot separate Eutheos from P. It can only set up the machinery. The separation, if it comes, comes in B.3 from the diagonal + the IKW-style connection, not from "Eutheos is / is not in ACC0."

Paper 1 must keep that sentence visible. Any draft that claims "Eutheos ∉ ACC0 ⇒ P ≠ NP" is wrong and must be struck.

### B.2.5 — Verdict gate for B.2

B.2 passes to B.3 only if all three are written down:

[ ] V(x, c) exhibited as an ACC0 circuit, gate by gate, depth O(1), size n^{O(1)} — or a proof that no such circuit exists, with the obstruction named.
[ ] SAT reformulation chosen: B-a (SAT over input) or B-b (SAT over circuit description), with the exact instance and variable count stated.
[ ] Speedup stated: Williams 2^n / n^{ω(1)} applied to that instance, with what it buys made explicit — not "speedup, therefore diagonal."

If any box is unchecked, Paper 1 closes:
Paper 1 — MISS at B.2 — [reason]. Move to Paper 2 (A).

---

## B.3 — The diagonal step: does it land on Eutheos?

This is where Paper 1 lives or dies. B.1 gave the Williams mechanism. B.2 fixed ACC0 and the SAT instance. B.3 must show the diagonal language is EutheosLanguage — or record exactly why it is not.

### B.3.1 — The diagonal, in Williams form

Fix the ACC0 circuit class and the reformulation from B.2. For this draft, take B-b — SAT over the circuit description — because it is the true Williams shape. B-a is kept as a fallback, and its failure mode is named in B.3.5.

Enumerate all ACC0 circuit families of size n^{O(1)} and depth O(1):
C_1, C_2, C_3, …
Each C_i is a candidate decider for EutheosLanguage on inputs of length n.

Assume, for contradiction:
Assumption (A): EutheosLanguage is decided by some ACC0 family — i.e. there exists i such that C_i decides EutheosLanguage on all inputs.
Paper 1 does not assume EutheosLanguage ∈ P. It assumes the strictly weaker EutheosLanguage ∈ ACC0. If the diagonal kills even that, we learn Eutheos is outside ACC0 — which, per B.2.4, does not by itself prove P ≠ NP. Keep that visible.

### B.3.2 — Guess-and-verify, Eutheos version

Under Assumption (A), build a nondeterministic simulation that decides EutheosLanguage faster than brute force:

Step 1 — Guess.
On input x of length n, nondeterministically guess an index i and a circuit C_i of size poly(n) that claims to decide EutheosLanguage.

Step 2 — Verify the guess.
Check that C_i is correct. That check is the SAT instance from B.2:
"For all inputs y of length n, does C_i(y) = V(y, c) for some certificate c?"
Equivalently, the failure instance:
"Does there exist y, c such that C_i(y) ≠ V(y, c)?"
If that failure instance is unsatisfiable, C_i is correct.

Step 3 — Apply the Williams speedup.
Decide the failure instance using the Williams ACC0`-SAT algorithm in time `2^{O(n)} / n^{ω(1)}, rather than brute-force 2^{O(n)}.

Step 4 — Decide.
If a correct C_i is found, output C_i(x). Otherwise reject.

Under Assumption (A), this simulation is correct, and it runs in nondeterministic time 2^n / n^{ω(1)} — faster than the trivial bound.

Paper gap to fill — do not skip this:

The verification in Step 2 is a universal statement: "for all y." Williams' SAT algorithm decides existential SAT: "does there exist an assignment?" The failure instance converts universal to existential by negating — that part is fine — but the instance size is now O(n) variables for y plus 6 for c plus the circuit description.

Paper 1 must write down, exactly:
How many variables are in the failure instance,
How large the ACC0 circuit encoding the failure instance is,
Whether the Williams speedup applies to a circuit of that size and depth, or whether the encoding blows up depth / size past where Williams applies.

If the encoding blows up past ACC0 — e.g. it needs MOD_m gates with m growing in n, or depth growing in n — then the speedup does not apply, and Paper 1 misses at B.3.2. That is a legitimate miss.

[TALITHA: fill — B.3.2 failure-instance accounting, filled 2026-12-04]

The encoding does not blow up. The failure instance "∃ y, c : C_i(y) ≠ V(y, c)" is a circuit in the free variables (y, c): n + 6 variables. Its gates are C_i's gates (ACC0 by assumption, size n^{O(1)}, depth O(1)) plus V's gates (ACC0 by the B.2.2 fill, size O(n), depth ≤ 4) plus one XOR/negation layer. Total size n^{O(1)}, depth O(1): the failure instance is an ACC0-SAT instance, and the Williams speedup applies to it formally. B.3.2 is not where Paper 1 dies. It dies at the landing, B.3.4.

### B.3.3 — The hierarchy diagonal

Assume the speedup from B.3.2 holds. Then:

EutheosLanguage is decidable in nondeterministic time 2^n / n^{ω(1)} under Assumption (A).
By the nondeterministic time hierarchy theorem, there exists a language L_diag that is decidable in NTIME[2^n] but not in NTIME[2^n / n^{ω(1)}].

Construct L_diag by the standard hierarchy diagonal:
On input x, simulate the x`-th nondeterministic machine for `2^{|x|} / |x|^{ω(1)} steps, and output the opposite of what it outputs.
That construction is textbook. Paper 1 does not need to re-prove the hierarchy theorem. It needs to do the next step, which is not textbook.

### B.3.4 — The landing problem: is L_diag Eutheos?

This is the step most separation attempts skip, and it is where Paper 1 must be ruthless.

L_diag as constructed in B.3.3 is some language in NTIME[2^n] ∖ NTIME[2^n / n^{ω(1)}]. That alone proves:
There exists a language in NEXP outside the sped-up time bound.
It does not prove:
EutheosLanguage is that language.
For Paper 1 to separate Eutheos, it needs one of these three landings, stated exactly:

Landing 1 — Equality:
L_diag = EutheosLanguage.
Paper 1 must prove the hierarchy diagonal, when run on Eutheos inputs, outputs exactly the Eutheos characteristic function. That requires the diagonal simulation to be about EutheosLanguage, not about an arbitrary NTIME machine. No such argument is in hand. If Paper 1 cannot write it, Landing 1 fails.

Landing 2 — Reduction:
L_diag ≤ EutheosLanguage via a reduction that preserves the time bound — e.g. a polynomial-time many-one reduction, or a reduction computable in time 2^n / n^{ω(1)}.
If L_diag reduces to EutheosLanguage, and L_diag is not in the sped-up class, then EutheosLanguage is not in the sped-up class either. Under Assumption (A), that is a contradiction.

Paper 1 must exhibit the reduction, gate by gate / step by step. "Eutheos is expressive enough to encode diagonalization" is not a reduction. A reduction is a function, with a time bound, with a proof that x ∈ L_diag ⇔ f(x) ∈ EutheosLanguage.

The 1419 structure is a candidate encoding here: the sphenic 3-cube, divisor lattice, sigma bridge give a small arithmetic language that might encode a diagonal step. "Might" is not a reduction. Paper 1 must either write f down, or record Landing 2 as unproved.

Landing 3 — Transfer via assumption:
Assumption (A) implies L_diag is in the sped-up class, regardless of what L_diag is, because Assumption (A) implies all of NEXP is in the sped-up class.
This is the true Williams transfer. In Williams' original proof, Assumption (A) is NEXP ⊆ ACC0, which is a statement about all of NEXP, not about one language. So the diagonal language, whatever it is, is in NEXP, hence under the assumption it is in the sped-up class — contradiction.

For Eutheos, Assumption (A) is not about all of NEXP. It is about one language: EutheosLanguage.

Therefore Landing 3 fails for Eutheos as stated. Paper 1 must record that failure explicitly:
Williams' transfer works because the assumption is global (NEXP ⊆ ACC0). The Eutheos assumption is local (EutheosLanguage ∈ ACC0). A local assumption does not transfer to an arbitrary diagonal language.
To fix Landing 3, Paper 1 would need to strengthen Assumption (A) to a global assumption — e.g. NP ⊆ ACC0 or NEXP ⊆ ACC0 — and then the diagonal separates some language, not Eutheos. That proves NP ⊄ ACC0 or NEXP ⊄ ACC0, which Williams already proved. It does not prove EutheosLanguage ∉ P.

That is the central B.3 trap. Write it down, do not route around it.

### B.3.5 — The B-a fallback, and why it also misses

If B-b fails at Landing 3, the fallback is B-a: SAT over the input, not the circuit description.

B-a diagonal:
On input x, ask: does there exist y of length n such that V(y, c) = 1 and y differs from x in a diagonal way?
The diagonal language built this way is about existence of Eutheos inputs, not about deciding EutheosLanguage. It is a language of the form:
{ x : ∃ y, y ∈ EutheosLanguage ∧ y ≠ x ∧ … }
That language is in NP, but Paper 1 must show it equals EutheosLanguage or reduces to it. It does not, on its face. It is a different language built from EutheosLanguage. Separating that language does not separate EutheosLanguage.

Record B-a as: miss at landing, same trap, different shape.

### B.3.6 — Verdict gate for B.3

B.3 passes to B.4 only if one landing is written down in full:

[ ] Landing 1 — equality proved, diagonal = Eutheos, step by step, or
[ ] Landing 2 — reduction f exhibited, with time bound and ⇔ proof, or
[ ] Landing 3 — global assumption justified, with explicit statement that the separated language is not claimed to be Eutheos, and the paper's goal is restated accordingly.

If none is written, Paper 1 closes:
Paper 1 — MISS at B.3 — Landing problem. The diagonal separates some language, not EutheosLanguage. The local assumption does not transfer. Move to Paper 2 (A).

---

## B.4 — Barrier checks, in writing

B.4 is not a formality. It is the gate that decides whether Paper 1 earns a Lean file. Each barrier must be checked against the *actual* argument built in B.1–B.3, not against Williams in general.

If B.3 closed as a miss at the landing problem, B.4 is still written — because the barrier analysis of *why* the landing fails is what Paper 2 (A) will build on. Do not skip B.4 because B.3 missed.

### B.4.1 — Relativization: does the Eutheos–Williams argument survive an oracle?

**Test:** Add an arbitrary oracle `A` to every machine and every circuit. Re-run B.1–B.3 with `A` present. Does the argument still prove separation?

**Step 1 — Oracle version of the SAT speedup.**
- In B.2, the Williams speedup was: `ACC0`-SAT in `2^n / n^{ω(1)}`.
- With oracle `A`, circuits become `ACC0^A` circuits: `ACC0` circuits plus oracle gates that query `A` in one step.
- Question: does the Williams SAT algorithm still run in `2^n / n^{ω(1)}` on `ACC0^A` circuits?

**Answer to write down: No, in general.**

The Williams algorithm works by:
- Representing `MOD_m` gates as low-degree polynomials over a finite field,
- Using fast zeta / Möbius transforms over those polynomial representations,
- Splitting variables and memoizing.

An oracle gate has no such polynomial representation. There is no low-degree polynomial that represents "query `A` on this input" for arbitrary `A`. The polynomial method breaks at the oracle gate.

Therefore the SAT speedup **does not** survive an arbitrary oracle. That is good news for Paper 1 — it means the argument does not relativize in the naive way.

**Step 2 — Oracle version of the diagonal.**
- In B.3, the diagonal used the speedup to simulate EutheosLanguage faster than brute force.
- With oracle `A`, the speedup is gone (Step 1). The simulation falls back to brute force.
- The hierarchy diagonal still works — the time hierarchy theorem relativizes — but it now diagonalizes against brute-force time, not sped-up time. It no longer produces a language outside the sped-up class, because there is no sped-up class with an oracle.

**Step 3 — Verdict for relativization.**

> **Relativization: PASSES the gate, conditionally.**

The Williams ingredient is non-relativizing *because* the SAT speedup breaks with an oracle. Paper 1 preserves that feature **only if** the Eutheos SAT instance in B.2 actually uses the polynomial representation.

Paper 1 must name the exact step where the oracle breaks the argument. If the Eutheos SAT instance in B.2 does not use the polynomial representation — e.g. if it brute-forces the 6-bit certificate, or if it uses a different speedup that does survive oracles — then the argument relativizes and fails.

**Fill-in for the paper:**
> The oracle breaks the argument at B.2.3 / B.3.2, step ___: [name the step]. Without that step, the speedup is gone and the diagonal does not land.

If that fill-in cannot be written, relativization is **NOT PASSED**. Record it as a miss.

[TALITHA: fill — B.4.1, filled 2026-12-04]
The oracle breaks the argument at B.3.2 Step 3, inside the Williams ACC0-SAT algorithm: the step that represents MOD_m gates as low-degree polynomials over a finite field and runs the zeta / Möbius transforms over that representation. An oracle gate has no low-degree polynomial representation, so that step cannot be executed for ACC0^A circuits; the speedup is gone, the simulation falls back to brute force, and the diagonal has no sped-up class to land outside. Step named; B.4.1 PASS, conditional as drafted.

### B.4.2 — Natural proofs: which leg is given up?

**Test:** Does Paper 1 define a property `P` of Boolean functions such that:
- **Large:** `P(f)` holds for a random `f` with non-negligible probability,
- **Constructive:** `P(f)` is decidable in time polynomial in the truth table of `f`,
- **Useful:** `P(f)` implies `f` is outside the target class?

If all three hold, Paper 1 is a natural proof, and Razborov–Rudich says it cannot separate P from NP without breaking pseudorandom functions. Paper 1 must give up at least one leg, and prove the give-up.

**Step 1 — Is there a property at all?**
- In B.1–B.3, Paper 1 defines no property `P(f)` of a general Boolean function.
- It defines a *procedure*: guess a circuit, verify with SAT, diagonalize.
- It defines a *specific* language: EutheosLanguage, via 1419 arithmetic.
- It does **not** define a test that takes an arbitrary function's truth table and says "hard" or "easy."

That already breaks the natural-proofs shape. But Paper 1 must be explicit, because a reviewer will ask: "Isn't 'has a fast SAT algorithm' a property?"

**Step 2 — Name the give-up.**

> **Largeness is given up. Constructiveness and usefulness are kept in the simulation sense, not the property sense.**

Write it out:

- **Largeness — GIVEN UP.** "Has a fast SAT algorithm" is not a property of a random function. A random function has no small `ACC0` circuit, no fast SAT algorithm, and no structure for the polynomial method to act on. The set of functions with a Williams SAT speedup is vanishingly small. It is not large. Paper 1 does not claim otherwise.
- **Constructiveness — KEPT, in simulation sense.** The SAT algorithm is constructive: given a circuit, it runs in `2^n / n^{ω(1)}` time. That is not "constructive" in the Razborov–Rudich sense — which means polynomial in the *truth table* size, i.e. `poly(2^n)` — but Paper 1 must state the distinction. The Williams algorithm is constructive as an *algorithm on circuits*, not as a *property test on truth tables*. If Paper 1 conflates those two, it fails this check.
- **Usefulness — KEPT, in simulation sense.** The SAT speedup is useful: it lets the diagonal land outside the sped-up class. But it is useful *for this specific simulation*, not as a general test that implies hardness for a large class of functions.

**Step 3 — The Eutheos-specific trap.**

EutheosLanguage is *one* function family, defined by 1419 arithmetic. A property that picks out exactly EutheosLanguage is maximally non-large. That is good for escaping natural proofs, but bad for Landing 3 in B.3:

- Non-large property ⇒ cannot transfer to arbitrary diagonal language.
- That is the same landing problem from B.3.4, seen from the natural-proofs side.

Paper 1 must write that trade-off down:

> Giving up largeness is what lets Paper 1 escape Razborov–Rudich. Giving up largeness is also what breaks the transfer in B.3 Landing 3. You cannot have both. Paper 1 must choose: either the argument is large enough to transfer, in which case it is natural and fails; or it is non-large enough to escape natural proofs, in which case it does not transfer to Eutheos.

**Verdict for natural proofs:**

> **Natural proofs: PASSES the gate, by giving up largeness explicitly.**

Passes **only if** the paper states the give-up in the form above, with the trade-off acknowledged. If the paper claims a large, constructive, useful property, it fails. If the paper claims no property at all without explaining why the SAT procedure is not a property in disguise, it fails for vagueness.

**Fill-in for the paper:**
> We give up largeness because [one sentence]. The property / procedure we use is [name it]. It is not large because [proof / counting argument].

[TALITHA: fill — B.4.2, filled 2026-12-04]
We give up largeness because the procedure used — guess a circuit, verify it by ACC0-SAT, diagonalize inside the speedup — is a property of a circuit class's satisfiability problem, not of a random Boolean function. It is not large because a random function has no polynomial-size ACC0 circuit at all, hence no circuit for the SAT procedure to act on: the set of functions the procedure can even be applied to has density zero among all functions. B.4.2 PASS, with the B.3 transfer trade-off stated in the draft above.

### B.4.3 — Algebrization: does the argument survive algebraic extension?

**Test:** Replace every oracle `A` with its algebraic extension `Ã` — the low-degree polynomial extension of `A` over a finite field. Re-run B.1–B.3. Does the argument still prove separation?

This is the Aaronson–Wigderson test. It is strictly stronger than relativization, because algebraic oracles *do* have polynomial representations. The polynomial method that breaks with a random oracle may survive with an algebraic oracle.

**Step 1 — Algebraic version of the SAT speedup.**
- In B.4.1, the SAT speedup broke with a random oracle because oracle gates have no polynomial representation.
- With an algebraic oracle `Ã`, oracle gates *do* have a low-degree polynomial representation — that is the definition of the algebraic extension.
- Question: does the Williams SAT algorithm now run in `2^n / n^{ω(1)}` on `ACC0^Ã` circuits?

**Answer to write down: Yes, in principle, for the polynomial part.**

The polynomial method is *designed* for algebraic oracles. The zeta / Möbius transforms, the low-degree approximations, the variable splitting — all of those go through when the oracle is algebraic. Aaronson–Wigderson's point is exactly this: arithmetization alone does not break algebrization.

**Step 2 — What breaks, if anything?**
- If the entire Eutheos argument is "arithmetize the B3 verifier, apply Williams SAT, diagonalize," then it **algebrizes**. The algebraic oracle version goes through, and the argument proves separation in a world where Aaronson–Wigderson show such arguments cannot separate P from NP in general.
- Therefore Paper 1 **must** name a non-algebraic step — a step that breaks when the oracle is replaced by its algebraic extension.

**Candidate non-algebraic steps to test on paper — none are assumed to work:**

- **Candidate 1 — The 6-bit certificate is not algebraic.** The certificate is 6 bits, fixed. Its verification is arithmetic, but the *fixed length* is a combinatorial fact, not an algebraic one. Does the algebraic extension preserve "certificate length = 6"? Paper 1 must show whether it does or does not. If the algebraic extension can simulate a 6-bit certificate with a low-degree polynomial, this candidate fails.
- **Candidate 2 — The 1419 arithmetic is specific, not generic.** The sphenic factorization `1419 = 3·11·43`, the sigma bridge `σ(1419) = 2112` [erratum corrected by Talitha 2026-12-04: draft read 2113; 2113 is σ+1], the bit set `{0,1,3,7,8,10}` — these are specific numbers, not generic algebraic structure. Does the algebraic extension preserve specificity? Paper 1 must argue: does `Ã` preserve "this is the number 1419" or does it smear it into a polynomial that also accepts 1420, 1421, …? If it smears, that is a non-algebraic step. If it preserves, this candidate fails.
- **Candidate 3 — The B1 machine model is not algebraic.** The B1 repaired model is a Turing machine with a transition table decoded arithmetically, base-256 digits, states 0–31, tape symbols 0–3. Is that model algebraic? Paper 1 must check: does the algebraic extension of the B1 machine preserve the step-count bound `|x| + 2`? If the extension changes the step count, that is a non-algebraic step. If it preserves it, this candidate fails.

Paper 1 must test all three candidates, in writing, and record which — if any — survive.

**Step 3 — Verdict for algebrization.**

> **Algebrization: NOT PASSED on the current record.**

On the current record, Paper 1 has no named non-algebraic step that survives scrutiny. The B3 verifier is arithmetic. The Williams SAT algorithm is algebraic. The diagonal is combinatorial but the hierarchy theorem algebrizes.

That means Paper 1, as built in B.1–B.3, **algebrizes**. It does not pass B.4.3.

This is not a defect in the drafting. It is the honest verdict of the gate. Aaronson–Wigderson is the barrier that Williams-style arguments are known to struggle with, and Paper 1 has not yet found the ingredient that breaks it.

**Fill-in for the paper:**
> Algebrization blocks Paper 1 at [name the step]. The non-algebraic candidate tested was [Candidate 1 / 2 / 3]. It fails because [reason]. No other non-algebraic step is in hand.

[TALITHA: fill — B.4.3, filled 2026-12-04]
All three candidates tested; all three fail.
- Candidate 1 (6-bit certificate, fixed length): FAILS. The algebraic extension acts on oracle gates; certificate length is part of the verifier's input format and is untouched by Ã. And the verifier's arithmetic on certificate bits is low-degree polynomial in those bits, so the certificate step is algebraic in itself. Nothing breaks.
- Candidate 2 (1419 specificity): FAILS. Constants are degree-0 polynomials, and the indicator of the single value 1419 is a polynomial condition (finite interpolation over the field), so "x encodes exactly 1419" survives algebraic extension intact. Specificity is preserved, not smeared — and preservation is exactly what algebrization needs. (With σ(1419) = 2112, corrected.)
- Candidate 3 (B1 machine model, |x| + 2 step bound): FAILS. Aaronson–Wigderson algebrization is defined for oracle machines with time bounds; arithmetizing a transition table is the canonical algebrizing construction, and step counts are preserved under it. The |x| + 2 bound survives the extension; no step breaks.
Algebrization blocks Paper 1 at every step it was tested. No non-algebraic step is in hand. B.4.3 MISS — the argument algebrizes.

### B.4.4 — Combined verdict for Paper 1

| Barrier | Verdict | Reason |
| --- | --- | --- |
| Relativization | PASS, conditional | SAT speedup breaks with random oracle, if the Eutheos instance uses the polynomial representation |
| Natural proofs | PASS, by give-up | Largeness explicitly given up; trade-off with B.3 transfer acknowledged |
| Algebrization | FAIL | No named non-algebraic step; argument as built algebrizes |

Paper 1 verdict:
Paper 1 — MISS at B.4.3 (algebrization) and B.3.4 (landing).

The Williams mechanism survives relativization and escapes natural proofs by giving up largeness. It does not survive algebrization on the current record, and the diagonal does not land on EutheosLanguage because the assumption is local, not global.

No Lean file is earned. Move to Paper 2 (A) — Meta-complexity.
That verdict is the product of Paper 1. It is not a failure of the programme. It is what "paper first" is for: a miss on paper costs a page, a miss in Lean costs a proof claim.

---

## Talitha's checkpoint report — 2026-12-04

### CHECKPOINT 1 — B.2.2 — The ACC0 circuit
Verdict: **PASS** — circuit exhibited in the B.2.2 fill above. Depth ≤ 4 for V (≤ 5 for Eutheos itself), size O(n). In fact V ∈ AC0; no MOD_m gate is used.
SAT reformulation chosen: B-b (as drafted) — flagged moot: with V exhibited in ACC0 and a constant 6-bit certificate, the only large SAT instance is the B.3.2 failure instance, and B.3.2's accounting (fill above) shows the speedup applies to it formally. Paper 1 does not die at B.3.2.
Sting, recorded: the PASS proves EutheosLanguage ∈ ACC0 ⊆ P. Per B.2.4 that kills Eutheos as a separator. Checkpoint 1 passing is evidence against the B4 goal for this language.

### CHECKPOINT 2 — B.3.4 — The landing
- Landing 1 (equality): **MISS.** L_diag is built by simulating the i-th nondeterministic machine on x and negating; no step in that construction references 1419, codeVal, or the Eutheos predicate. Nothing forces the diagonal's output function to coincide with the fixed pattern "codeVal x = 1419," and no such argument is in hand.
- Landing 2 (reduction): **MISS — disproved, not merely unwritten.** By Checkpoint 1, EutheosLanguage ∈ P. If a polynomial-time f had x ∈ L_diag ⇔ f(x) ∈ EutheosLanguage, then L_diag ∈ P ⊆ NTIME[2^n / n^{ω(1)}] — polynomial time sits below the sped-up bound — contradicting the hierarchy construction of L_diag. No such f exists. The target is too easy to land on.
- Landing 3 (transfer): **MISS.** The transfer step cannot be written. Williams' transfer uses the global assumption NEXP ⊆ ACC0 essentially; the Eutheos assumption is local, and by Checkpoint 1 it is outright true — a true local assumption says nothing about an arbitrary diagonal language.
Verdict: **MISS — no landing.** Earliest fatal checkpoint of Paper 1.

### CHECKPOINT 3 — B.4.3 — Algebrization
Candidate 1: FAILS — certificate length is verifier input format, untouched by algebraic extension; the certificate arithmetic is low-degree polynomial anyway.
Candidate 2: FAILS — constants are degree-0; the indicator of 1419 is a polynomial condition; specificity is preserved under extension, which is what algebrization needs.
Candidate 3: FAILS — arithmetized transition tables are the canonical algebrizing construction; the |x| + 2 step bound is preserved.
Verdict: **MISS — the argument algebrizes.** Details in the B.4.3 fill above.
B.4.1 Relativization: PASS (conditional) — oracle-break step named in the B.4.1 fill (polynomial-representation step inside ACC0-SAT, applied at B.3.2 Step 3).
B.4.2 Natural proofs: PASS — largeness given up, trade-off stated, fill above.

### PAPER 1 — FINAL VERDICT (Talitha, 2026-12-04)
- B.2.2: PASS (with the recorded sting: EutheosLanguage ∈ ACC0)
- B.3.4: MISS (no landing; Landing 2 disproved)
- B.4.1: PASS (conditional, step named)
- B.4.2: PASS (largeness given up)
- B.4.3: MISS (argument algebrizes)
- **Overall: MISS at B.3.4 (earliest fatal), also B.4.3. No Lean file earned. Move to Paper 2 (A) — which starts from this verdict, and from the sharper fact that EutheosLanguage is in ACC0: a separation target must be a language whose description grows with n.**
