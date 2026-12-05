# Paper 2 — A: Meta-complexity separation ingredient

Drafted 2026-12-04 on FIRE PAPER 2, expanded from the skeleton. Paper only, no Lean.
Starts from Paper 1's confirmed verdict: MISS at B.3.4 and B.4.3 — and from Paper 1's Checkpoint 1 sting: EutheosLanguage ∈ ACC0, proved on paper. Goal: find a meta-complexity ingredient for a separation, or record exactly where it misses.

---

## A.1 — What meta-complexity actually is

Meta-complexity is the complexity theory of complexity itself: problems whose instances are descriptions — truth tables, strings, circuits — and whose question is how complex the described object is.

The two canonical problems:

**MCSP (Minimum Circuit Size Problem).** Instance: the truth table of a Boolean function f on n inputs (a string of length N = 2^n), and a size bound s. Question: does f have a circuit of size ≤ s?

**MKTP / Kt (time-bounded Kolmogorov complexity).** Instance: a string x and a bound s. Question: is there a program of length ≤ s that outputs x within the stated time bound — i.e. is the time-bounded Kolmogorov complexity K^t(x) ≤ s?

Fixed facts, not hopes:

- MCSP ∈ NP: guess the circuit, evaluate it on all N inputs, compare. MKTP ∈ NP: guess the program, run it within the bound.
- Neither is known to be in P. Neither is known to be NP-complete. Both have resisted classification for decades — MCSP since the 1950s–60s in its Soviet-era form.
- Meta-complexity is where the natural-proofs barrier lives. A Razborov–Rudich natural property *is* a meta-complexity problem: a decidable property of truth tables. Paper 2 therefore does not "apply" the barrier from outside; it works on the barrier's home ground. That is its attraction and its danger.

What the modern literature actually delivers — connections, not separations:

- **Liu–Pass (2020).** One-way functions exist if and only if time-bounded Kolmogorov complexity (Kt) is mildly hard on average. Meta-complexity hardness, in its average-case form, is *equivalent* to cryptography — not merely related to it.
- **Kabanets–Cai (2000).** NP-hardness of MCSP under strong (P/poly-style) reductions would have unlikely consequences for the polynomial hierarchy. [Exact collapse level to be verified against the source before this paper circulates.]
- **Easiness gives lower bounds (a recurring theme: Kabanets–Cai; Allender and coauthors on random strings / KT).** If meta-complexity problems are *easy*, circuit lower bounds for large classes (EXP / NEXP against P/poly) follow. The field's lower bounds flow from easiness assumptions about meta-problems, aimed at classes above NP — not from hardness assumptions aimed at P vs NP. [Theme-level statement; individual theorems to be verified before circulation.]

That is the terrain. Paper 2 now has to make its two decisions: the target (A.2) and the ingredient (A.3).

## A.2 — The target: replace EutheosLanguage, or sit on top of it?

**Decision: REPLACE. Forced by Paper 1, not a preference.**

Paper 1, Checkpoint 1, exhibited an ACC0 circuit for the B3 verifier and hence for EutheosLanguage itself. EutheosLanguage is in ACC0 ⊆ P. No ingredient — meta-complexity or any other — can separate a language that is provably inside the class it is to be separated from. Any Paper 2 that keeps EutheosLanguage as the separation target inherits a false goal. (This is the same fact as the brute-force decider: 64 certificates × the |x|+2 verifier.)

What survives from Eutheos is the *idea*, and it is genuinely the meta-complexity idea: **1419 is a number with an exceptionally small arithmetic description.** The B3 package — sphenic factorization 3·11·43, divisor cube, σ(1419) = 2112, the 6-bit certificate — is a tiny description of its object. 1419 is the type specimen of compressibility in this programme. But a type specimen is not a target: 1419 is a constant, its description is constant-size, and constant-size descriptions cannot be hard.

The Paper 2 target must be a language whose instances are objects *with descriptions that grow*:

**Target language (paper definition).** EutheosDesc = { (x, 1^s) : K_arith(x) ≤ s }, where x encodes a nonnegative integer (or arithmetic object), 1^s is the bound in unary, and K_arith(x) is the length of the shortest B3-style arithmetic certificate for x — a factorization/divisor/σ package, in the format B3's verifier checks — that verifies against x.

- EutheosDesc ∈ NP: the certificate is the short description itself; B3-style verification is polynomial in the input size.
- 1419 enters as the canonical YES-instance at tiny s: K_arith(1419) is a handful of bits. It is the example that motivates the definition, not an instance the separation turns on.
- The separation question for Paper 2 is now well-posed in a way Paper 1's never was: **is EutheosDesc ∉ P?** If yes, since EutheosDesc ∈ NP, that is a separation — of this language, honestly named.

## A.3 — The ingredient

Paper 2 needs a theorem, or a mechanism, that would prove EutheosDesc ∉ P (or an equivalent meta-complexity hardness). The literature offers exactly three shapes of ingredient. Each is tested.

**Ingredient A-i — Assume meta-complexity hardness.**
Assume MCSP ∉ P (or MKTP ∉ P, or EutheosDesc ∉ P directly) and derive the separation.
Verdict on A-i: **circular.** Meta-complexity hardness for an NP problem *is* a separation-strength statement — for EutheosDesc itself it is literally the conclusion restated as a premise. An ingredient that assumes the verdict is not an ingredient. Paper 2 does not get to do this.

**Ingredient A-ii — The Liu–Pass equivalence.**
Kt hardness on average ⇔ one-way functions. Could cryptographic hardness be imported?
Verdict on A-ii: **wrong kind of hardness, twice over.** (1) It is average-case / distributional hardness; P vs NP separation needs worst-case hardness of a specific NP language. Average-case hardness of a meta-problem does not, by any known implication, yield a worst-case separation for EutheosDesc. (2) The equivalence relocates the assumption rather than removing it: "OWFs exist" is itself an assumption stronger than P ≠ NP in the usual ordering (it implies P ≠ NP, and is not known to follow from it). Importing it proves the separation only by assuming something at least as strong. That is a relocation of the problem, honestly recorded — and it is a genuinely interesting relocation, because it says the meta-complexity route's hardness is *exactly* cryptography's hardness. But Paper 2's gate asks for an ingredient, and an equivalence to an unproved stronger assumption is not one.

**Ingredient A-iii — Easiness gives lower bounds.**
The field's actual lower-bound engine: assume a meta-problem is *easy*, derive circuit lower bounds.
Verdict on A-iii: **lands on the wrong classes.** These arguments conclude lower bounds of the form EXP ⊄ P/poly or NEXP ⊄ P/poly — separations between large classes and non-uniform circuits. They do not conclude (NP language) ∉ P for a named language, and no known version of the argument descends to EutheosDesc. This is Paper 1's landing problem in mirror image: Paper 1's diagonal separated *some* language, not Eutheos; A-iii's lower bounds separate *some large class*, not our target. A miss at the landing, again — this time at the level of classes rather than languages.

**A.3 verdict: no ingredient in hand.** A-i is circular, A-ii relocates to a stronger unproved assumption in the wrong hardness regime, A-iii lands on the wrong classes. Paper 2 misses at A.3. The barrier checks in A.4 are still written, as with Paper 1 — they are what Paper 3 will build on.

## A.4 — Barrier checks, in writing

**Relativization.** Meta-complexity does not proceed by simulation-and-diagonal, so Baker–Gill–Solovay does not strike it in Paper 1's way. It strikes differently: relativize the description system — allow certificates/descriptions to query an oracle A — and both the problem and every hardness statement change meaning. K_arith^A is a different function from K_arith; an easiness or hardness fact about one says nothing about the other. Paper 2 names no step that is invariant under this change and no step that provably breaks. **Relativization: NOT PASSED — no named step either way; the route is oracle-sensitive in its definitions, which is worse than relativizing in its proof.**

**Natural proofs.** This is meta-complexity's home barrier, and Paper 2 must not pretend otherwise. A natural property is a meta-complexity problem; Razborov–Rudich says that if strong pseudorandom generators exist, no large constructive useful property separates. The meta-complexity route's honest answer, and the field's, is that it does not give up a leg — it *changes the subject*: instead of using a property to prove a lower bound, it studies the property-problem's own complexity and proves equivalences (A-ii) and easiness-implications (A-iii). That is real mathematics and it is why meta-complexity is a live field. But against Paper 2's gate — name the leg given up — the answer is: **none; the route declines the natural-proofs game rather than escaping it.** For a separation ingredient, declining is a miss. **Natural proofs: NOT PASSED as a separation route (recorded with respect: the barrier is not evaded, it is relocated into the object of study).**

**Algebrization.** Extend descriptions to algebraic descriptions: allow the certificate to be a low-degree polynomial / arithmetic circuit over a field, and ask for its size. That problem — arithmetic circuit minimization — is a *different* meta-problem, with different known behaviour (algebraic analogues of MCSP have their own hardness results and their own collapses). Nothing in A.3's three ingredients is stated in a form that survives the substitution, and Paper 2 names no step that provably breaks under it — the ingredients fail earlier (A.3) for independent reasons. **Algebrization: NOT PASSED — no named non-algebraic step; the algebraic variant of the target is a different problem, and Paper 2's ingredients do not transfer to it or break on it cleanly.**

## A.5 — Verdict line for Paper 2

**Paper 2 — MISS at A.3 (the ingredient), and at A.4 on all three barriers as a separation route.**

Meta-complexity is the best-posed of the four families — it is the only one whose target language (A.2) survives contact with Paper 1, because it is the only one built on descriptions that grow. Its failure is not posing but power: the known results are equivalences and easiness-implications. The ingredient either assumes the conclusion (A-i), assumes something stronger in the wrong regime (A-ii, Liu–Pass: exactly cryptography's hardness, average-case), or proves lower bounds for the wrong classes (A-iii). No Lean file is earned. Move to Paper 3 (D) — Proof complexity.

What Paper 2 banks for the programme, even in a miss:
1. The target correction: separation targets must have growing descriptions. EutheosDesc, not EutheosLanguage, is the well-posed descendant of the 1419 idea.
2. The Liu–Pass relocation, stated exactly: if this programme ever assumes meta-complexity hardness, it is assuming one-way functions. That price tag is now on the wall.
3. The mirror-landing warning for Paper 3: an argument that separates the wrong classes is a miss at the landing, same as an argument that separates the wrong language.
