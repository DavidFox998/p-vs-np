# PAPER 4 — C: Geometric Complexity Theory

P vs NP — Path B, Paper-first programme. Date: 2026-12-04. Status: Paper only, no Lean. Separation NOT proved. Target: EutheosDesc. Standing record: Paper 1 (B, Williams) MISS at B.3.4 and B.4.3. Paper 2 (A, Meta-complexity) MISS at A.3 and A.4. Paper 3 (D, Proof complexity) MISS at D.3 Step 2 and D.4. EutheosLanguage is in AC0, hence in P, and is retired as a separator. 1419 stays as type specimen of a small description, not the instance the separation turns on. σ(1419) = 2112. This paper must pass its gates in writing before it earns a Lean file.

Assembled 2026-12-04 from the drafted C.1–C.5 (uploaded PDF) into this single file. Fill-ins marked [TALITHA: fill] and answered in the checkpoint report appended at the end.

## Gate, written first

Paper 4 must pass a triple gate that killed Papers 1 to 3, plus the crypto-wall pattern:

- **Class landing:** Must land on NP vs P, not VP vs VNP, not EXP/NEXP vs P/poly.
- **Language landing:** Must land on EutheosDesc, or a family that reduces to EutheosDesc.
- **Crypto wall:** Must not quietly assume a statement stronger than P ≠ NP, for example one-way function existence, or a break of Diffie-Hellman / RSA-type crypto. Papers 2 and 3 both hit that wall. Paper 4 must name its cryptographic price tag up front, or show it has none.

## C.1 — The candidate

Idea (Mulmuley–Sohoni GCT): separate via obstructions, representation-theoretic objects that exist if a function is hard, and cannot exist if it is easy. In the original GCT programme, the target is VP vs VNP, algebraic analogues of P vs NP. VP is families of polynomials computable by polynomial-size arithmetic circuits. VNP is families whose coefficients are computable in VP, the algebraic analogue of NP. The permanent is VNP-complete. The determinant is in VP. GCT aims to prove permanent not in VP by exhibiting a representation-theoretic obstruction, a highest-weight vector that vanishes on the determinant orbit closure but not on the permanent orbit closure.

What GCT gives that Papers 1 to 3 did not: non-natural by design, since obstructions are defined by symmetries, not by large properties of random functions. A random function has no symmetries for an obstruction to act on. Non-relativizing by design, since the argument is algebraic-geometric, not combinatorial. An oracle does not have an orbit closure. Long-term, not a trick. GCT is a programme, not a lemma.

What Paper 4 must translate, step by step:

- **From permanent to EutheosDesc.** The permanent has a huge symmetry group. Does EutheosDesc have a symmetry group large enough to define obstructions? Paper 4 must exhibit it, or record that EutheosDesc is too combinatorial for GCT to grip it. Candidate symmetries: permutations of the arithmetic description, permutations of the 1419 bit positions, permutations of the divisor lattice. If the only symmetries are trivial, that is a legitimate miss at C.1.
- **From VP/VNP to P/NP.** Encode EutheosDesc membership as a polynomial family F(x,s). Show F in VNP iff (x, 1^s) in EutheosDesc, and show F not in VP would imply EutheosDesc not in P, or record that the implication fails. If the translation loses the class landing, Paper 4 misses at class landing, same as Paper 2 mirror miss.
- **From obstructions to a proof.** State what counts as exhibiting an obstruction: existence proof, explicit construction, polynomial-time verifiable. If obstructions exist but cannot be exhibited or verified in polynomial time, Paper 4 must say so.

## C.2 — The obstruction, defined on paper

Obstruction (draft): A representation-theoretic object O such that O vanishes on the orbit closure of every easy EutheosDesc description, that is every description of size at most s computable in P, and O does NOT vanish on the orbit closure of EutheosDesc itself, that is on the full family F(x,s). If such an O exists, then EutheosDesc cannot be easy, because if it were easy its orbit closure would be contained in the easy orbit closure, and O would vanish on it too. Contradiction.

Paper 4 must fill: What is the group acting? GL_n? A subgroup preserving the 1419 arithmetic? What is the orbit? The set of all polynomials obtained by applying group elements to F(x,s)? What is the closure? Zariski closure, Euclidean closure, pick one, justify it. What is the representation? Which highest-weight vector? What is its weight? If any of those cannot be written down, Paper 4 misses at C.2. Obstructions exist in general is not a definition.

[TALITHA: fill — group, orbit, closure, representation, vector → Checkpoint 1 in the report below.]

## C.3 — The landing step, on paper

Assume, for contradiction: Assumption (A): EutheosDesc in P.

- **Step 1, easy orbit closure contains EutheosDesc.** If EutheosDesc in P, then every F(x,s) is in VP, or in the Boolean-to-algebraic image of P. Its orbit closure is contained in the orbit closure of the easy class. Paper 4 must write that containment. It is not automatic.
- **Step 2, obstruction vanishes.** By definition of O, it vanishes on the easy orbit closure. By Step 1, it vanishes on EutheosDesc orbit closure.
- **Step 3, obstruction does not vanish.** By definition of O, it does NOT vanish on EutheosDesc orbit closure. Contradiction. Therefore Assumption (A) is false: EutheosDesc not in P.

Landing check for C.3: Class landing PASS only if the Boolean-to-algebraic translation preserves the P vs NP / VP vs VNP correspondence. If it proves VP not equal VNP but not P not equal NP, class landing MISS. Language landing PASS only if F(x,s) is EutheosDesc, not permanent. If Paper 4 proves an obstruction for permanent but never translates to EutheosDesc, language landing MISS.

[TALITHA: fill — containment, both landings → Checkpoint 2 in the report below.]

## C.4 — Barrier checks, in writing

**Relativization:** GCT is non-relativizing by design, orbit closures do not relativize. An oracle has no orbit. Paper 4 must name the oracle-break step: which step in C.3 breaks when an oracle is added? If the answer is the orbit closure itself has no oracle analogue, write that down and defend it.

**Natural proofs:** GCT escapes natural proofs by giving up largeness in the strongest way: obstructions are defined by symmetry, and a random function has no symmetry. Paper 4 must state the give-up: the obstruction family is not large, not constructive in the Razborov–Rudich sense, and not useful as a general test. It is useful only for this symmetric family.

**Algebrization:** This is the hardest barrier for Paper 4, because GCT is algebraic. Aaronson–Wigderson algebrization asks: does the argument survive when oracles are replaced by algebraic extensions? For GCT, the answer is delicate: the argument is about algebraic extensions. Paper 4 must address this head-on: does GCT algebrize in the sense that defeats it, or does it use algebrization as its method? Candidate 1: The group action is algebraic. Does that mean the argument algebrizes and fails, or does it mean the argument is the algebraic method and therefore passes? Candidate 2: The obstruction is a highest-weight vector. Is its existence provable with algebraic oracles, or does it require a non-algebraic input? If no candidate distinguishes uses algebra from algebrizes and fails, Paper 4 misses at algebrization.

**Crypto wall:** Paper 4 must state its cryptographic price tag, or show it has none. GCT does not, on its face, assume one-way functions. It does not use feasible interpolation. That is a point in its favour, it may be the first paper in the programme with no crypto wall. But Paper 4 must check: does exhibiting an obstruction require a cryptographic assumption? If yes, name it. If no, state no crypto assumption explicitly.

[TALITHA: fill — all four → Checkpoint 3 in the report below.]

## C.5 — Verdict gate for Paper 4

Paper 4 passes to Lean only if all are written:

- C.1: Symmetry group of EutheosDesc exhibited, Boolean-to-algebraic translation written, class correspondence proved or miss recorded.
- C.2: Obstruction defined, group, orbit, closure, representation, vector, all named.
- C.3: Landing proved, class landing and language landing both pass.
- C.4: Relativization oracle-break step named, natural-proofs give-up stated, algebrization distinction made, crypto price tag stated or none stated.

If any box is unchecked, Paper 4 closes: Paper 4, MISS at [section], [reason]. Programme complete: B, A, D, C all miss. No Lean file for separation.

---

## Talitha's checkpoint report — 2026-12-04

### CHECKPOINT 1 — C.1 + C.2 — Symmetry + obstruction definition

**Symmetry group: trivial.** Tested every candidate:
- *Permutations of the arithmetic description.* A B3-style description has positional structure — factor slots, derived values, the σ entry. Arbitrary permutations break verification. The permutations that survive are the ones respecting multiplication's commutativity: swapping two factor slots. For the type specimen that is the symmetric group on the factor list (3, 11, 43) — S_3, order 6.
- *Permutations of the divisor lattice.* The divisor lattice of 1419 is the Boolean lattice B_3 (the sphenic 3-cube of B3); its automorphism group is again S_3, permuting the three prime atoms. Same group, same size.
- *Permutations of the 1419 bit positions.* None survive: permuting bit positions changes codeVal, destroying the predicate. The bit set {0,1,3,7,8,10} has no nontrivial positional symmetry.
- *In general, for EutheosDesc:* each instance x has at most the finite permutation group of its own prime-factor list — a different finite group per instance, of size (number of distinct prime factors)!. There is no single algebraic group acting on a fixed space of instances, no growing GL_n, no orbit structure tying the family together. GCT grips the permanent because perm_n sits in a fixed polynomial space (degree-n forms in n² variables) with GL_{n²} acting and a large stabilizer. EutheosDesc has no ambient polynomial space, no algebraic group action, no stabilizer. The symmetry GCT needs does not exist here. Per the checkpoint's own rule, trivial symmetry is a miss at C.1, recorded, not a gap.

**Translation: MISS — fails at the correspondence step, twice.**
- (i) *No polynomial family with the right type.* GCT's F must be one polynomial (per size parameter) in a growing set of variables, living in a space a group acts on. EutheosDesc instances are discrete data — an integer and a unary bound. Any arithmetization (sum over descriptions of a product encoding the verifier) produces a family *parameterized by the instances themselves*, not a single polynomial whose variables are the instance; there is no fixed ambient space and no group action, so "orbit" and "orbit closure" have no referent. This is the same failure as the symmetry item, seen from the encoding side.
- (ii) *The class implication does not hold in the needed direction.* Even granting an arithmetized family by brute force: "F ∉ VP ⇒ EutheosDesc ∉ P" is not an available theorem. VP vs VNP is an algebraic analogue of P vs NP, not an equivalent of it; the known bridges are partial and one-directional (e.g. strong enough VP = VNP collapses would have Boolean consequences via counting arguments, but a VP lower bound for an arithmetized Boolean family does not yield the Boolean lower bound — the arithmetization of a Boolean decider is not unique, and VP-hardness of one arithmetization does not preclude a Boolean decider). The translation loses exactly what C.3 needs. Step that fails: the correspondence F ∈ VNP ⇔ membership can be forced by arithmetization, but F ∉ VP ⇒ EutheosDesc ∉ P cannot.

**Obstruction: MISS — no piece can be named.** Group: none (no algebraic group acts). Orbit: undefined (no action, no ambient space). Closure: Zariski closure is GCT's standard choice and is named here only as a convention — it is the closure of an orbit that does not exist. Representation: none (representations of a group that isn't there). Highest-weight vector and weight: none (highest weights are data of an algebraic group). Five pieces required; zero available. C.2 cannot be filled, and per C.5 that alone closes the paper.

**Verdict: MISS at C.1 + C.2.** Per instructions, Paper 4 stops here; Checkpoints 2 and 3 are reported below in their honest state — unreachable in substance, with the two genuine credits (natural proofs, crypto) recorded because the programme's ledger should keep them.

One further record, for the ledger: even on its home ground, GCT carries a named internal wall — occurrence obstructions are known to be insufficient for determinant-vs-permanent in certain regimes (Bürgisser–Ikenmeyer–Panova). Paper 4 does not reach that wall; it stops two rooms earlier, at the door: no symmetry.

### CHECKPOINT 2 — C.3 — Landing
- Step 1 containment: **MISS — cannot be written.** The containment "EutheosDesc orbit closure ⊆ easy orbit closure" quantifies over orbit closures that Checkpoint 1 showed do not exist for this target. The Boolean-to-algebraic translation does not preserve orbit closures because it does not produce orbits.
- Class landing: **MISS — lands on VP vs VNP.** GCT's native output, even when fully successful, is an algebraic separation (permanent ∉ VP). The draft's gate names VP vs VNP as a miss, and no bridge from a VP lower bound to EutheosDesc ∉ P is in hand (Checkpoint 1, translation (ii)).
- Language landing: **MISS — lands on permanent / generic.** The only family in the literature with the symmetry, the ambient space, and the obstruction theory is the permanent. Checkpoint 1's instruction forbids the rescue explicitly: do not switch targets to permanent to save it; permanent is not our language. Recorded as ordered.
- Verdict: **MISS at C.3** (moot — already closed at C.1 — but recorded in full so the landing ledger is complete: Paper 4 misses both landings in addition to the definition gate).

### CHECKPOINT 3 — C.4 — Barriers + crypto wall
- Relativization: **MISS (gate unmet).** The defense "orbit closure has no oracle analogue" can be stated and is, as far as it goes, defensible: the method is algebraic geometry, not simulation, and an oracle machine has no orbit closure to extend. But the gate requires naming the C.3 step that breaks under an oracle, and there is no C.3 argument — Checkpoint 1 closed the paper before an argument existed. A defense of a method that never ran does not fill the box. Recorded unmet, in the same form as Paper 3's relativization.
- Natural proofs: **PASS.** Give-up stated in its strongest form, as the draft requires: obstructions are defined by symmetry; a random function has no symmetry for an obstruction to act on; the obstruction family is not large, not constructive in the Razborov–Rudich sense, and not useful as a general test — useful only for the symmetric family it is built for. This is the one barrier GCT was designed to beat, and the design is sound. It beats it, here, for a family that does not exist — the credit is real and so is the mootness.
- Algebrization: **PASS — distinction made (moot, recorded).** Candidate 1 tested: the Aaronson–Wigderson test defeats arguments that *arithmetize oracle computations* — simulations dressed in algebra. GCT does not simulate any computation, oracle or otherwise; it proves non-containment of orbit closures inside algebraic geometry. There is no oracle in the argument to extend, so the test has no purchase: GCT *uses* algebra as its native method rather than algebrizing in the defeating sense. Candidate 2 tested: the highest-weight vector's existence is a purely algebraic statement requiring no non-algebraic input — which, under the Candidate 1 distinction, is a feature, not a failure: nothing in the argument pretends to be non-algebraic. Distinction made and defended. Moot for the same reason as natural proofs: it defends a method whose target-side objects (Checkpoint 1) do not exist.
- Crypto wall: **none.** Stated explicitly, as required: exhibiting a GCT obstruction assumes no one-way functions, uses no feasible interpolation, and implies no break of Diffie–Hellman / RSA-type cryptography. Paper 4 is the first paper in the programme with no cryptographic price tag. Its wall is not crypto; it is symmetry — the target has none.
- Verdict: **MISS as a gate** (relativization unmet; the two PASSes are genuine but defend an argument that Checkpoint 1 showed cannot be assembled).

### PAPER 4 — FINAL VERDICT (Talitha, 2026-12-04)
- C.1 + C.2: **MISS** (symmetry trivial — at most per-instance factor permutations, S_3 for the type specimen; translation fails at the correspondence step; obstruction undefined, zero of five pieces nameable)
- C.3: **MISS** (containment unwritable; class landing VP vs VNP; language landing permanent/generic — both named misses)
- C.4: **MISS as a gate** (natural proofs PASS, algebrization distinction PASS, crypto wall none — relativization unmet, and all of it moot after C.1)
- **Overall: MISS at C.1 — programme complete. B, A, D, C all miss. No separation proof. No Lean file for separation.**
