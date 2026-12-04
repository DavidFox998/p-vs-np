/-
================================================================
Towers/PvsNP/Eutheos_B3.lean — Path B, Unit B3 (FIRE B3,
David Fox, 2026-12-04)

EUTHEOS LANGUAGE, 1419 AT CENTER. Inside the repaired B1 model
(`Towers.PvsNP.ModelRepair_B1`), with SAT from B2
(`Towers.PvsNP.SAT_B2`) as the comparison language.

THE LANGUAGE. An input `x : BStr` is read as a binary number
`codeVal x` (the B1 fold). `x` is in `EutheosLanguage` iff that
number carries an arithmetic certificate `ArithCert` — a triple
of factors together with the isopsephia sum, the mod-143 tunnel
value, and the divisor-cube sum σ — that `verifyArith` accepts:

  * factorisation: p · q · r = n, with p, q, r pairwise coprime
    and p < q < r (the sphenic condition);
  * isopsephia: the certificate's letter sum is `n` and equals
    the εὐθέως letter sum 5 + 400 + 9 + 5 + 800 + 200;
  * tunnel: n % 143 = 132 (143 = 11 · 13);
  * sigma: the certificate's σ is the sum of the divisor cube
    of (3, 11, 43) and equals 2112 = 2113 − 1 (2113 is the gate
    prime).

The canonical certificate ⟨3, 11, 43, 1419, 132, 2112⟩ verifies
against n iff n = 1419, so membership is exactly
`codeVal x = 1419` (`mem_eutheos_iff`): membership genuinely
depends on the input — the 12-bit encoding of 1419 is in, the
encoding of 1420 (= 1419 + 1, the χρυσόν value) is out.

M35. §1 banks the M35 structure: the 35 brothers of
`Brothers1419` (popcount 6, residue 153 mod 211, minimum and
head 1419), and the fact that among the 35, exactly one —
1419 — passes the eutheos arithmetic test
(`only_1419_passes_among_brothers`, by kernel evaluation of
the filter). 1419 is sphenic: 1419 = 3 · 11 · 43, three
distinct pairwise-coprime factors; its divisor lattice is the
3-cube [1, 3, 11, 33, 43, 129, 473, 1419] whose middle layer
is the pairwise products [33, 129, 473], and σ(1419) = 2112.

THE NP GATE. `EutheosLanguage ∈ InNP_repaired`, via the
verifier `eutheosV` in the B1 model (the B2 `satV` pattern:
sweep, verdict, return; bound `p n = n + 12`). The verifier's
checker `echecker` reads the certificate's first six bits as
two binary factors (p in bits 0–1, q in bits 2–5), derives
r = (codeVal x) / (p · q), and kernel-verifies the whole
arithmetic package: p · q · r = codeVal x, the divisor-cube
sum σ = 2112, the isopsephia sum, and the tunnel value. The
canonical certificate string (bits of 3 then 11, length 6) is
therefore a polynomial — in fact constant — length
certificate, and the verifier's step count on `x` is
`|x| + 2`, inside the bound `|x| + 12`. The sphenic cube DOES
give a polynomial certificate bound at B3 Step 2: the
certificate is the factorisation itself, 6 bits, independent
of |x|.

DISTINCT FROM SAT. The 12-bit encoding of 1419 is in
`EutheosLanguage` but its SAT parse is `none` (its last bit
pair is the invalid pair), so it is not in `SATLanguage`:
the two languages differ (`eutheos_ne_sat`).

Axiom-Zero: classical trio only, zero sorry, no Cert_ axioms,
no placeholder Props, no native_decide. B3 is lemmas about
the eutheos language in the repaired model only — no
separation claim (that is B4, not started).
================================================================
-/

import Towers.PvsNP.ModelRepair_B1
import Towers.PvsNP.SAT_B2
import Mathlib.Data.Nat.Pairing

namespace TheoremaAureum.Towers.PvsNP.EutheosB3

open TheoremaAureum.Towers.PvsNP.ModelRepairB1
open TheoremaAureum.Towers.PvsNP.Complexity
open TheoremaAureum.Towers.PvsNP.SATB2

-- ================================================================
-- §1  The arithmetic of 1419: isopsephia, sphenic cube, tunnel, σ
-- ================================================================

/-- The isopsephia letter values of εὐθέως, in order:
    ε = 5, υ = 400, θ = 9, ε = 5, ω = 800, ς = 200. -/
def eLetters : List Nat := [5, 400, 9, 5, 800, 200]

/-- The isopsephia sum, as a fold (the Eutheos1419 derivation). -/
def eSum : Nat := eLetters.foldl (fun acc x => acc + x) 0

theorem esum_eq : eSum = 1419 := by decide

theorem isopsephia_expanded : 5 + 400 + 9 + 5 + 800 + 200 = 1419 := by
  decide

/-- The factorisation at the center: 1419 = 3 · 11 · 43. -/
theorem factor_1419 : 1419 = 3 * 11 * 43 := by decide

/-- Sphenic data: the three factors are pairwise coprime and
    strictly increasing — three distinct prime factors. -/
theorem sphenic_1419 :
    Nat.Coprime 3 11 ∧ Nat.Coprime 3 43 ∧ Nat.Coprime 11 43
      ∧ 3 < 11 ∧ 11 < 43 ∧ 1419 = 3 * 11 * 43 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The divisor cube of (p, q, r): all subset products, in the
    order ∅, {p}, {q}, {p·q}, {r}, {p·r}, {q·r}, {p·q·r}. -/
def cubeFrom (p q r : Nat) : List Nat :=
  [1, p, q, p * q, r, p * r, q * r, p * q * r]

/-- The divisor lattice of 1419 is the 3-cube on (3, 11, 43). -/
theorem divisor_cube_1419 :
    cubeFrom 3 11 43 = [1, 3, 11, 33, 43, 129, 473, 1419] := rfl

/-- The middle layer of the cube is the pairwise products. -/
theorem middle_layer :
    [3 * 11, 3 * 43, 11 * 43] = [33, 129, 473] := by decide

/-- Every entry of the cube divides 1419. -/
theorem cube_all_divide :
    (cubeFrom 3 11 43).all (fun d => 1419 % d == 0) = true := by
  decide

/-- σ(1419) = 2112, the sum of the divisor cube. -/
theorem sigma_1419 : (cubeFrom 3 11 43).sum = 2112 := by decide

/-- σ(1419) = 2113 − 1, one below the gate prime 2113. -/
theorem sigma_gate : (cubeFrom 3 11 43).sum = 2113 - 1 := by decide

/-- The tunnel: 1419 % 143 = 132, with 143 = 11 · 13. -/
theorem tunnel_1419 : 1419 % 143 = 132 ∧ 143 = 11 * 13 := by
  exact ⟨by decide, by decide⟩

-- ================================================================
-- §2  M35: the brothers, and 1419 the only pass of the test
-- ================================================================

/-- The 35 brothers of Brothers1419 (the M35 family). -/
def brothers35 : List Nat :=
  [1419, 1841, 2474, 4584, 5428, 5639, 6694, 9648, 9859, 10914,
   12813, 13024, 13446, 16611, 18088, 18510, 21042, 21253, 24629,
   25473, 25684, 29060, 33069, 34124, 35601, 39188, 40032, 41298,
   41509, 42564, 43408, 44041, 49738, 51848, 52481]

theorem brothers35_length : brothers35.length = 35 := by decide

theorem brothers35_nodup : brothers35.Nodup := by decide

/-- Every brother has residue 153 mod 211. -/
theorem brothers35_residue :
    brothers35.all (fun b => b % 211 == 153) = true := by decide

/-- Popcount by structural recursion on a fuel bound (20 bits
    cover every brother, all < 2^17): kernel-reducible, unlike
    the well-founded `Nat.bits`. -/
def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => (n % 2) + popcountAux fuel (n / 2)

/-- Every brother has popcount 6. -/
theorem brothers35_popcount :
    brothers35.all (fun b => popcountAux 20 b == 6) = true := by
  decide

/-- 1419 is the minimum and the head of the family. -/
theorem brothers35_min : brothers35.minimum? = some 1419 := by decide

theorem brothers35_head : brothers35.head? = some 1419 := rfl

theorem brothers35_mem_1419 : 1419 ∈ brothers35 := by decide

-- ================================================================
-- §3  Arithmetic certificates and the eutheos language
-- ================================================================

/-- An arithmetic certificate for a candidate value `n`:
    a factorisation triple (p, q, r), the isopsephia letter
    sum, the tunnel value, and σ. -/
structure ArithCert where
  p : Nat
  q : Nat
  r : Nat
  letterSum : Nat
  tunnel : Nat
  sigma : Nat
deriving DecidableEq, Repr

/-- Verify an arithmetic certificate against `n`: the
    factorisation multiplies to `n` sphenically (pairwise
    coprime, increasing), the letter sum is `n` and is the
    εὐθέως sum, the tunnel value is `n % 143 = 132`, and σ is
    the divisor-cube sum 2112 = 2113 − 1. Total and
    kernel-computable. -/
def verifyArith (n : Nat) (cert : ArithCert) : Bool :=
  decide (cert.p * cert.q * cert.r = n
    ∧ cert.letterSum = n
    ∧ cert.letterSum = eSum
    ∧ n % 143 = cert.tunnel
    ∧ cert.tunnel = 132
    ∧ cert.sigma = (cubeFrom 3 11 43).sum
    ∧ cert.sigma = 2112
    ∧ Nat.Coprime cert.p cert.q
    ∧ Nat.Coprime cert.p cert.r
    ∧ Nat.Coprime cert.q cert.r
    ∧ cert.p < cert.q
    ∧ cert.q < cert.r)

/-- The canonical certificate: (3, 11, 43), sum 1419,
    tunnel 132, σ 2112. -/
def canonicalCert : ArithCert := ⟨3, 11, 43, 1419, 132, 2112⟩

/-- The canonical certificate verifies against `n` iff
    `n = 1419`: the factorisation and the letter sum both
    pin `n` to the derived value. -/
theorem verify_canonical_iff {n : Nat} :
    verifyArith n canonicalCert = true ↔ n = 1419 := by
  unfold verifyArith canonicalCert
  constructor
  · intro h
    have h' := of_decide_eq_true h
    have hsum : eSum = 1419 := esum_eq
  -- first conjunct: 3 * 11 * 43 = n
    omega
  · intro h
    subst h
    decide

/-- **Parse.** The eutheos parse of `x`: the decoded value
    together with the canonical arithmetic certificate, when
    that certificate verifies against the decoded value;
    `none` otherwise. -/
def eparse (x : BStr) : Option (Nat × ArithCert) :=
  if verifyArith (codeVal x) canonicalCert then
    some (codeVal x, canonicalCert)
  else none

/-- **EutheosLanguage.** `x` is in the language iff some
    arithmetic certificate verifies against `codeVal x`.
    Membership is computed from the input. -/
def EutheosLanguage : Language :=
  {x | ∃ cert : ArithCert, verifyArith (codeVal x) cert = true}

/-- Any verifying certificate pins the value to 1419: its
    letter sum is both the value and the εὐθέως sum. -/
theorem verify_implies_eq {n : Nat} {cert : ArithCert}
    (h : verifyArith n cert = true) : n = 1419 := by
  have h' := of_decide_eq_true h
  have hsum : eSum = 1419 := esum_eq
  omega

/-- **Membership characterisation.** `x ∈ EutheosLanguage`
    iff `codeVal x = 1419`. -/
theorem mem_eutheos_iff {x : BStr} :
    x ∈ EutheosLanguage ↔ codeVal x = 1419 := by
  constructor
  · rintro ⟨cert, hcert⟩
    exact verify_implies_eq hcert
  · intro hx
    refine ⟨canonicalCert, ?_⟩
    rw [verify_canonical_iff]
    exact hx

/-- Membership is exactly the parse succeeding. -/
theorem mem_eutheos_iff_parse {x : BStr} :
    x ∈ EutheosLanguage ↔
      eparse x = some (codeVal x, canonicalCert) := by
  unfold eparse
  constructor
  · intro hx
    have hv : verifyArith (codeVal x) canonicalCert = true :=
      verify_canonical_iff.mpr (mem_eutheos_iff.mp hx)
    rw [if_pos hv]
  · intro hx
    by_cases hv : verifyArith (codeVal x) canonicalCert = true
    · exact mem_eutheos_iff.mpr (verify_canonical_iff.mp hv)
    · rw [if_neg hv] at hx
      exact (Option.noConfusion hx)

-- ================================================================
-- §4  1419 is the only brother passing the eutheos test
-- ================================================================

/-- The eutheos arithmetic test on a candidate value: the
    canonical certificate verifies against it. -/
def eutheosTest (n : Nat) : Bool := verifyArith n canonicalCert

/-- **M35 GATE.** Among the 35 brothers, exactly one passes
    the eutheos test: 1419. By kernel evaluation of the filter. -/
theorem only_1419_passes_among_brothers :
    brothers35.filter eutheosTest = [1419] := by decide

-- ================================================================
-- §5  Witnesses: the language is nontrivial and differs from SAT
-- ================================================================

/-- The positive witness: the 12-bit encoding of 1419
    (binary 010110001011, one leading zero). -/
def xGood : BStr :=
  [false, true, false, true, true, false, false, false, true,
   false, true, true]

/-- The negative witness: the 11-bit encoding of 1420
    (binary 10110001100) — 1420 = 1419 + 1, the χρυσόν
    (gold) isopsephia value in place of the exact εὐθέως
    value: a wrong-isopsephia witness. -/
def xBad : BStr :=
  [true, false, true, true, false, false, false, true, true,
   false, false]

theorem codeVal_xGood : codeVal xGood = 1419 := by decide

theorem codeVal_xBad : codeVal xBad = 1420 := by decide

theorem xGood_mem : xGood ∈ EutheosLanguage :=
  mem_eutheos_iff.mpr codeVal_xGood

theorem xBad_not_mem : xBad ∉ EutheosLanguage := by
  intro h
  have h' := mem_eutheos_iff.mp h
  rw [codeVal_xBad] at h'
  exact (by decide : (1420 : Nat) ≠ 1419) h'

/-- **B3 GATE — EutheosLanguage is nontrivial.** Both sides
    are inhabited, by kernel evaluation on both witnesses:
    membership genuinely depends on the input. -/
theorem eutheos_nontrivial :
    (∃ x, x ∈ EutheosLanguage) ∧ (∃ x, x ∉ EutheosLanguage) :=
  ⟨⟨xGood, xGood_mem⟩, ⟨xBad, xBad_not_mem⟩⟩

/-- The positive witness does not parse as a SAT formula:
    its last bit pair is (true, true), the invalid pair, so
    the B2 parser rejects the whole input. -/
theorem parse_xGood_none : SATB2.parse xGood = none := by decide

theorem xGood_notin_sat : xGood ∉ SATLanguage := by
  rintro ⟨f, hf, _a, _ha⟩
  rw [parse_xGood_none] at hf
  exact (Option.noConfusion hf)

/-- **B3 GATE — EutheosLanguage ≠ SATLanguage.** The witness
    `xGood` is in exactly one of them (kernel-evaluated on
    both sides). -/
theorem eutheos_ne_sat : EutheosLanguage ≠ SATLanguage := by
  intro h
  have h' : xGood ∈ SATLanguage := h ▸ xGood_mem
  exact xGood_notin_sat h'

-- ================================================================
-- §6  Code-value bound (for the certificate-length argument)
-- ================================================================

/-- The fold behind `codeVal`, with an arbitrary accumulator,
    stays below `(a + 1) · 2^|l|`. -/
theorem foldl_codeVal_bound :
    ∀ (l : BStr) (a : Nat),
      l.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) a
        < (a + 1) * 2 ^ l.length := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
      intro a
      have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
      have h1 := ih (2 * a + (if b then 1 else 0))
      have h2 : (2 * a + (if b then 1 else 0) + 1) * 2 ^ l.length
          ≤ (a + 1) * 2 ^ (l.length + 1) := by
        rw [pow_succ]
        have := Nat.mul_le_mul_right (2 ^ l.length)
          (show 2 * a + (if b then 1 else 0) + 1 ≤ 2 * (a + 1) by omega)
        calc (2 * a + (if b then 1 else 0) + 1) * 2 ^ l.length
            ≤ 2 * (a + 1) * 2 ^ l.length := this
          _ = (a + 1) * (2 ^ l.length * 2) := by ring
      simp only [List.foldl_cons, List.length_cons]
      exact lt_of_lt_of_le h1 h2

/-- `codeVal x < 2^|x|`. -/
theorem codeVal_lt_pow (x : BStr) : codeVal x < 2 ^ x.length := by
  have h := foldl_codeVal_bound x 0
  simp only [Nat.zero_add, Nat.one_mul] at h
  exact h

/-- Any eutheos input has length at least 11 (it must encode
    a value ≥ 1024 = 2^10). -/
theorem length_ge_of_mem {x : BStr} (hx : x ∈ EutheosLanguage) :
    11 ≤ x.length := by
  have hv : codeVal x = 1419 := mem_eutheos_iff.mp hx
  have hb := codeVal_lt_pow x
  by_contra h
  push_neg at h
  have hle : 2 ^ x.length ≤ 2 ^ 10 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

-- ================================================================
-- §7  The verifier's checker: arithmetic from certificate bits
-- ================================================================

/-- One certificate bit as a number, via the B2 assignment
    lookup (bits beyond the string are 0). -/
def bitAt (c : BStr) (i : Nat) : Nat := if nthOrFalse c i then 1 else 0

/-- The first factor, from certificate bits 0–1 (binary). -/
def certP (c : BStr) : Nat := 2 * bitAt c 0 + bitAt c 1

/-- The second factor, from certificate bits 2–5 (binary). -/
def certQ (c : BStr) : Nat :=
  8 * bitAt c 2 + 4 * bitAt c 3 + 2 * bitAt c 4 + bitAt c 5

/-- The canonical certificate string: bits of 3 (11) then
    bits of 11 (1011) — six bits total. -/
def canonicalCertBits : BStr := [true, true, true, false, true, true]

theorem certP_canonical : certP canonicalCertBits = 3 := by decide

theorem certQ_canonical : certQ canonicalCertBits = 11 := by decide

theorem canonicalCertBits_length : canonicalCertBits.length = 6 := rfl

/-- The checker: read the two factors (p, q) from the
    certificate, derive r = (codeVal x) / (p · q), and
    kernel-verify the full arithmetic package — the
    factorisation p · q · r = codeVal x with no remainder,
    the divisor-cube sum σ = 2112, the isopsephia sum, the
    tunnel value, and the sphenic conditions. -/
def echecker (x c : BStr) : Bool :=
  if certP c = 0 ∨ certQ c = 0 then false
  else
    let p := certP c
    let q := certQ c
    let r := codeVal x / (p * q)
    decide (p * q * r = codeVal x
      ∧ codeVal x % (p * q) = 0
      ∧ (cubeFrom p q r).sum = 2112
      ∧ codeVal x = eSum
      ∧ codeVal x % 143 = 132
      ∧ Nat.Coprime p q
      ∧ Nat.Coprime p r
      ∧ Nat.Coprime q r
      ∧ p < q
      ∧ q < r)

/-- A true checker verdict pins the input value to 1419,
    whatever the certificate was: the isopsephia conjunct
    is `codeVal x = eSum` and `eSum = 1419`. -/
theorem echecker_true_implies {x c : BStr}
    (h : echecker x c = true) : codeVal x = 1419 := by
  unfold echecker at h
  by_cases hpq : certP c = 0 ∨ certQ c = 0
  · rw [if_pos hpq] at h
    exact (Bool.false_ne_true h).elim
  · rw [if_neg hpq] at h
    have h' := of_decide_eq_true h
    have hsum : eSum = 1419 := esum_eq
    obtain ⟨_, _, _, h4, _⟩ := h'
    omega

/-- The checker accepts exactly the canonical factors
    against a genuine eutheos input. -/
theorem echecker_canonical_of {x c : BStr} (hx : codeVal x = 1419)
    (hp : certP c = 3) (hq : certQ c = 11) :
    echecker x c = true := by
  unfold echecker
  rw [hp, hq]
  rw [if_neg (by decide : ¬ ((3 : Nat) = 0 ∨ (11 : Nat) = 0))]
  rw [hx]
  decide

/-- Certificate bits survive the verifier's sweep prefix:
    `certPrefix cert n` agrees with `cert` at every index
    below `n` (the B2 `nthOrFalse_certPrefix`). -/
theorem bitAt_certPrefix {cert : BStr} {n i : Nat} (hi : i < n) :
    bitAt (certPrefix cert n) i = bitAt cert i := by
  unfold bitAt
  rw [nthOrFalse_certPrefix hi]

theorem certP_certPrefix {cert : BStr} {n : Nat} (hn : 2 ≤ n) :
    certP (certPrefix cert n) = certP cert := by
  unfold certP
  rw [bitAt_certPrefix (show 0 < n by omega),
    bitAt_certPrefix (show 1 < n by omega)]

theorem certQ_certPrefix {cert : BStr} {n : Nat} (hn : 6 ≤ n) :
    certQ (certPrefix cert n) = certQ cert := by
  unfold certQ
  rw [bitAt_certPrefix (show 2 < n by omega),
    bitAt_certPrefix (show 3 < n by omega),
    bitAt_certPrefix (show 4 < n by omega),
    bitAt_certPrefix (show 5 < n by omega)]

-- ================================================================
-- §8  The verifier `eutheosV` (the B2 `satV` pattern)
-- ================================================================

/-- The eutheos verifier table. State `q - 1 = Nat.pair tag
    payload`: tag 0 with payload `Nat.pair accX accC` is the
    sweep (blank cell: verdict); tags 1 and 2 are the
    verdict-carrying return state. Entries pack
    write + 4·move + 8·next as in B1. -/
def eutheosV : VTable := fun q s cs =>
  let t := (Nat.unpair (q - 1)).1
  let pl := (Nat.unpair (q - 1)).2
  if t = 1 ∨ t = 2 then s
  else if s = 0 then
    let aX := (Nat.unpair pl).1
    let aC := (Nat.unpair pl).2
    let v := if echecker (decodeX aX) (decodeC aC) then 2 else 1
    v + 4 + 8 * (Nat.pair v 0 + 1)
  else if s = 1 ∨ s = 2 then
    let aX := (Nat.unpair pl).1
    let aC := (Nat.unpair pl).2
    s + 4 + 8 * (Nat.pair 0 (Nat.pair (aX * 3 + s) (aC * 4 + (cs + 1))) + 1)
  else 0

theorem eutheosV_sweep {aX aC s cs : Nat} (hs : s = 1 ∨ s = 2) :
    eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) s cs
      = s + 4 + 8 * (Nat.pair 0
          (Nat.pair (aX * 3 + s) (aC * 4 + (cs + 1))) + 1) := by
  obtain rfl | rfl := hs <;> simp [eutheosV, Nat.unpair_pair]

theorem eutheosV_verdict {aX aC cs : Nat} :
    eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) 0 cs
      = (if echecker (decodeX aX) (decodeC aC) then 2 else 1) + 4
        + 8 * (Nat.pair
            (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1) := by
  simp [eutheosV, Nat.unpair_pair]

theorem eutheosV_return {v s cs : Nat} (hv : v = 1 ∨ v = 2) :
    eutheosV (Nat.pair v 0 + 1) s cs = s := by
  obtain rfl | rfl := hv <;> simp [eutheosV, Nat.unpair_pair]

theorem evStep_sweep {aX aC h : Nat} {tape : Nat → Nat} {cs : Nat}
    (hs : tape h = 1 ∨ tape h = 2) :
    vStep eutheosV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, h, tape⟩ cs
      = ⟨Nat.pair 0 (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1,
          h + 1, tape⟩ := by
  have hq : ¬ (Nat.pair 0 (Nat.pair aX aC) + 1 = 0) := by omega
  have he := eutheosV_sweep (aX := aX) (aC := aC) (s := tape h) (cs := cs) hs
  have e1 : (tape h + 4 + 8 * (Nat.pair 0
        (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1)) % 4
      = tape h := by
    omega
  have e2 : ((tape h + 4 + 8 * (Nat.pair 0
        (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1)) / 4) % 2
      = 1 := by
    omega
  have e3 : (tape h + 4 + 8 * (Nat.pair 0
        (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1)) / 8
      = Nat.pair 0 (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1 := by
    omega
  show (if Nat.pair 0 (Nat.pair aX aC) + 1 = 0
        then (⟨Nat.pair 0 (Nat.pair aX aC) + 1, h, tape⟩ : RCfg)
        else { q := eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs / 8,
               h := if (eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs
                      / 4) % 2 = 1 then h + 1 else h - 1,
               tape := Function.update tape h
                 (eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs % 4) })
      = ⟨Nat.pair 0 (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1,
          h + 1, tape⟩
  rw [if_neg hq, he, e3, e2, e1, if_pos rfl, Function.update_eq_self]

theorem evStep_verdict {aX aC h : Nat} {tape : Nat → Nat} {cs : Nat}
    (hs : tape h = 0) :
    vStep eutheosV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, h, tape⟩ cs
      = ⟨Nat.pair (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1,
          h + 1,
          Function.update tape h
            (if echecker (decodeX aX) (decodeC aC) then 2 else 1)⟩ := by
  have hq : ¬ (Nat.pair 0 (Nat.pair aX aC) + 1 = 0) := by omega
  have hv : (if echecker (decodeX aX) (decodeC aC) then (2 : Nat)
      else 1) = 1
      ∨ (if echecker (decodeX aX) (decodeC aC) then (2 : Nat)
        else 1) = 2 := by
    by_cases hc : echecker (decodeX aX) (decodeC aC) = true
    · exact Or.inr (if_pos hc)
    · exact Or.inl (if_neg hc)
  have he : eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs
      = (if echecker (decodeX aX) (decodeC aC) then 2 else 1) + 4
        + 8 * (Nat.pair
            (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1) := by
    rw [hs]
    exact eutheosV_verdict
  have e1 : ((if echecker (decodeX aX) (decodeC aC) then (2 : Nat) else 1) + 4
      + 8 * (Nat.pair
          (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1)) % 4
      = (if echecker (decodeX aX) (decodeC aC) then 2 else 1) := by
    omega
  have e2 : (((if echecker (decodeX aX) (decodeC aC) then (2 : Nat) else 1)
      + 4 + 8 * (Nat.pair
          (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1)) / 4) % 2
      = 1 := by
    omega
  have e3 : ((if echecker (decodeX aX) (decodeC aC) then (2 : Nat) else 1) + 4
      + 8 * (Nat.pair
          (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1)) / 8
      = Nat.pair (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1 := by
    omega
  show (if Nat.pair 0 (Nat.pair aX aC) + 1 = 0
        then (⟨Nat.pair 0 (Nat.pair aX aC) + 1, h, tape⟩ : RCfg)
        else { q := eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs / 8,
               h := if (eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs
                      / 4) % 2 = 1 then h + 1 else h - 1,
               tape := Function.update tape h
                 (eutheosV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs % 4) })
      = ⟨Nat.pair (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1,
          h + 1,
          Function.update tape h
            (if echecker (decodeX aX) (decodeC aC) then 2 else 1)⟩
  rw [if_neg hq, he, e3, e2, e1, if_pos rfl]

theorem evStep_return {v h : Nat} {tape : Nat → Nat} {cs : Nat}
    (hv : v = 1 ∨ v = 2) (hs : tape h = 0) :
    vStep eutheosV ⟨Nat.pair v 0 + 1, h, tape⟩ cs = ⟨0, h - 1, tape⟩ := by
  have hq : ¬ (Nat.pair v 0 + 1 = 0) := by omega
  have he : eutheosV (Nat.pair v 0 + 1) (tape h) cs = 0 := by
    rw [hs, eutheosV_return hv]
  have hup : Function.update tape h (0 : Nat) = tape := by
    have h2 := Function.update_eq_self h tape
    rw [hs] at h2
    exact h2
  show (if Nat.pair v 0 + 1 = 0
        then (⟨Nat.pair v 0 + 1, h, tape⟩ : RCfg)
        else { q := eutheosV (Nat.pair v 0 + 1) (tape h) cs / 8,
               h := if (eutheosV (Nat.pair v 0 + 1) (tape h) cs
                      / 4) % 2 = 1 then h + 1 else h - 1,
               tape := Function.update tape h
                 (eutheosV (Nat.pair v 0 + 1) (tape h) cs % 4) })
      = ⟨0, h - 1, tape⟩
  rw [if_neg hq, he, Nat.zero_div, Nat.zero_mod,
    if_neg (by decide : ¬ ((0 : Nat) = 1)), hup]

-- ================================================================
-- §9  The sweep simulation
-- ================================================================

/-- The sweep, by induction on the unswept suffix: from a sweep
    state whose accumulators decode to the already-swept prefix
    `pre`, running on the tape of `pre ++ xs` for `|xs| + 2`
    steps returns `echecker` of the whole input against the
    certificate prefix of the whole length. -/
theorem e_sweep_aux (cert : BStr) :
    ∀ (xs pre : BStr) (aX aC : Nat),
      decodeX aX = pre →
      decodeC aC = certPrefix cert pre.length →
      vrunFrom eutheosV cert
          ⟨Nat.pair 0 (Nat.pair aX aC) + 1, pre.length,
            inputCell (pre ++ xs)⟩
          (xs.length + 2)
        = some (echecker (pre ++ xs)
            (certPrefix cert (pre ++ xs).length)) := by
  intro xs
  induction xs with
  | nil =>
      intro pre aX aC hX hC
      have hv : (if echecker (decodeX aX) (decodeC aC) then (2 : Nat)
          else 1) = 1
          ∨ (if echecker (decodeX aX) (decodeC aC) then (2 : Nat)
            else 1) = 2 := by
        by_cases hc : echecker (decodeX aX) (decodeC aC) = true
        · exact Or.inr (if_pos hc)
        · exact Or.inl (if_neg hc)
      have htape : Function.update (inputCell pre) pre.length
            (if echecker (decodeX aX) (decodeC aC) then 2 else 1)
            (pre.length + 1) = 0 := by
        rw [Function.update_noteq (by omega : pre.length + 1 ≠ pre.length)]
        exact inputCell_of_le pre (by omega)
      have hval : ((if echecker (decodeX aX) (decodeC aC) then (2 : Nat)
            else 1) == 2) = echecker (decodeX aX) (decodeC aC) := by
        by_cases hc : echecker (decodeX aX) (decodeC aC) = true
        · rw [if_pos hc, hc]
          decide
        · have hc2 : echecker (decodeX aX) (decodeC aC) = false :=
            Bool.eq_false_iff.mpr (by
              intro hcc
              exact hc (by rw [hcc]))
          rw [if_neg hc, hc2]
          decide
      rw [List.append_nil]
      show (if Nat.pair 0 (Nat.pair aX aC) + 1 = 0
            then some ((inputCell pre pre.length) == 2)
            else vrunFrom eutheosV cert
              (vStep eutheosV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, pre.length,
                inputCell pre⟩ (inputCell cert pre.length)) 1)
          = some (echecker pre (certPrefix cert pre.length))
      rw [if_neg (by omega), evStep_verdict (inputCell_length pre)]
      show (if Nat.pair
              (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1 = 0
            then some ((Function.update (inputCell pre) pre.length
                (if echecker (decodeX aX) (decodeC aC) then 2 else 1))
                (pre.length + 1) == 2)
            else vrunFrom eutheosV cert
              (vStep eutheosV ⟨Nat.pair
                  (if echecker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1,
                pre.length + 1,
                Function.update (inputCell pre) pre.length
                  (if echecker (decodeX aX) (decodeC aC) then 2 else 1)⟩
                (inputCell cert (pre.length + 1))) 0)
          = some (echecker pre (certPrefix cert pre.length))
      rw [if_neg (by omega), evStep_return hv htape]
      show some ((Function.update (inputCell pre) pre.length
            (if echecker (decodeX aX) (decodeC aC) then 2 else 1))
            ((pre.length + 1) - 1) == 2)
          = some (echecker pre (certPrefix cert pre.length))
      rw [Nat.add_sub_cancel, Function.update_same, hval, hX, hC]
  | cons b xs ih =>
      intro pre aX aC hX hC
      have hs : inputCell (pre ++ b :: xs) pre.length = 1
          ∨ inputCell (pre ++ b :: xs) pre.length = 2 := by
        rw [inputCell_append_zero]
        cases b <;> simp [inputCell]
      have hX' : decodeX (aX * 3 + inputCell (pre ++ b :: xs) pre.length)
          = pre ++ [b] := by
        have hbit : (inputCell (pre ++ b :: xs) pre.length == 2) = b := by
          rw [inputCell_append_zero]
          cases b <;> simp [inputCell]
        rw [decodeX_step hs, hX, hbit]
      have hC' : decodeC (aC * 4 + (inputCell cert pre.length + 1))
          = certPrefix cert (pre ++ [b]).length := by
        have hstep : decodeC (aC * 4 + (inputCell cert pre.length + 1))
            = decodeC aC ++ [inputCell cert pre.length + 1 == 3] :=
          decodeC_step (by
            have hle := inputCell_le cert pre.length
            omega)
        have hbit2 : (inputCell cert pre.length + 1 == 3)
            = (inputCell cert pre.length == 2) := by
          have hle := inputCell_le cert pre.length
          have hcases : inputCell cert pre.length = 0
              ∨ inputCell cert pre.length = 1
              ∨ inputCell cert pre.length = 2 := by omega
          rcases hcases with h0 | h0 | h0 <;> rw [h0] <;> decide
        have hlen : (pre ++ [b]).length = pre.length + 1 := by simp
        rw [hstep, hC, hlen]
        unfold certPrefix
        rw [List.range_succ, List.map_append, List.map_cons,
          List.map_nil, hbit2]
      have happ : (pre ++ [b]) ++ xs = pre ++ b :: xs := by
        simp [List.append_assoc]
      have hlen2 : (pre ++ [b]).length = pre.length + 1 := by simp
      show (if Nat.pair 0 (Nat.pair aX aC) + 1 = 0
            then some ((inputCell (pre ++ b :: xs) pre.length) == 2)
            else vrunFrom eutheosV cert
              (vStep eutheosV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, pre.length,
                inputCell (pre ++ b :: xs)⟩ (inputCell cert pre.length))
              (xs.length + 2))
          = some (echecker (pre ++ b :: xs)
              (certPrefix cert (pre ++ b :: xs).length))
      rw [if_neg (by omega), evStep_sweep hs, ← happ, ← hlen2]
      rw [← happ] at hX'
      exact ih (pre ++ [b]) _ _ hX' hC'

/-- Top level: the verifier on input `x` with certificate
    `cert` returns `echecker x (certPrefix cert |x|)` in
    `|x| + 2` steps. -/
theorem vrun_eutheosV (x cert : BStr) :
    vrun eutheosV x cert (x.length + 2)
      = some (echecker x (certPrefix cert x.length)) := by
  have h := e_sweep_aux cert x [] 0 0 decodeX_zero (by
    simp [decodeC_zero, certPrefix])
  exact h

-- ================================================================
-- §10  The B3 gate: EutheosLanguage is in repaired NP
-- ================================================================

/-- **B3 GATE — `InNP_repaired EutheosLanguage`.** The
    verifier is `eutheosV`; the bound is `p n = n + 12`.
    Forward: the canonical 6-bit certificate string (the
    factorisation 3, 11 in binary) makes the verifier accept
    in `|x| + 2` steps — its bits survive the sweep prefix
    because a eutheos input has length ≥ 11 > 6 — and its
    length 6 is ≤ `|x| + 12`. Backward: a certificate the
    verifier accepts makes `echecker` true, which pins
    `codeVal x = 1419`, i.e. membership. The certificate
    bound is polynomial — constant, in fact: the sphenic
    hypothesis holds at Step 2. -/
theorem eutheos_in_NP : InNP_repaired EutheosLanguage := by
  refine ⟨eutheosV, fun n => n + 12, ⟨12, 1, fun n => by simp; omega⟩,
    fun x => ?_⟩
  constructor
  · intro hx
    have hv : codeVal x = 1419 := mem_eutheos_iff.mp hx
    have hlen : 11 ≤ x.length := length_ge_of_mem hx
    refine ⟨canonicalCertBits, by
      show canonicalCertBits.length ≤ x.length + 12
      rw [canonicalCertBits_length]; omega, ?_⟩
    have hrun := vrun_eutheosV x canonicalCertBits
    have hmono : vrunFrom eutheosV canonicalCertBits (initCfg x)
        (x.length + 12)
        = some (echecker x (certPrefix canonicalCertBits x.length)) :=
      vrunFrom_mono (x.length + 2) (initCfg x) hrun (x.length + 12)
        (by omega)
    show vrunFrom eutheosV canonicalCertBits (initCfg x)
        (x.length + 12) = some true
    rw [hmono]
    congr 1
    exact echecker_canonical_of hv
      (by rw [certP_certPrefix (by omega : 2 ≤ x.length),
        certP_canonical])
      (by rw [certQ_certPrefix (by omega : 6 ≤ x.length),
        certQ_canonical])
  · rintro ⟨cert, _hlen, hv⟩
    have hrun := vrun_eutheosV x cert
    have hmono : vrunFrom eutheosV cert (initCfg x) (x.length + 12)
        = some (echecker x (certPrefix cert x.length)) :=
      vrunFrom_mono (x.length + 2) (initCfg x) hrun (x.length + 12)
        (by omega)
    have hv' : vrunFrom eutheosV cert (initCfg x) (x.length + 12)
        = some true := hv
    rw [hmono] at hv'
    have hchk : echecker x (certPrefix cert x.length) = true :=
      Option.some.inj hv'
    exact mem_eutheos_iff.mpr (echecker_true_implies hchk)

end TheoremaAureum.Towers.PvsNP.EutheosB3
