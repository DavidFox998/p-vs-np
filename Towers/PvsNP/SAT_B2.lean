/-
================================================================
Towers/PvsNP/SAT_B2.lean — Path B, Unit B2 (FIRE B2,
David Fox, 2026-12-04)

A REAL SAT. The old tree's SATLanguage was input-independent —
membership did not depend on the input at all (the Axiom-Zero
pass finding). This file rebuilds SAT on the repaired B1 model
(`Towers.PvsNP.ModelRepair_B1`) so that membership is computed
from the input by kernel-reducible functions:

  * A total parser `parse : BStr → Option Formula` for a concrete
    bit-pair encoding of CNF formulas (grammar below). No
    partiality, no sorry: malformed inputs parse to `none`.
  * A total evaluator `evalFormula`. `SATLanguage` is the set of
    inputs that parse to a satisfiable formula — membership
    depends on the input, and both sides are inhabited
    (`SAT_nontrivial`): a concrete satisfiable input is in, a
    concrete unsatisfiable input (the encoding of (v₀) ∧ (¬v₀))
    is out, both by kernel computation.
  * `SAT_in_NP : InNP_repaired SATLanguage`, proved via an
    explicit verifier table `satV` in the B1 model whose step
    count on input `x` is `|x| + 3` (bound `p n = n + 3`).

THE ENCODING. The input is grouped in bit pairs:
(false,false) = SEP, (false,true) = data bit 0, (true,false) =
data bit 1, (true,true) = invalid. Odd length is invalid.
Grammar over the symbol stream: a formula is one or more clauses
separated by single SEPs (the empty input is the empty CNF);
a clause is one or more literals; a literal is a polarity data
bit (0 = negative, 1 = positive) followed by a variable index
written as that many data-0 bits terminated by one data-1 bit.
`parse` additionally validates that every variable is `< |x|`,
so the certificate bound in the NP proof is by construction.

THE VERIFIER `satV` (B1 model: one right-moving head, certificate
read at the head position). State `q - 1` is a Nat.pair of a
phase tag and a payload.
  * Sweep phase (tag 0, payload = pair accX accC): at each input
    cell (symbol 1 or 2) the cell is written back unchanged, the
    head moves right, and the accumulators update
    accX := accX * 3 + s (the input, base 3) and
    accC := accC * 4 + (cs + 1) (the certificate symbols, base 4).
  * Verdict phase (tag 0 at a blank cell): the accumulators are
    decoded (`decodeX`/`decodeC`, base-3/base-4 digit reversal)
    and `checker` is evaluated by the kernel; the verdict digit
    (2 = accept, 1 = reject) is written at the blank cell, the
    head moves right, and the machine enters the verdict state
    (tag = verdict digit).
  * Return phase (tag 1 or 2): one step back left into state 0,
    so the halt check reads the verdict cell.
  Total steps on input `x`: |x| sweep + 1 verdict + 1 return,
  then the halt check — `vrun satV x cert (|x| + 2)` already
  returns the verdict; the NP bound uses |x| + 3 by monotonicity.
  (Two phases would not suffice: in the B1 step, move-bit 0
  moves the head LEFT, so a verdict written at the end cell is
  only read after stepping back onto it.)

DEVIATIONS FROM THE FIRE TEXT, recorded: the pairing function
is Mathlib's `Nat.pair`/`Nat.unpair` (the tree has no `mkpair`);
the unsatisfiable witness's final bit pair is (true,false) =
data-1, terminating variable 0 of the second clause — the
brief's own symbol gloss ("…, data0, data1") — since the literal
bit list as printed ends in a data-0 bit, which would leave the
last literal unterminated and parse to `none`.

Axiom-Zero: classical trio only, zero sorry, no Cert_ axioms,
no placeholder Props. B2 is lemmas about SAT in the repaired
model only — no separation claim (that is B4, not started).
================================================================
-/

import Towers.PvsNP.ModelRepair_B1
import Mathlib.Data.Nat.Pairing

namespace TheoremaAureum.Towers.PvsNP.SATB2

open TheoremaAureum.Towers.PvsNP.ModelRepairB1
open TheoremaAureum.Towers.PvsNP.Complexity

-- ================================================================
-- §1  Formulas and evaluation
-- ================================================================

/-- A literal: (variable index, polarity). `true` = positive. -/
abbrev Literal := Nat × Bool

/-- A clause: a list of literals (read disjunctively). -/
abbrev Clause := List Literal

/-- A CNF formula: a list of clauses (read conjunctively). -/
abbrev Formula := List Clause

/-- Assignment lookup: variables beyond the list are `false`. -/
def nthOrFalse (a : List Bool) (v : Nat) : Bool :=
  (a[v]?).getD false

/-- Evaluate one literal under an assignment. -/
def evalLit (l : Literal) (a : List Bool) : Bool :=
  if l.2 then nthOrFalse a l.1 else !(nthOrFalse a l.1)

/-- Evaluate a clause: true iff some literal is true. -/
def evalClause (c : Clause) (a : List Bool) : Bool :=
  c.any (fun l => evalLit l a)

/-- Evaluate a formula: true iff every clause is true. -/
def evalFormula (f : Formula) (a : List Bool) : Bool :=
  f.all (fun c => evalClause c a)

theorem evalLit_congr {a a' : List Bool} {l : Literal}
    (h : nthOrFalse a l.1 = nthOrFalse a' l.1) :
    evalLit l a = evalLit l a' := by
  unfold evalLit
  rw [h]

theorem evalClause_congr {c : Clause} {a a' : List Bool}
    (h : ∀ l ∈ c, nthOrFalse a l.1 = nthOrFalse a' l.1) :
    evalClause c a = evalClause c a' := by
  unfold evalClause
  induction c with
  | nil => rfl
  | cons l c ih =>
      simp only [List.any_cons]
      rw [evalLit_congr (h l (List.mem_cons_self l c)),
        ih (fun l' hl' => h l' (List.mem_cons_of_mem l hl'))]

/-- Evaluation depends only on the assignment's values at the
    formula's variables. -/
theorem evalFormula_congr {f : Formula} {a a' : List Bool}
    (h : ∀ c ∈ f, ∀ l ∈ c, nthOrFalse a l.1 = nthOrFalse a' l.1) :
    evalFormula f a = evalFormula f a' := by
  unfold evalFormula
  induction f with
  | nil => rfl
  | cons c f ih =>
      simp only [List.all_cons]
      rw [evalClause_congr (h c (List.mem_cons_self c f)),
        ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))]

-- ================================================================
-- §2  The parser (total, kernel-computable)
-- ================================================================

/-- Bit-pair to symbol: 0 = SEP, 1 = data bit 0, 2 = data bit 1,
    none = the invalid pair (true, true). -/
def toSym (b1 b2 : Bool) : Option Nat :=
  match b1, b2 with
  | false, false => some 0
  | false, true => some 1
  | true, false => some 2
  | true, true => none

/-- Group the input into symbols; odd length or an invalid pair
    makes the whole input invalid. -/
def toSyms : BStr → Option (List Nat)
  | [] => some []
  | _ :: [] => none
  | b1 :: b2 :: rest =>
      match toSym b1 b2, toSyms rest with
      | some s, some ss => some (s :: ss)
      | _, _ => none

/-- Parser state: completed clauses (reversed order), the current
    clause's literals (reversed), and the literal in progress:
    `none` = the next data bit is a polarity; `some (pol, z)` =
    counting variable zeros for a literal of polarity `pol`. -/
structure PState where
  done : Formula
  cur : Clause
  lit : Option (Bool × Nat)

/-- One parser step on a symbol. `none` = malformed stream. -/
def pstep (st : PState) (s : Nat) : Option PState :=
  match s with
  | 0 =>
      match st.lit, st.cur with
      | none, _ :: _ =>
          some { st with done := st.cur.reverse :: st.done, cur := [] }
      | _, _ => none
  | 1 =>
      match st.lit with
      | none => some { st with lit := some (false, 0) }
      | some (pol, z) => some { st with lit := some (pol, z + 1) }
  | 2 =>
      match st.lit with
      | none => some { st with lit := some (true, 0) }
      | some (pol, z) =>
          some { st with cur := (z, pol) :: st.cur, lit := none }
  | _ => none

/-- End of stream: accept iff no literal is in progress and the
    current clause is either the only content (or the input was
    empty). A trailing SEP leaves an empty current clause with
    nonempty `done`, which is rejected. -/
def finishP (st : PState) : Option Formula :=
  match st.lit, st.cur, st.done with
  | none, [], [] => some []
  | none, _ :: _, _ => some ((st.cur.reverse :: st.done).reverse)
  | _, _, _ => none

/-- Fold the symbol stream through the parser state machine. -/
def parseSyms (ss : List Nat) : Option Formula :=
  (ss.foldl (fun st s => st.bind (fun st => pstep st s))
    (some ⟨[], [], none⟩)).bind finishP

/-- Validation: every variable in the formula is `< bound`. -/
def varsOk (bound : Nat) (f : Formula) : Bool :=
  f.all (fun c => c.all (fun l => decide (l.1 < bound)))

/-- Parse an input string into a formula, with the variable
    bound validated against the input length. -/
def parse (x : BStr) : Option Formula :=
  match toSyms x with
  | none => none
  | some ss =>
      match parseSyms ss with
      | none => none
      | some f => if varsOk x.length f then some f else none

/-- The validation pass does its job: in a parsed formula, every
    variable is below the input length. -/
theorem parse_vars_bounded {x : BStr} {f : Formula}
    (h : parse x = some f) :
    ∀ c ∈ f, ∀ l ∈ c, l.1 < x.length := by
  cases h1 : toSyms x with
  | none =>
      have e : parse x = none := by simp [parse, h1]
      rw [e] at h
      exact (Option.noConfusion h)
  | some ss =>
      cases h2 : parseSyms ss with
      | none =>
          have e : parse x = none := by simp [parse, h1, h2]
          rw [e] at h
          exact (Option.noConfusion h)
      | some f' =>
          have e : parse x
              = if varsOk x.length f' then some f' else none := by
            simp [parse, h1, h2]
          rw [e] at h
          by_cases hv : varsOk x.length f' = true
          · rw [if_pos hv] at h
            have hff : f' = f := Option.some.inj h
            subst hff
            intro c hc l hl
            have hc' := List.all_eq_true.mp hv c hc
            have hl' := List.all_eq_true.mp hc' l hl
            exact of_decide_eq_true hl'
          · rw [if_neg hv] at h
            exact (Option.noConfusion h)

-- ================================================================
-- §3  The checker and SATLanguage
-- ================================================================

/-- The certificate checker: parse the input, evaluate the
    formula on the certificate as the assignment. -/
def checker (x cert : BStr) : Bool :=
  match parse x with
  | some f => evalFormula f cert
  | none => false

theorem checker_true_iff {x cert : BStr} :
    checker x cert = true ↔
      ∃ f, parse x = some f ∧ evalFormula f cert = true := by
  unfold checker
  cases _h : parse x with
  | none => simp
  | some f =>
      constructor
      · intro h'
        exact ⟨f, rfl, h'⟩
      · rintro ⟨g, hg, hgc⟩
        have hfg : f = g := Option.some.inj hg
        rw [← hfg] at hgc
        exact hgc

/-- **SATLanguage, rebuilt.** An input is in the language iff it
    parses to a formula that some assignment satisfies. Membership
    is computed from the input — this is not the old
    input-independent SAT. -/
def SATLanguage : Language :=
  {x | ∃ f, parse x = some f ∧ ∃ a, evalFormula f a = true}

-- ================================================================
-- §4  Decoding the sweep accumulators
-- ================================================================

/-- Decode a base-3 accumulator back into an input string:
    digits are 1 = false, 2 = true. -/
def decodeX (n : Nat) : List Bool :=
  (Nat.digits 3 n).reverse.map (fun d => d == 2)

/-- Decode a base-4 accumulator back into a certificate string:
    digits are (certificate symbol + 1); the bit is digit = 3. -/
def decodeC (n : Nat) : List Bool :=
  (Nat.digits 4 n).reverse.map (fun d => d == 3)

theorem decodeX_step {a d : Nat} (hd : d = 1 ∨ d = 2) :
    decodeX (a * 3 + d) = decodeX a ++ [d == 2] := by
  have hdig : Nat.digits 3 (a * 3 + d) = d :: Nat.digits 3 a := by
    have hcomm : a * 3 + d = d + 3 * a := by ring
    rw [hcomm]
    refine Nat.digits_add 3 (by norm_num) d a ?_ ?_
    · rcases hd with rfl | rfl <;> norm_num
    · rcases hd with rfl | rfl <;> exact Or.inl (by norm_num)
  unfold decodeX
  rw [hdig, List.reverse_cons, List.map_append, List.map_cons,
    List.map_nil]

theorem decodeC_step {a d : Nat} (hd : d = 1 ∨ d = 2 ∨ d = 3) :
    decodeC (a * 4 + d) = decodeC a ++ [d == 3] := by
  have hdig : Nat.digits 4 (a * 4 + d) = d :: Nat.digits 4 a := by
    have hcomm : a * 4 + d = d + 4 * a := by ring
    rw [hcomm]
    refine Nat.digits_add 4 (by norm_num) d a ?_ ?_
    · rcases hd with rfl | rfl | rfl <;> norm_num
    · rcases hd with rfl | rfl | rfl <;> exact Or.inl (by norm_num)
  unfold decodeC
  rw [hdig, List.reverse_cons, List.map_append, List.map_cons,
    List.map_nil]

theorem decodeX_zero : decodeX 0 = [] := by
  simp [decodeX, Nat.digits_zero]

theorem decodeC_zero : decodeC 0 = [] := by
  simp [decodeC, Nat.digits_zero]

-- ================================================================
-- §5  Input-cell facts and the certificate prefix
-- ================================================================

theorem inputCell_le (x : BStr) (i : Nat) : inputCell x i ≤ 2 := by
  unfold inputCell
  cases x[i]? with
  | none => simp
  | some b => cases b <;> simp

theorem inputCell_length (x : BStr) : inputCell x x.length = 0 := by
  unfold inputCell
  rw [List.getElem?_length]

theorem inputCell_of_le (x : BStr) {i : Nat} (h : x.length ≤ i) :
    inputCell x i = 0 := by
  unfold inputCell
  rw [List.getElem?_eq_none_iff.mpr h]

theorem inputCell_append (x y : BStr) (i : Nat) :
    inputCell (x ++ y) (x.length + i) = inputCell y i := by
  have h : (x ++ y)[x.length + i]? = y[i]? := by
    rw [List.getElem?_append]
    simp
  unfold inputCell
  rw [h]

theorem inputCell_append_zero (x y : BStr) :
    inputCell (x ++ y) x.length = inputCell y 0 := by
  have h := inputCell_append x y 0
  rwa [Nat.add_zero] at h

/-- The first `n` certificate bits as the verifier's sweep sees
    them: bit `i` is what the certificate head reads at cell `i`. -/
def certPrefix (cert : BStr) (n : Nat) : List Bool :=
  (List.range n).map (fun i => inputCell cert i == 2)

theorem nthOrFalse_certPrefix {cert : BStr} {n v : Nat}
    (hv : v < n) :
    nthOrFalse (certPrefix cert n) v = nthOrFalse cert v := by
  unfold nthOrFalse certPrefix
  rw [List.getElem?_map, List.getElem?_range hv]
  cases h : cert[v]? with
  | none => simp [inputCell, h]
  | some b => cases b <;> simp [inputCell, h]

theorem nthOrFalse_take {a : List Bool} {n v : Nat} (hv : v < n) :
    nthOrFalse (a.take n) v = nthOrFalse a v := by
  unfold nthOrFalse
  rw [List.getElem?_take, if_pos hv]

-- ================================================================
-- §6  The verifier `satV`
-- ================================================================

/-- More fuel never changes a halted verifier result. -/
theorem vrunFrom_mono {V : VTable} {cert : BStr} {b : Bool} :
    ∀ (f : Nat) (c : RCfg), vrunFrom V cert c f = some b →
    ∀ (f' : Nat), f ≤ f' → vrunFrom V cert c f' = some b := by
  intro f
  induction f with
  | zero =>
      intro c h f' _
      have h0 : (if c.q = 0 then some (c.tape c.h == 2)
                 else none) = some b := h
      cases f' with
      | zero => exact h
      | succ f'' =>
          have h1 : (if c.q = 0 then some (c.tape c.h == 2)
                     else vrunFrom V cert
                       (vStep V c (inputCell cert c.h)) f'') = some b := by
            by_cases hq : c.q = 0
            · rw [if_pos hq] at h0 ⊢
              exact h0
            · rw [if_neg hq] at h0
              simp at h0
          exact h1
  | succ f ih =>
      intro c h f' hf'
      have h0 : (if c.q = 0 then some (c.tape c.h == 2)
                 else vrunFrom V cert
                   (vStep V c (inputCell cert c.h)) f) = some b := h
      cases f' with
      | zero => omega
      | succ f'' =>
          have h1 : (if c.q = 0 then some (c.tape c.h == 2)
                     else vrunFrom V cert
                       (vStep V c (inputCell cert c.h)) f'') = some b := by
            by_cases hq : c.q = 0
            · rw [if_pos hq] at h0 ⊢
              exact h0
            · rw [if_neg hq] at h0 ⊢
              exact ih (vStep V c (inputCell cert c.h)) h0 f'' (by omega)
          exact h1

/-- The SAT verifier table. State `q - 1 = Nat.pair tag payload`:
    tag 0 with payload `Nat.pair accX accC` is the sweep (blank
    cell: verdict); tags 1 and 2 are the verdict-carrying return
    state. Entries pack write + 4·move + 8·next as in B1. -/
def satV : VTable := fun q s cs =>
  let t := (Nat.unpair (q - 1)).1
  let pl := (Nat.unpair (q - 1)).2
  if t = 1 ∨ t = 2 then s
  else if s = 0 then
    let aX := (Nat.unpair pl).1
    let aC := (Nat.unpair pl).2
    let v := if checker (decodeX aX) (decodeC aC) then 2 else 1
    v + 4 + 8 * (Nat.pair v 0 + 1)
  else if s = 1 ∨ s = 2 then
    let aX := (Nat.unpair pl).1
    let aC := (Nat.unpair pl).2
    s + 4 + 8 * (Nat.pair 0 (Nat.pair (aX * 3 + s) (aC * 4 + (cs + 1))) + 1)
  else 0

theorem satV_sweep {aX aC s cs : Nat} (hs : s = 1 ∨ s = 2) :
    satV (Nat.pair 0 (Nat.pair aX aC) + 1) s cs
      = s + 4 + 8 * (Nat.pair 0
          (Nat.pair (aX * 3 + s) (aC * 4 + (cs + 1))) + 1) := by
  obtain rfl | rfl := hs <;> simp [satV, Nat.unpair_pair]

theorem satV_verdict {aX aC cs : Nat} :
    satV (Nat.pair 0 (Nat.pair aX aC) + 1) 0 cs
      = (if checker (decodeX aX) (decodeC aC) then 2 else 1) + 4
        + 8 * (Nat.pair
            (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1) := by
  simp [satV, Nat.unpair_pair]

theorem satV_return {v s cs : Nat} (hv : v = 1 ∨ v = 2) :
    satV (Nat.pair v 0 + 1) s cs = s := by
  obtain rfl | rfl := hv <;> simp [satV, Nat.unpair_pair]

theorem vStep_sweep {aX aC h : Nat} {tape : Nat → Nat} {cs : Nat}
    (hs : tape h = 1 ∨ tape h = 2) :
    vStep satV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, h, tape⟩ cs
      = ⟨Nat.pair 0 (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1,
          h + 1, tape⟩ := by
  have hq : ¬ (Nat.pair 0 (Nat.pair aX aC) + 1 = 0) := by omega
  have he := satV_sweep (aX := aX) (aC := aC) (s := tape h) (cs := cs) hs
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
        else { q := satV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs / 8,
               h := if (satV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs
                      / 4) % 2 = 1 then h + 1 else h - 1,
               tape := Function.update tape h
                 (satV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs % 4) })
      = ⟨Nat.pair 0 (Nat.pair (aX * 3 + tape h) (aC * 4 + (cs + 1))) + 1,
          h + 1, tape⟩
  rw [if_neg hq, he, e3, e2, e1, if_pos rfl, Function.update_eq_self]

theorem vStep_verdict {aX aC h : Nat} {tape : Nat → Nat} {cs : Nat}
    (hs : tape h = 0) :
    vStep satV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, h, tape⟩ cs
      = ⟨Nat.pair (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1,
          h + 1,
          Function.update tape h
            (if checker (decodeX aX) (decodeC aC) then 2 else 1)⟩ := by
  have hq : ¬ (Nat.pair 0 (Nat.pair aX aC) + 1 = 0) := by omega
  have hv : (if checker (decodeX aX) (decodeC aC) then (2 : Nat) else 1) = 1
      ∨ (if checker (decodeX aX) (decodeC aC) then (2 : Nat) else 1) = 2 := by
    by_cases hc : checker (decodeX aX) (decodeC aC) = true
    · exact Or.inr (if_pos hc)
    · exact Or.inl (if_neg hc)
  have he : satV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs
      = (if checker (decodeX aX) (decodeC aC) then 2 else 1) + 4
        + 8 * (Nat.pair
            (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1) := by
    rw [hs]
    exact satV_verdict
  have e1 : ((if checker (decodeX aX) (decodeC aC) then (2 : Nat) else 1) + 4
      + 8 * (Nat.pair
          (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1)) % 4
      = (if checker (decodeX aX) (decodeC aC) then 2 else 1) := by
    omega
  have e2 : (((if checker (decodeX aX) (decodeC aC) then (2 : Nat) else 1)
      + 4 + 8 * (Nat.pair
          (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1)) / 4) % 2
      = 1 := by
    omega
  have e3 : ((if checker (decodeX aX) (decodeC aC) then (2 : Nat) else 1) + 4
      + 8 * (Nat.pair
          (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1)) / 8
      = Nat.pair (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1 := by
    omega
  show (if Nat.pair 0 (Nat.pair aX aC) + 1 = 0
        then (⟨Nat.pair 0 (Nat.pair aX aC) + 1, h, tape⟩ : RCfg)
        else { q := satV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs / 8,
               h := if (satV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs
                      / 4) % 2 = 1 then h + 1 else h - 1,
               tape := Function.update tape h
                 (satV (Nat.pair 0 (Nat.pair aX aC) + 1) (tape h) cs % 4) })
      = ⟨Nat.pair (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1,
          h + 1,
          Function.update tape h
            (if checker (decodeX aX) (decodeC aC) then 2 else 1)⟩
  rw [if_neg hq, he, e3, e2, e1, if_pos rfl]

theorem vStep_return {v h : Nat} {tape : Nat → Nat} {cs : Nat}
    (hv : v = 1 ∨ v = 2) (hs : tape h = 0) :
    vStep satV ⟨Nat.pair v 0 + 1, h, tape⟩ cs = ⟨0, h - 1, tape⟩ := by
  have hq : ¬ (Nat.pair v 0 + 1 = 0) := by omega
  have he : satV (Nat.pair v 0 + 1) (tape h) cs = 0 := by
    rw [hs, satV_return hv]
  have hup : Function.update tape h (0 : Nat) = tape := by
    have h2 := Function.update_eq_self h tape
    rw [hs] at h2
    exact h2
  show (if Nat.pair v 0 + 1 = 0
        then (⟨Nat.pair v 0 + 1, h, tape⟩ : RCfg)
        else { q := satV (Nat.pair v 0 + 1) (tape h) cs / 8,
               h := if (satV (Nat.pair v 0 + 1) (tape h) cs
                      / 4) % 2 = 1 then h + 1 else h - 1,
               tape := Function.update tape h
                 (satV (Nat.pair v 0 + 1) (tape h) cs % 4) })
      = ⟨0, h - 1, tape⟩
  rw [if_neg hq, he, Nat.zero_div, Nat.zero_mod,
    if_neg (by decide : ¬ ((0 : Nat) = 1)), hup]

-- ================================================================
-- §7  The sweep simulation
-- ================================================================

/-- The sweep, by induction on the unswept suffix: from a sweep
    state whose accumulators decode to the already-swept prefix
    `pre`, running on the tape of `pre ++ xs` for `|xs| + 2` steps
    returns `checker` of the whole input against the certificate
    prefix of the whole length. -/
theorem sweep_aux (cert : BStr) :
    ∀ (xs pre : BStr) (aX aC : Nat),
      decodeX aX = pre →
      decodeC aC = certPrefix cert pre.length →
      vrunFrom satV cert
          ⟨Nat.pair 0 (Nat.pair aX aC) + 1, pre.length,
            inputCell (pre ++ xs)⟩
          (xs.length + 2)
        = some (checker (pre ++ xs)
            (certPrefix cert (pre ++ xs).length)) := by
  intro xs
  induction xs with
  | nil =>
      intro pre aX aC hX hC
      have hv : (if checker (decodeX aX) (decodeC aC) then (2 : Nat)
          else 1) = 1
          ∨ (if checker (decodeX aX) (decodeC aC) then (2 : Nat)
            else 1) = 2 := by
        by_cases hc : checker (decodeX aX) (decodeC aC) = true
        · exact Or.inr (if_pos hc)
        · exact Or.inl (if_neg hc)
      have htape : Function.update (inputCell pre) pre.length
            (if checker (decodeX aX) (decodeC aC) then 2 else 1)
            (pre.length + 1) = 0 := by
        rw [Function.update_noteq (by omega : pre.length + 1 ≠ pre.length)]
        exact inputCell_of_le pre (by omega)
      have hval : ((if checker (decodeX aX) (decodeC aC) then (2 : Nat)
            else 1) == 2) = checker (decodeX aX) (decodeC aC) := by
        by_cases hc : checker (decodeX aX) (decodeC aC) = true
        · rw [if_pos hc, hc]
          decide
        · have hc2 : checker (decodeX aX) (decodeC aC) = false :=
            Bool.eq_false_iff.mpr (by
              intro hcc
              exact hc (by rw [hcc]))
          rw [if_neg hc, hc2]
          decide
      rw [List.append_nil]
      show (if Nat.pair 0 (Nat.pair aX aC) + 1 = 0
            then some ((inputCell pre pre.length) == 2)
            else vrunFrom satV cert
              (vStep satV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, pre.length,
                inputCell pre⟩ (inputCell cert pre.length)) 1)
          = some (checker pre (certPrefix cert pre.length))
      rw [if_neg (by omega), vStep_verdict (inputCell_length pre)]
      show (if Nat.pair
              (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1 = 0
            then some ((Function.update (inputCell pre) pre.length
                (if checker (decodeX aX) (decodeC aC) then 2 else 1))
                (pre.length + 1) == 2)
            else vrunFrom satV cert
              (vStep satV ⟨Nat.pair
                  (if checker (decodeX aX) (decodeC aC) then 2 else 1) 0 + 1,
                pre.length + 1,
                Function.update (inputCell pre) pre.length
                  (if checker (decodeX aX) (decodeC aC) then 2 else 1)⟩
                (inputCell cert (pre.length + 1))) 0)
          = some (checker pre (certPrefix cert pre.length))
      rw [if_neg (by omega), vStep_return hv htape]
      show some ((Function.update (inputCell pre) pre.length
            (if checker (decodeX aX) (decodeC aC) then 2 else 1))
            ((pre.length + 1) - 1) == 2)
          = some (checker pre (certPrefix cert pre.length))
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
            else vrunFrom satV cert
              (vStep satV ⟨Nat.pair 0 (Nat.pair aX aC) + 1, pre.length,
                inputCell (pre ++ b :: xs)⟩ (inputCell cert pre.length))
              (xs.length + 2))
          = some (checker (pre ++ b :: xs)
              (certPrefix cert (pre ++ b :: xs).length))
      rw [if_neg (by omega), vStep_sweep hs, ← happ, ← hlen2]
      rw [← happ] at hX'
      exact ih (pre ++ [b]) _ _ hX' hC'

/-- Top level: the verifier on input `x` with certificate `cert`
    returns `checker x (certPrefix cert |x|)` in `|x| + 2` steps. -/
theorem vrun_satV (x cert : BStr) :
    vrun satV x cert (x.length + 2)
      = some (checker x (certPrefix cert x.length)) := by
  have h := sweep_aux cert x [] 0 0 decodeX_zero (by
    simp [decodeC_zero, certPrefix])
  exact h

-- ================================================================
-- §8  The B2 gate: SAT is in repaired NP
-- ================================================================

/-- **B2 GATE — `InNP_repaired SATLanguage`.** The verifier is
    `satV`; the bound is `p n = n + 3`. Forward: a satisfying
    assignment truncated to the input length is a certificate —
    it agrees with the full assignment on every variable of the
    parsed formula (all `< |x|` by `parse_vars_bounded`), and the
    verifier's decoded certificate agrees with it below `|x|`.
    Backward: a certificate the verifier accepts makes `checker`
    true, which is a parse plus a satisfying assignment. -/
theorem SAT_in_NP : InNP_repaired SATLanguage := by
  refine ⟨satV, fun n => n + 3, ⟨3, 1, fun n => by simp; omega⟩,
    fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨f, hf, a, ha⟩ := hx
    have hbound := parse_vars_bounded hf
    refine ⟨a.take x.length, by
      show (a.take x.length).length ≤ x.length + 3
      rw [List.length_take]
      omega, ?_⟩
    have hrun := vrun_satV x (a.take x.length)
    have hmono : vrunFrom satV (a.take x.length) (initCfg x)
        (x.length + 3)
        = some (checker x (certPrefix (a.take x.length) x.length)) :=
      vrunFrom_mono (x.length + 2) (initCfg x) hrun (x.length + 3)
        (by omega)
    show vrunFrom satV (a.take x.length) (initCfg x) (x.length + 3)
        = some true
    rw [hmono]
    have hagree : ∀ c ∈ f, ∀ l ∈ c,
        nthOrFalse (certPrefix (a.take x.length) x.length) l.1
          = nthOrFalse a l.1 := by
      intro c hc l hl
      have hlt : l.1 < x.length := hbound c hc l hl
      rw [nthOrFalse_certPrefix hlt, nthOrFalse_take hlt]
    congr 1
    rw [checker_true_iff]
    exact ⟨f, hf, by rw [evalFormula_congr hagree]; exact ha⟩
  · rintro ⟨cert, _hlen, hv⟩
    have hrun := vrun_satV x cert
    have hmono : vrunFrom satV cert (initCfg x) (x.length + 3)
        = some (checker x (certPrefix cert x.length)) :=
      vrunFrom_mono (x.length + 2) (initCfg x) hrun (x.length + 3)
        (by omega)
    have hv' : vrunFrom satV cert (initCfg x) (x.length + 3)
        = some true := hv
    rw [hmono] at hv'
    have hchk : checker x (certPrefix cert x.length) = true :=
      Option.some.inj hv'
    rw [checker_true_iff] at hchk
    obtain ⟨f, hf, hev⟩ := hchk
    exact ⟨f, hf, certPrefix cert x.length, hev⟩

-- ================================================================
-- §9  The witnesses: SATLanguage is not constant
-- ================================================================

/-- The unsatisfiable witness: the encoding of (v₀) ∧ (¬v₀) —
    symbols data1, data1, SEP, data0, data1. -/
def x0 : BStr :=
  [true, false, true, false, false, false, false, true, true, false]

/-- The satisfiable witness: the encoding of (v₀). -/
def x1 : BStr := [true, false, true, false]

theorem parse_x0 : parse x0 = some [[(0, true)], [(0, false)]] := by
  decide

theorem parse_x1 : parse x1 = some [[(0, true)]] := by
  decide

theorem unsat_eval : ∀ a : List Bool,
    evalFormula [[(0, true)], [(0, false)]] a = false := by
  intro a
  cases hb : nthOrFalse a 0 <;> simp [evalFormula, evalClause, evalLit, hb]

/-- **B2 GATE — a concrete unsatisfiable input is OUT.** By
    kernel computation: `x0` parses to (v₀) ∧ (¬v₀), which no
    assignment satisfies. -/
theorem exists_notin_SAT : ∃ x0, x0 ∉ SATLanguage := by
  refine ⟨x0, ?_⟩
  rintro ⟨f, hf, a, ha⟩
  rw [parse_x0] at hf
  have hfg : [[(0, true)], [(0, false)]] = f := Option.some.inj hf
  rw [← hfg, unsat_eval a] at ha
  exact Bool.false_ne_true ha

/-- **B2 GATE — SATLanguage is non-trivial.** Both sides are
    inhabited, by kernel computation on both witnesses: the
    language genuinely depends on its input. -/
theorem SAT_nontrivial :
    (∃ x, x ∈ SATLanguage) ∧ (∃ x, x ∉ SATLanguage) :=
  ⟨⟨x1, [[(0, true)]], parse_x1, [true], by decide⟩,
    exists_notin_SAT⟩

end TheoremaAureum.Towers.PvsNP.SATB2
