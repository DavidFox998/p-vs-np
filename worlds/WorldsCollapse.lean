import WorldsModel

/-!
# Worlds — Track 1, File 2: the collapse oracle

Worlds Pivot (fired by David, 2026-12-09; File 2 fired
2026-12-11). File 1 banked the oracle machine model and the
relativized classes `InP O`, `InNP O` in standard form. This file
builds the Baker–Gill–Solovay collapse side: a single oracle `A`
at which the nondeterministic class collapses to the
deterministic one — the first of the two oracle worlds that
together fence relativizing proof techniques.

## What is proved outright in this file

* The acceptance predicate of a machine is decidable by bounded
  iteration (`reachSet`, `AccWithinBool`), with the bridge to
  File 1's `Reach` proved both ways.
* Machines are finite data, hence encodable; a question string
  `questionOf M x t` — a block of `true`s whose length is a
  pairing code of `(M, x, t)` — decodes back to exactly
  `(M, x, t)` (`decodeQ_question`). The code dominates `|x| + t`:
  every string a run of `M` on `x` can query within `t` steps is
  shorter than the question that encodes the run.
* Runs that cannot tell two oracles apart agree
  (`reach_agree`): if the oracles coincide on every string up to
  the length a run can touch, the run is the same.
* The stratified oracle `Aof`, its stabilization, and the
  collapse oracle `A := fun w => Aof w.length w`. `A` is correct:
  on any string that decodes to `(M, x, t)`, `A` answers whether
  `M` accepts `x` within `t` steps relative to `A` itself
  (`a_correct`). The stratification is what makes this
  self-reference sound: the answer at each length is settled by
  strictly shorter questions.

## The brick still missing — named exactly

`DeciderBrick` (below) is the one brick this file does not lay:
given an `NP^A` witness `(M, k)`, a deterministic machine `D`
that manufactures the question string `questionOf M x (|x|^k + k)`
on its tape, asks it, and routes the one-bit answer to its accept
or reject sink within a standard polynomial bound. The collapse
(`collapse_of_brick`) and the corollary
(`no_relativizing_of_brick`) are proved from the brick, in full,
so the day the brick lands this file completes by deleting one
hypothesis.

Why the brick is not laid here. In File 1's model the blank
symbol is `false`, which is also a data symbol, so no machine's
finite control can detect the end of its input: the configuration
sequence of any machine on `x` and on `x ++ [false]` agrees until
the first query, and a decider must manufacture a string whose
content depends on all of `x` — header, input, and exact length —
before that query. Every in-place manufacturing route founders
on that detection. The route that remains is a left-edge-anchored
multi-region construction (self-built counter regions whose
frontiers are detectable because the machine built them), which
is a build of its own size, not a lemma. It is recorded here as
the open design problem of Track 1, stated exactly, not smoothed
over.

No separation claim is made in this file. No claim `SAT ∉ P`, no
claim `P ≠ NP`. With the brick, what stands is: `P^A = NP^A` for
the exhibited oracle `A`, and therefore no relativizing technique
separates — a statement about a class of techniques, proved from
the class's definition, which is the Track 1 fence on the
collapse side. The diagonal side (File 3) is the other fence
post.
-/

namespace Worlds

/-- The configurations reachable in exactly `t` steps, computed
by iterating the successor function. `Reach` (File 1) peels the
first step; `reachSet` peels the last; `mem_reachSet` proves
they agree. -/
def reachSet (O : Oracle) (M : OMachine) (c₀ : Cfg) : ℕ → List Cfg
  | 0 => [c₀]
  | t + 1 => (reachSet O M c₀ t).bind (succ O M)

/-- Pointwise-equal step functions bind equally. -/
theorem bind_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.bind f = l.bind g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      show f a ++ l.bind f = g a ++ l.bind g
      rw [h a (by simp),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- A run of length 0 does not move. -/
theorem reach_zero {O : Oracle} {M : OMachine} {a b : Cfg} {n : ℕ}
    (h : Reach O M a b n) : n = 0 → a = b := by
  induction h with
  | zero => intro _; rfl
  | succ _ _ _ => intro hn; omega

/-- A run of length 1 is a single successor step. -/
theorem reach_one {O : Oracle} {M : OMachine} {a b : Cfg} {n : ℕ}
    (h : Reach O M a b n) : n = 1 → b ∈ succ O M a := by
  induction h with
  | zero => intro hn; omega
  | succ hstep hrest _ =>
      intro hn
      have hcb := reach_zero hrest (by omega)
      rwa [hcb] at hstep

/-- Runs concatenate. -/
theorem reach_append {O : Oracle} {M : OMachine} {a : Cfg} :
    ∀ {b c : Cfg} {s t : ℕ},
      Reach O M a b s → Reach O M b c t → Reach O M a c (s + t) := by
  intro b c s t h₁
  induction h₁ with
  | zero =>
      intro h₂
      rw [Nat.zero_add]
      exact h₂
  | succ hstep _ ih =>
      intro h₂
      rw [Nat.add_right_comm]
      exact Reach.succ hstep (ih h₂)

/-- Runs split at any intermediate count. -/
theorem reach_split {O : Oracle} {M : OMachine} {a c : Cfg} {n : ℕ}
    (h : Reach O M a c n) :
    ∀ {s t : ℕ}, n = s + t →
      ∃ b, Reach O M a b s ∧ Reach O M b c t := by
  induction h with
  | zero =>
      intro s t hn
      have hs : s = 0 := by omega
      have ht : t = 0 := by omega
      subst hs; subst ht
      exact ⟨_, Reach.zero _, Reach.zero _⟩
  | succ hstep hrest ih =>
      intro s t hn
      by_cases hs : s = 0
      · subst hs
        refine ⟨_, Reach.zero _, ?_⟩
        convert Reach.succ hstep hrest using 1
        omega
      · obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        subst hs'
        obtain ⟨b, hb1, hb2⟩ := ih (s := s') (t := t) (by omega)
        exact ⟨b, Reach.succ hstep hb1, hb2⟩

/-- Membership in the iterated successor set is bounded
reachability. -/
theorem mem_reachSet {O : Oracle} {M : OMachine} {c₀ c : Cfg}
    {t : ℕ} :
    c ∈ reachSet O M c₀ t ↔ Reach O M c₀ c t := by
  constructor
  · induction t generalizing c₀ c with
    | zero =>
        intro h
        simp only [reachSet, List.mem_singleton] at h
        subst h
        exact Reach.zero _
    | succ t ih =>
        intro h
        simp only [reachSet, List.mem_bind] at h
        obtain ⟨c', hc', hstep⟩ := h
        exact reach_append (ih hc')
          (Reach.succ hstep (Reach.zero _))
  · induction t generalizing c₀ c with
    | zero =>
        intro h
        have hc := reach_zero h rfl
        subst hc
        simp [reachSet]
    | succ t ih =>
        intro h
        obtain ⟨c', hr1, hr2⟩ :=
          reach_split h (s := t) (t := 1) (by omega)
        have hstep : c ∈ succ O M c' := reach_one hr2 rfl
        have hc' := ih hr1
        simp only [reachSet, List.mem_bind]
        exact ⟨c', hc', hstep⟩

/-- Bounded acceptance as a `Bool`: some configuration reached
within `t` steps is in the accept state. This is the predicate
the collapse oracle evaluates; it is a finite check because
`reachSet` is a computed list. -/
def AccWithinBool (O : Oracle) (M : OMachine) (x : List Bool)
    (t : ℕ) : Bool :=
  (List.range (t + 1)).any (fun s =>
    (reachSet O M (init x) s).any
      (fun c => c.state == M.acceptState))

/-- The bridge: the boolean acceptance predicate is File 1's
bounded reachability, stated as a proposition. -/
theorem accWithinBool_true_iff {O : Oracle} {M : OMachine}
    {x : List Bool} {t : ℕ} :
    AccWithinBool O M x t = true ↔
      ∃ s ≤ t, ∃ c, Reach O M (init x) c s ∧
        c.state = M.acceptState := by
  unfold AccWithinBool
  simp only [List.any_eq_true, List.mem_range, mem_reachSet,
    beq_iff_eq]
  constructor
  · rintro ⟨s, hs, c, hr, hc⟩
    exact ⟨s, by omega, c, hr, hc⟩
  · rintro ⟨s, hs, c, hr, hc⟩
    exact ⟨s, by omega, c, hr, hc⟩

/-- One step of any machine, from a configuration whose head is
not past its tape: the successor's head is still not past its
tape, and its tape grows by at most one cell. The head bound is
the invariant that makes tape bounds provable in this model —
a write past the end pads, and the padding is charged to the
head. -/
theorem succ_step_bounds {O : Oracle} {M : OMachine} {c c' : Cfg}
    (h : c' ∈ succ O M c) (hhead : c.head ≤ c.tape.length) :
    c'.head ≤ c'.tape.length ∧
      c'.tape.length ≤ c.tape.length + 1 := by
  have hwrite : ∀ b : Bool,
      (write c.tape c.head b).length ≤ c.tape.length + 1 ∧
        c.head + 1 ≤ (write c.tape c.head b).length ∨
        (write c.tape c.head b).length = c.tape.length ∧
        c.head + 1 ≤ c.tape.length := by
    intro b
    have hlen : (write c.tape c.head b).length
        = c.tape.length + (c.head + 1 - c.tape.length) := by
      unfold write
      rw [List.length_set, List.length_append,
        List.length_replicate]
    by_cases hle : c.head + 1 ≤ c.tape.length
    · right
      constructor
      · rw [hlen]; omega
      · exact hle
    · left
      constructor
      · rw [hlen]; omega
      · rw [hlen]; omega
  have hmove : ∀ mv : Move, moveHead c.head mv ≤ c.head + 1 := by
    intro mv
    cases mv <;> simp [moveHead] <;> omega
  unfold succ at h
  by_cases hq : c.state ∈ M.queryStates
  · rw [if_pos hq] at h
    simp only [List.mem_singleton] at h
    subst h
    refine ⟨?_, ?_⟩
    · exact Nat.zero_le _
    · show ([O c.tape]).length ≤ c.tape.length + 1
      simp only [List.length_cons, List.length_nil]
      omega
  · rw [if_neg hq] at h
    by_cases he : (tableSucc M c).isEmpty
    · rw [if_pos he] at h
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨hhead, by omega⟩
    · rw [if_neg he] at h
      unfold tableSucc at h
      simp only [List.mem_filterMap] at h
      obtain ⟨e, _he, hif⟩ := h
      obtain ⟨q, b, q', b', mv⟩ := e
      by_cases hcond : q = c.state ∧ b = read c
      · rw [if_pos hcond] at hif
        have hc' : c' = ⟨q', write c.tape c.head b',
            moveHead c.head mv⟩ :=
          (Option.some.inj hif).symm
        subst hc'
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩) := hwrite b'
        · refine ⟨?_, ?_⟩
          · show moveHead c.head mv
                ≤ (write c.tape c.head b').length
            have hm := hmove mv
            omega
          · show (write c.tape c.head b').length
                ≤ c.tape.length + 1
            exact h1
        · refine ⟨?_, ?_⟩
          · show moveHead c.head mv
                ≤ (write c.tape c.head b').length
            have hm := hmove mv
            omega
          · show (write c.tape c.head b').length
                ≤ c.tape.length + 1
            omega
      · rw [if_neg hcond] at hif
        simp at hif

/-- The successor function depends on the oracle only through
the oracle's value on the current tape. -/
theorem succ_congr_oracle {O₁ O₂ : Oracle} {M : OMachine}
    {c : Cfg} (h : O₁ c.tape = O₂ c.tape) :
    succ O₁ M c = succ O₂ M c := by
  unfold succ
  by_cases hq : c.state ∈ M.queryStates
  · rw [if_pos hq, if_pos hq, h]
  · rw [if_neg hq, if_neg hq]

/-- Every configuration in a reachable set satisfies the head
invariant and the tape bound, charged against the start. -/
theorem reachSet_bounds {O : Oracle} {M : OMachine} {c₀ : Cfg}
    (hh : c₀.head ≤ c₀.tape.length) :
    ∀ {s : ℕ} {c : Cfg}, c ∈ reachSet O M c₀ s →
      c.head ≤ c.tape.length ∧
        c.tape.length ≤ c₀.tape.length + s := by
  intro s
  induction s with
  | zero =>
      intro c hc
      simp only [reachSet, List.mem_singleton] at hc
      subst hc
      exact ⟨hh, by omega⟩
  | succ s ih =>
      intro c hc
      simp only [reachSet, List.mem_bind] at hc
      obtain ⟨c', hc', hstep⟩ := hc
      obtain ⟨h'head, h'len⟩ := ih hc'
      obtain ⟨hhead2, hlen2⟩ := succ_step_bounds hstep h'head
      exact ⟨hhead2, by omega⟩

/-- Two oracles that agree on every string a run can touch
compute the same reachable sets. -/
theorem reachSet_agree {O₁ O₂ : Oracle} {M : OMachine} {B : ℕ}
    (hagree : ∀ w, w.length ≤ B → O₁ w = O₂ w)
    {c₀ : Cfg} (hh : c₀.head ≤ c₀.tape.length) :
    ∀ {t : ℕ}, c₀.tape.length + t ≤ B →
      reachSet O₁ M c₀ t = reachSet O₂ M c₀ t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro hB
      have ih' := ih (by omega : c₀.tape.length + t ≤ B)
      simp only [reachSet]
      rw [ih']
      apply bind_congr
      intro c hc
      obtain ⟨-, hlen⟩ := reachSet_bounds hh hc
      exact succ_congr_oracle (hagree c.tape (by omega))

/-- Agreement: a run whose every query string is short enough
that two oracles agree on it is a run relative to both. -/
theorem reach_agree {O₁ O₂ : Oracle} {M : OMachine} {B : ℕ}
    (hagree : ∀ w, w.length ≤ B → O₁ w = O₂ w)
    {c₀ c : Cfg} {s : ℕ} (hh : c₀.head ≤ c₀.tape.length)
    (hB : c₀.tape.length + s ≤ B) (h : Reach O₁ M c₀ c s) :
    Reach O₂ M c₀ c s := by
  have hm : c ∈ reachSet O₁ M c₀ s := (mem_reachSet).mpr h
  rw [reachSet_agree hagree hh hB] at hm
  exact (mem_reachSet).mp hm

/-- The value of a bit string, first symbol least significant. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

theorem bitsVal_cons (b : Bool) (bs : List Bool) :
    bitsVal (b :: bs) = (if b then 1 else 0) + 2 * bitsVal bs :=
  rfl

/-- The length-`e` bit string of a number, first symbol least
significant; bits past the number's size are `false`. -/
def bitsOfLen : ℕ → ℕ → List Bool
  | _, 0 => []
  | v, e + 1 => (if v % 2 = 1 then true else false) ::
      bitsOfLen (v / 2) e

theorem bitsOfLen_succ (v e : ℕ) :
    bitsOfLen v (e + 1)
      = (if v % 2 = 1 then true else false) ::
        bitsOfLen (v / 2) e :=
  rfl

theorem bitsOfLen_length (v e : ℕ) :
    (bitsOfLen v e).length = e := by
  induction e generalizing v with
  | zero => rfl
  | succ e ih => rw [bitsOfLen_succ, List.length_cons, ih]

theorem bitsVal_lt (x : List Bool) : bitsVal x < 2 ^ x.length := by
  induction x with
  | nil => simp [bitsVal]
  | cons b bs ih =>
      have h2 : (2 : ℕ) ^ (bs.length + 1) = 2 * 2 ^ bs.length := by
        rw [pow_succ']
      rw [bitsVal_cons, List.length_cons, h2]
      cases b <;> simp <;> omega

/-- Reading the bits back: the value of the length-`e` bit
string of `v` is `v` reduced mod `2^e`. -/
theorem bitsVal_bitsOfLen (v e : ℕ) :
    bitsVal (bitsOfLen v e) = v % 2 ^ e := by
  induction e generalizing v with
  | zero => simp [bitsOfLen, bitsVal, Nat.mod_one]
  | succ e ih =>
      rw [bitsOfLen_succ, bitsVal_cons, ih]
      have hP : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
      have hmod : v % 2 ^ (e + 1)
          = (v % 2) + 2 * ((v / 2) % 2 ^ e) := by
        have h1 : v = 2 * (v / 2) + v % 2 :=
          (Nat.div_add_mod v 2).symm
        have h2 : v / 2
            = 2 ^ e * (v / 2 / 2 ^ e) + v / 2 % 2 ^ e :=
          (Nat.div_add_mod (v / 2) (2 ^ e)).symm
        have hlt : 2 * (v / 2 % 2 ^ e) + v % 2
            < 2 ^ (e + 1) := by
          have ha := Nat.mod_lt v (show 0 < 2 by norm_num)
          have hb := Nat.mod_lt (v / 2)
            (show 0 < 2 ^ e from pow_pos (by norm_num) e)
          rw [hP]; omega
        have hform : v = 2 ^ (e + 1) * (v / 2 / 2 ^ e)
            + (2 * (v / 2 % 2 ^ e) + v % 2) := by
          have h2' : 2 * (v / 2)
              = 2 * (2 ^ e * (v / 2 / 2 ^ e) + v / 2 % 2 ^ e) :=
            congrArg (fun y => 2 * y) h2
          calc v = 2 * (v / 2) + v % 2 := h1
            _ = 2 * (2 ^ e * (v / 2 / 2 ^ e) + v / 2 % 2 ^ e)
                + v % 2 := by rw [h2']
            _ = 2 ^ (e + 1) * (v / 2 / 2 ^ e)
                + (2 * (v / 2 % 2 ^ e) + v % 2) := by
                rw [hP]; ring
        conv_lhs => rw [hform,
          Nat.add_comm (2 ^ (e + 1) * (v / 2 / 2 ^ e)) _,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        omega
      rw [hmod]
      have hbit : (if (if v % 2 = 1 then true else false)
          then 1 else 0) = v % 2 := by
        have ha := Nat.mod_lt v (show 0 < 2 by norm_num)
        by_cases h1 : v % 2 = 1 <;> simp [h1] <;> omega
      rw [hbit]

/-- Writing the bits out: the length-`|x|` bit string of the
value of `x` is `x`. -/
theorem bitsOfLen_bitsVal (x : List Bool) :
    bitsOfLen (bitsVal x) x.length = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      rw [bitsVal_cons, List.length_cons, bitsOfLen_succ]
      have hmod : (if b then 1 else 0) + 2 * bitsVal bs
          = bitsVal (b :: bs) := (bitsVal_cons b bs).symm
      have h1 : ((if b then 1 else 0) + 2 * bitsVal bs) % 2
          = if b then 1 else 0 := by
        cases b <;> simp <;> omega
      have h2 : ((if b then 1 else 0) + 2 * bitsVal bs) / 2
          = bitsVal bs := by
        cases b <;> simp <;> omega
      rw [h1, h2, ih]
      cases b <;> simp

/-- Machines are finite data, hence encodable: moves first, by
an explicit code with an explicit partial inverse. -/
def moveCode : Move → ℕ
  | .left => 0
  | .right => 1
  | .stay => 2

def moveDecode : ℕ → Option Move
  | 0 => some .left
  | 1 => some .right
  | 2 => some .stay
  | _ => none

instance : Encodable Move :=
  Encodable.ofLeftInjection moveCode moveDecode
    (fun m => by cases m <;> rfl)

/-- A machine as a tuple of its fields. -/
def machineEquiv : OMachine ≃
    (List (ℕ × Bool × ℕ × Bool × Move)) × (List ℕ) ×
      (List (ℕ × Bool × ℕ)) × ℕ × ℕ where
  toFun := fun M =>
    (M.table, M.queryStates, M.queryTable, M.acceptState,
      M.rejectState)
  invFun := fun t =>
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv := fun M => rfl
  right_inv := fun t => by
    obtain ⟨a, b, c, d, e⟩ := t
    rfl

instance : Encodable OMachine := Encodable.ofEquiv _ machineEquiv

/-- The code of a bounded-acceptance question: a pairing of the
machine's code with a pairing of the packed input-and-time and
the input's length. `Nat.add_le_pair` makes the code dominate
both packed components, hence dominate `|x| + t`. -/
def codeOf (M : OMachine) (x : List Bool) (t : ℕ) : ℕ :=
  Nat.pair (Encodable.encode M)
    (Nat.pair (bitsVal x + 2 ^ x.length * t) x.length)

/-- The question string: a block of `true`s, one longer than the
code. Its length is the code; its content is nothing but its
length — which is what a manufacturing decider would have to
produce, and all the oracle reads. -/
def questionOf (M : OMachine) (x : List Bool) (t : ℕ) :
    List Bool :=
  List.replicate (codeOf M x t + 1) true

/-- Decoding a question string: an all-`true` nonempty string is
read by its length alone — unpair twice, decode the machine,
split the packed component into time (high part) and input
value (low part), and write the input out at its recorded
length. -/
def decodeQ (w : List Bool) : Option (OMachine × List Bool × ℕ) :=
  if (∀ b ∈ w, b = true) ∧ 0 < w.length then
    match Encodable.decode (Nat.unpair (w.length - 1)).1 with
    | some M => some (M,
        bitsOfLen
          ((Nat.unpair (Nat.unpair (w.length - 1)).2).1
            % 2 ^ (Nat.unpair (Nat.unpair (w.length - 1)).2).2)
          (Nat.unpair (Nat.unpair (w.length - 1)).2).2,
        (Nat.unpair (Nat.unpair (w.length - 1)).2).1
          / 2 ^ (Nat.unpair (Nat.unpair (w.length - 1)).2).2)
    | none => none
  else none

/-- What decoding a string to `(M, x, t)` means, componentwise. -/
theorem decodeQ_eq_some_iff {w : List Bool} {M : OMachine}
    {x : List Bool} {t : ℕ} :
    decodeQ w = some (M, x, t) ↔
      (∀ b ∈ w, b = true) ∧ 0 < w.length ∧
      ∃ e s ex, Nat.pair e (Nat.pair s ex) = w.length - 1 ∧
        Encodable.decode e = some M ∧
        x = bitsOfLen (s % 2 ^ ex) ex ∧ t = s / 2 ^ ex := by
  constructor
  · intro h
    unfold decodeQ at h
    by_cases hc : (∀ b ∈ w, b = true) ∧ 0 < w.length
    · rw [if_pos hc] at h
      obtain ⟨hall, hpos⟩ := hc
      cases hd : (Encodable.decode
          (Nat.unpair (w.length - 1)).1 : Option OMachine) with
      | none => rw [hd] at h; simp at h
      | some M' =>
          rw [hd] at h
          dsimp only at h
          have hinj := Option.some.inj h
          have hM : M' = M := congrArg Prod.fst hinj
          have h2 : (bitsOfLen
                ((Nat.unpair (Nat.unpair (w.length - 1)).2).1
                  % 2 ^ (Nat.unpair (Nat.unpair (w.length - 1)).2).2)
                (Nat.unpair (Nat.unpair (w.length - 1)).2).2,
              (Nat.unpair (Nat.unpair (w.length - 1)).2).1
                / 2 ^ (Nat.unpair (Nat.unpair (w.length - 1)).2).2)
              = (x, t) := congrArg Prod.snd hinj
          have hx : bitsOfLen
                ((Nat.unpair (Nat.unpair (w.length - 1)).2).1
                  % 2 ^ (Nat.unpair (Nat.unpair (w.length - 1)).2).2)
                (Nat.unpair (Nat.unpair (w.length - 1)).2).2
              = x := congrArg Prod.fst h2
          have ht : (Nat.unpair (Nat.unpair (w.length - 1)).2).1
                / 2 ^ (Nat.unpair (Nat.unpair (w.length - 1)).2).2
              = t := congrArg Prod.snd h2
          refine ⟨hall, hpos, (Nat.unpair (w.length - 1)).1,
            (Nat.unpair (Nat.unpair (w.length - 1)).2).1,
            (Nat.unpair (Nat.unpair (w.length - 1)).2).2,
            ?_, ?_, hx.symm, ht.symm⟩
          · have hpair : Nat.pair
                  (Nat.unpair (Nat.unpair (w.length - 1)).2).1
                  (Nat.unpair (Nat.unpair (w.length - 1)).2).2
                = (Nat.unpair (w.length - 1)).2 :=
              Nat.pair_unpair _
            rw [hpair]
            exact Nat.pair_unpair _
          · rw [hd, hM]
    · rw [if_neg hc] at h
      simp at h
  · rintro ⟨hall, hpos, e, s, ex, hcode, hdec, hx, ht⟩
    unfold decodeQ
    rw [if_pos ⟨hall, hpos⟩]
    have he : (Nat.unpair (w.length - 1)).1 = e := by
      rw [← hcode, Nat.unpair_pair]
    have h2 : (Nat.unpair (w.length - 1)).2
        = Nat.pair s ex := by
      rw [← hcode, Nat.unpair_pair]
    have hs : (Nat.unpair (Nat.unpair (w.length - 1)).2).1
        = s := by
      rw [h2, Nat.unpair_pair]
    have hex : (Nat.unpair (Nat.unpair (w.length - 1)).2).2
        = ex := by
      rw [h2, Nat.unpair_pair]
    rw [he, hs, hex, hdec]
    simp only [hx, ht]

/-- The question string for `(M, x, t)` decodes to exactly
`(M, x, t)`. -/
theorem decodeQ_question (M : OMachine) (x : List Bool)
    (t : ℕ) :
    decodeQ (questionOf M x t) = some (M, x, t) := by
  apply (decodeQ_eq_some_iff).mpr
  refine ⟨?_, ?_, Encodable.encode M,
    bitsVal x + 2 ^ x.length * t, x.length, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [questionOf, List.mem_replicate] at hb
    exact hb.2
  · simp [questionOf]
  · simp [questionOf, codeOf]
  · exact Encodable.encodek M
  · have hmod : (bitsVal x + 2 ^ x.length * t) % 2 ^ x.length
        = bitsVal x := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (bitsVal_lt x)
    rw [hmod]
    exact (bitsOfLen_bitsVal x).symm
  · have hdiv : (bitsVal x + 2 ^ x.length * t) / 2 ^ x.length
        = t := by
      rw [Nat.add_mul_div_left _ _
        (pow_pos (by norm_num) _)]
      rw [Nat.div_eq_of_lt (bitsVal_lt x)]
      simp
    exact hdiv.symm

/-- The stratified oracle: the answer on strings of length
`n + 1` is settled by bounded acceptance relative to the
stratum below. Strings of other lengths fall through to the
stratum at their own length. -/
def Aof : ℕ → Oracle
  | 0 => fun _ => false
  | n + 1 => fun w => if w.length = n + 1 then
      match decodeQ w with
      | some (M, x, t) => AccWithinBool (Aof n) M x t
      | none => false
    else Aof n w

theorem aof_succ (n : ℕ) (w : List Bool) :
    Aof (n + 1) w = if w.length = n + 1 then
      match decodeQ w with
      | some (M, x, t) => AccWithinBool (Aof n) M x t
      | none => false
    else Aof n w :=
  rfl

/-- Stabilization: above a string's own length, the strata
agree on it. -/
theorem aof_eq_of_le : ∀ {m n : ℕ} (w : List Bool),
    w.length ≤ m → m ≤ n → Aof n w = Aof m w := by
  intro m n
  induction n generalizing m with
  | zero =>
      intro w _ hmn
      have hm : m = 0 := by omega
      subst hm
      rfl
  | succ n ih =>
      intro w hwm hmn
      by_cases hm : m = n + 1
      · subst hm; rfl
      · have hmn' : m ≤ n := by omega
        rw [aof_succ, if_neg (by omega : w.length ≠ n + 1)]
        exact ih w hwm hmn'

/-- The collapse oracle: each string is answered by the stratum
at its own length. -/
def A : Oracle := fun w => Aof w.length w

/-- The bounded acceptance predicate respects oracles that
agree on every string a bounded run can touch. -/
theorem accWithinBool_congr {O₁ O₂ : Oracle} {M : OMachine}
    {x : List Bool} {t B : ℕ}
    (hagree : ∀ w, w.length ≤ B → O₁ w = O₂ w)
    (hB : x.length + t ≤ B) :
    AccWithinBool O₁ M x t = AccWithinBool O₂ M x t := by
  by_cases h1 : AccWithinBool O₁ M x t = true
  · have h2 : AccWithinBool O₂ M x t = true := by
      obtain ⟨s, hs, c, hr, hc⟩ :=
        (accWithinBool_true_iff).mp h1
      apply (accWithinBool_true_iff).mpr
      refine ⟨s, hs, c, ?_, hc⟩
      apply reach_agree hagree (by simp [init]) _ hr
      have hlen : (init x).tape.length = x.length := rfl
      omega
    rw [h1, h2]
  · have h2 : AccWithinBool O₂ M x t ≠ true := by
      intro h2'
      obtain ⟨s, hs, c, hr, hc⟩ :=
        (accWithinBool_true_iff).mp h2'
      have h1' : AccWithinBool O₁ M x t = true := by
        apply (accWithinBool_true_iff).mpr
        refine ⟨s, hs, c, ?_, hc⟩
        apply reach_agree (fun w hw => (hagree w hw).symm)
          (by simp [init]) _ hr
        have hlen : (init x).tape.length = x.length := rfl
        omega
      exact h1 h1'
    cases hO : AccWithinBool O₂ M x t with
    | true => exact absurd hO h2
    | false =>
        cases hO1 : AccWithinBool O₁ M x t with
        | true => exact absurd hO1 h1
        | false => rfl

/-- Correctness of the collapse oracle: on any string that
decodes to `(M, x, t)`, `A` answers whether `M` accepts `x`
within `t` steps relative to `A` itself. The self-reference is
sound because the stratum answering the string was settled by
strictly shorter questions, and the code dominates `|x| + t`,
so every query the run can make is answered by a stratum the
agreement already covers. -/
theorem a_correct {w : List Bool} {M : OMachine} {x : List Bool}
    {t : ℕ} (h : decodeQ w = some (M, x, t)) :
    A w = AccWithinBool A M x t := by
  obtain ⟨hall, hpos, e, s, ex, hunp, hdec, hx, ht⟩ :=
    (decodeQ_eq_some_iff).mp h
  have hc : w.length - 1 = Nat.pair e (Nat.pair s ex) :=
    hunp.symm
  have hA : A w
      = AccWithinBool (Aof (w.length - 1)) M x t := by
    unfold A
    conv_lhs => rw [show w.length = (w.length - 1) + 1 by omega]
    rw [aof_succ, if_pos (by omega : w.length
      = (w.length - 1) + 1), h]
  rw [hA]
  apply accWithinBool_congr (B := w.length - 1)
  · intro w' hw'
    unfold A
    exact aof_eq_of_le w' (le_refl _) hw'
  · have hxlen : x.length = ex := by
      rw [hx]; exact bitsOfLen_length _ _
    have hts : t ≤ s := by
      rw [ht]; exact Nat.div_le_self _ _
    have h1 : s + ex ≤ Nat.pair s ex := Nat.add_le_pair s ex
    have h2 : Nat.pair s ex ≤ Nat.pair e (Nat.pair s ex) :=
      Nat.right_le_pair _ _
    omega

/-- **The missing brick, stated exactly.** For every `NP^A`
witness `(M, k)` there is a deterministic machine `D` and a
standard bound `k'` such that `D`, on input `x`, halts in its
accept or reject sink at its bound, accepting exactly when `M`
accepts `x` within `|x|^k + k` steps relative to `A` — that
is, exactly when the answer to the question string
`questionOf M x (|x|^k + k)` is `true`. Building such a `D` is
the manufacturing problem named in this file's header: the
question string must be produced on the tape before the query,
in a model whose finite control cannot detect the end of its
input. -/
def DeciderBrick : Prop :=
  ∀ (M : OMachine) (k : ℕ), ∃ (D : OMachine) (k' : ℕ), Det D ∧
    ∀ x, ((runDet A D (init x) (x.length ^ k' + k')).state
        = D.acceptState ↔
        AccWithinBool A M x (x.length ^ k + k) = true) ∧
      ((runDet A D (init x) (x.length ^ k' + k')).state
          = D.acceptState ∨
        (runDet A D (init x) (x.length ^ k' + k')).state
          = D.rejectState)

/-- The collapse, from the brick: every `NP^A` language is in
`P^A`. The decider the brick supplies is inspected at its own
standard bound; the bridge turns its acceptance condition into
File 1's bounded reachability, which is the witness's own
statement of the language. -/
theorem collapse_of_brick (hBrick : DeciderBrick)
    (L : Language) : InNP A L → InP A L := by
  rintro ⟨M, k, hNP⟩
  obtain ⟨D, k', hDet, hDec⟩ := hBrick M k
  refine ⟨D, k', hDet, fun x => ?_⟩
  obtain ⟨hAcc, hHalt⟩ := hDec x
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hHalt⟩
  · exact (hNP x).mpr
      ((accWithinBool_true_iff).mp (hAcc.mp h))
  · exact hAcc.mpr
      ((accWithinBool_true_iff).mpr ((hNP x).mp h))

/-- With the brick, the classes at `A` coincide: `P^A = NP^A`.
The inclusion `P^A ⊆ NP^A` is File 1's, oracle-generic. -/
theorem pA_eq_npA_of_brick (hBrick : DeciderBrick)
    (L : Language) : InNP A L ↔ InP A L :=
  ⟨collapse_of_brick hBrick L, inP_subset_inNP⟩

/-- The corollary, from the brick, stated exactly: no
relativizing technique separates. A relativizing separation
proof would establish `Sep O` for every oracle `O` by one
argument; at the collapse oracle `A` there is no separation,
so no such argument exists. This is a theorem about a class of
techniques — the collapse-side fence of Track 1. -/
theorem no_relativizing_of_brick (hBrick : DeciderBrick) :
    ¬ RelativizingSeparation := by
  intro h
  obtain ⟨L, hNP, hnP⟩ := h A
  exact hnP (collapse_of_brick hBrick L hNP)

end Worlds
