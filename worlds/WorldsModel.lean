import Mathlib

/-!
# Worlds — Track 1, File 1: the oracle machine model

Worlds Pivot (fired by David, 2026-12-09). This file proves nothing
about separation. It defines, precisely and in-house, the model the
Baker–Gill–Solovay landscape is about:

* an **oracle** is a language over binary strings;
* an **oracle machine** is finite data — a transition TABLE, a list
  of query states, a query table — never an arbitrary function, so
  the machine class is countable and no answer can be smuggled into
  a transition function;
* time is in the model: configurations, single steps, bounded runs,
  and polynomial bounds are all explicit;
* `InP O L` and `InNP O L` are the relativized classes, defined by
  runs within a polynomial bound relative to oracle `O`.

Banked with this file: the deterministic run is a genuine run
(`reach_runDet`), determinism makes runs unique
(`reach_det_unique`), `InP O ⊆ InNP O`, and the two non-degeneracy
witnesses — the universal and empty languages are in `InP O` for
every oracle, by exhibited one-step machines. The oracle theorems
(collapse side, diagonal side, corollary) live in the next files.

Amendment (2026-12-09, on David's word — "no trivial clay
rules"): the class definitions originally quantified over an
arbitrary dominated bound function `p`. That presentation is
harmless for `InP` (sink stability absorbs the slack —
`inP_sem_iff` below is the receipt) but genuinely enlarges
`InNP`: a non-effective bound smuggles non-computable languages
in through the visit window, `InNP O` becomes uncountable while
`InP O` stays countable, and no collapse oracle can exist. The
definitions below therefore use the standard-form bound
`n^k + k` — the classical clocked classes, which are what the
Baker–Gill–Solovay landscape is about. The semantic form of
`InP` is kept as `InPSem`, with the proved equivalence.
-/

namespace Worlds

/-- A language over binary strings. -/
def Language := List Bool → Prop

/-- An oracle: a language presented as its characteristic function. -/
def Oracle := List Bool → Bool

/-- Head moves. -/
inductive Move where
  | left | right | stay
  deriving DecidableEq, Repr

/-- An oracle machine, as finite data.

`table` entries are `(state, read, nextState, write, move)`;
several entries may share a `(state, read)` key — that is
nondeterminism. `queryStates` are states in which the oracle is
consulted on the whole tape; `queryTable` entries are
`(state, answer, nextState)`, first match wins, defaulting to the
reject state. -/
structure OMachine where
  table : List (ℕ × Bool × ℕ × Bool × Move)
  queryStates : List ℕ
  queryTable : List (ℕ × Bool × ℕ)
  acceptState : ℕ
  rejectState : ℕ
  deriving DecidableEq

/-- A configuration: control state, tape, head position. -/
structure Cfg where
  state : ℕ
  tape : List Bool
  head : ℕ
  deriving DecidableEq, Repr

/-- The symbol under the head; off-tape reads blank (`false`). -/
def read (c : Cfg) : Bool := (c.tape.get? c.head).getD false

/-- Writing at position `i`, padding with blanks if `i` is past the
end of the tape. -/
def write (tape : List Bool) (i : ℕ) (b : Bool) : List Bool :=
  (tape ++ List.replicate (i + 1 - tape.length) false).set i b

/-- Moving the head; left at position 0 stays at 0. -/
def moveHead (h : ℕ) : Move → ℕ
  | .left => h - 1
  | .right => h + 1
  | .stay => h

/-- The state entered after oracle state `s` receives answer `b`:
first matching entry of the query table, else the reject state. -/
def afterQuery (M : OMachine) (s : ℕ) (b : Bool) : ℕ :=
  ((M.queryTable.find? (fun e => e.1 == s && e.2.1 == b)).map
    (fun e => e.2.2)).getD M.rejectState

/-- The successors a configuration has through the transition
table alone: one for every entry matching the current
`(state, read)` key. -/
def tableSucc (M : OMachine) (c : Cfg) : List Cfg :=
  M.table.filterMap (fun e =>
    if e.1 = c.state ∧ e.2.1 = read c then
      some { state := e.2.2.1, tape := write c.tape c.head e.2.2.2.1,
             head := moveHead c.head e.2.2.2.2 }
    else none)

/-- One-step successors of a configuration. In a query state the
oracle is consulted on the whole tape, the answer bit replaces the
tape, and the head resets. Otherwise the successors are the table
successors; if there are none, the machine is frozen and the only
successor is the configuration itself. The successor list is
therefore never empty. -/
def succ (O : Oracle) (M : OMachine) (c : Cfg) : List Cfg :=
  if c.state ∈ M.queryStates then
    let b := O c.tape
    [{ state := afterQuery M c.state b, tape := [b], head := 0 }]
  else if (tableSucc M c).isEmpty then [c]
  else tableSucc M c

theorem succ_ne_nil (O : Oracle) (M : OMachine) (c : Cfg) :
    succ O M c ≠ [] := by
  by_cases hq : c.state ∈ M.queryStates
  · unfold succ
    rw [if_pos hq]
    simp
  · unfold succ
    rw [if_neg hq]
    by_cases he : (tableSucc M c).isEmpty
    · rw [if_pos he]
      simp
    · rw [if_neg he]
      intro hcon
      rw [hcon] at he
      simp at he

/-- The deterministic step: the first successor, or the
configuration itself if there were none (there never are). -/
def stepDet (O : Oracle) (M : OMachine) (c : Cfg) : Cfg :=
  (succ O M c).head?.getD c

theorem stepDet_mem_succ (O : Oracle) (M : OMachine) (c : Cfg) :
    stepDet O M c ∈ succ O M c := by
  cases hl : succ O M c with
  | nil => exact absurd hl (succ_ne_nil O M c)
  | cons a l =>
      have hsd : stepDet O M c = a := by simp [stepDet, hl]
      rw [hsd]
      exact List.mem_cons_self a l

/-- The deterministic run: the configuration reached after `t`
steps, peeling the first step. -/
def runDet (O : Oracle) (M : OMachine) : Cfg → ℕ → Cfg
  | c, 0 => c
  | c, t + 1 => runDet O M (stepDet O M c) t

/-- Bounded reachability: `Reach O M c c' t` — `c'` is reachable
from `c` in exactly `t` steps. -/
inductive Reach (O : Oracle) (M : OMachine) : Cfg → Cfg → ℕ → Prop where
  | zero (c : Cfg) : Reach O M c c 0
  | succ {c₁ c₂ c₃ : Cfg} {t : ℕ} :
      c₂ ∈ succ O M c₁ → Reach O M c₂ c₃ t → Reach O M c₁ c₃ (t + 1)

theorem reach_runDet (O : Oracle) (M : OMachine) (c : Cfg) (t : ℕ) :
    Reach O M c (runDet O M c t) t := by
  induction t generalizing c with
  | zero => exact Reach.zero c
  | succ t ih =>
      have h := ih (c := stepDet O M c)
      exact Reach.succ (stepDet_mem_succ O M c) h

/-- Determinism of a machine, as the properties the class
definitions rely on: every configuration has at most one successor
relative to every oracle, and the accept and reject states are
sinks for the state component of the deterministic step. -/
structure Det (M : OMachine) : Prop where
  single : ∀ (O : Oracle) (c : Cfg), (succ O M c).length ≤ 1
  acceptSink : ∀ (O : Oracle) (c : Cfg), c.state = M.acceptState →
    (stepDet O M c).state = M.acceptState
  rejectSink : ∀ (O : Oracle) (c : Cfg), c.state = M.rejectState →
    (stepDet O M c).state = M.rejectState

theorem stepDet_eq_of_mem {M : OMachine} {O : Oracle} (hDet : Det M)
    {c c' : Cfg} (h : c' ∈ succ O M c) : stepDet O M c = c' := by
  have hlen := hDet.single O c
  cases hl : succ O M c with
  | nil => simp [hl] at h
  | cons a l =>
      have hl' : l = [] := by
        rw [hl] at hlen
        simp only [List.length_cons] at hlen
        cases l with
        | nil => rfl
        | cons b l' => simp at hlen
      subst hl'
      rw [hl] at h
      simp only [List.mem_singleton] at h
      have hsd : stepDet O M c = a := by simp [stepDet, hl]
      rw [hsd]
      exact h.symm

/-- The deterministic run, peeling the first step: the
configuration after `t + 1` steps is the run of `t` steps from the
first step's landing. (The defining equation of `runDet`, proved
by induction because the equation compiler does not unfold it
definitionally.) -/
theorem runDet_step (O : Oracle) (M : OMachine) (c : Cfg) (t : ℕ) :
    runDet O M c (t + 1) = runDet O M (stepDet O M c) t := by
  induction t generalizing c with
  | zero => rfl
  | succ _t ih => exact ih (c := stepDet O M c)

theorem reach_det_unique {M : OMachine} {O : Oracle} (hDet : Det M)
    {c c' : Cfg} {t : ℕ} (h : Reach O M c c' t) :
    c' = runDet O M c t := by
  induction h with
  | zero => rfl
  | succ hstep _ ih =>
      rw [ih, runDet_step, stepDet_eq_of_mem hDet hstep]

/-- The deterministic run, one step at the end: the configuration
after `t + 1` steps is the deterministic step of the configuration
after `t` steps. -/
theorem runDet_succ (O : Oracle) (M : OMachine) (c : Cfg) (t : ℕ) :
    runDet O M c (t + 1) = stepDet O M (runDet O M c t) := by
  induction t generalizing c with
  | zero => rfl
  | succ _t ih => exact ih (c := stepDet O M c)

theorem runDet_accept_stable (M : OMachine) (hDet : Det M)
    (O : Oracle) (c : Cfg) (t s : ℕ) :
    (runDet O M c t).state = M.acceptState →
    (runDet O M c (t + s)).state = M.acceptState := by
  intro h
  induction s with
  | zero => simpa using h
  | succ s ih =>
      have hstep : (runDet O M c (t + (s + 1))).state
          = (stepDet O M (runDet O M c (t + s))).state := by
        congr 1
        rw [show t + (s + 1) = (t + s) + 1 from by omega, runDet_succ]
      rw [hstep]
      exact hDet.acceptSink O _ ih

theorem runDet_reject_stable (M : OMachine) (hDet : Det M)
    (O : Oracle) (c : Cfg) (t s : ℕ) :
    (runDet O M c t).state = M.rejectState →
    (runDet O M c (t + s)).state = M.rejectState := by
  intro h
  induction s with
  | zero => simpa using h
  | succ s ih =>
      have hstep : (runDet O M c (t + (s + 1))).state
          = (stepDet O M (runDet O M c (t + s))).state := by
        congr 1
        rw [show t + (s + 1) = (t + s) + 1 from by omega, runDet_succ]
      rw [hstep]
      exact hDet.rejectSink O _ ih

/-- Once a deterministic run has reached a sink state (accept or
reject), its state never changes again. -/
theorem runDet_state_stable_of_sink (M : OMachine) (hDet : Det M)
    (O : Oracle) (c : Cfg) (t s : ℕ)
    (h : (runDet O M c t).state = M.acceptState ∨
         (runDet O M c t).state = M.rejectState) :
    (runDet O M c (t + s)).state = (runDet O M c t).state := by
  rcases h with h | h
  · rw [runDet_accept_stable M hDet O c t s h, h]
  · rw [runDet_reject_stable M hDet O c t s h, h]

/-- A polynomial bound, in the house form: dominated by `n^k + k`
for some fixed `k`. -/
def PolyBound (p : ℕ → ℕ) : Prop := ∃ k, ∀ n, p n ≤ n ^ k + k

/-- The initial configuration on input `x`: start state 0, the
input on the tape, head at 0. -/
def init (x : List Bool) : Cfg := { state := 0, tape := x, head := 0 }

/-- The semantic form of `InP`: a deterministic machine with an
arbitrary dominated bound function. Kept on record because
`inP_sem_iff` proves the deterministic class does not move when
the bound is put in standard form — sink stability absorbs any
slack. -/
def InPSem (O : Oracle) (L : Language) : Prop :=
  ∃ (M : OMachine) (p : ℕ → ℕ), Det M ∧ PolyBound p ∧
    ∀ x, ((runDet O M (init x) (p x.length)).state = M.acceptState ↔ L x) ∧
      ((runDet O M (init x) (p x.length)).state = M.acceptState ∨
       (runDet O M (init x) (p x.length)).state = M.rejectState)

/-- `L ∈ InNP O`: some oracle machine has, for every input, an
accepting run within the standard polynomial bound `n^k + k`
exactly on the members of `L`. -/
def InNP (O : Oracle) (L : Language) : Prop :=
  ∃ (M : OMachine) (k : ℕ),
    ∀ x, (L x ↔ ∃ t ≤ x.length ^ k + k, ∃ c, Reach O M (init x) c t ∧
      c.state = M.acceptState)

/-- `L ∈ InP O`: some deterministic oracle machine halts in the
accept or reject state at the standard polynomial bound `n^k + k`
on every input, accepting exactly the members of `L`. -/
def InP (O : Oracle) (L : Language) : Prop :=
  ∃ (M : OMachine) (k : ℕ), Det M ∧
    ∀ x, ((runDet O M (init x) (x.length ^ k + k)).state
        = M.acceptState ↔ L x) ∧
      ((runDet O M (init x) (x.length ^ k + k)).state = M.acceptState ∨
       (runDet O M (init x) (x.length ^ k + k)).state = M.rejectState)

theorem inP_subset_inNP {O : Oracle} {L : Language} (h : InP O L) :
    InNP O L := by
  obtain ⟨M, k, hDet, hDec⟩ := h
  refine ⟨M, k, fun x => ?_⟩
  obtain ⟨hAcc, _hHalt⟩ := hDec x
  constructor
  · intro hx
    have hstate : (runDet O M (init x) (x.length ^ k + k)).state
        = M.acceptState := hAcc.mpr hx
    exact ⟨x.length ^ k + k, le_refl _,
      runDet O M (init x) (x.length ^ k + k),
      reach_runDet O M (init x) (x.length ^ k + k), hstate⟩
  · rintro ⟨t, ht, c, hreach, hstate⟩
    have huniq : c = runDet O M (init x) t := reach_det_unique hDet hreach
    have hstab : (runDet O M (init x) (t + (x.length ^ k + k - t))).state
        = M.acceptState :=
      runDet_accept_stable M hDet O (init x) t _ (by
        rw [← huniq]; exact hstate)
    have hbound : t + (x.length ^ k + k - t) = x.length ^ k + k := by omega
    rw [hbound] at hstab
    exact hAcc.mp hstab

/-- The amendment's receipt for the deterministic class: putting
the bound in standard form does not change `InP`. One direction
is the standard bound itself, a dominated function; the other
uses sink stability — a decider inspected at a dominated bound
`p n ≤ n^k + k` that lands in a sink shows the same state at
`n^k + k`. -/
theorem inP_sem_iff {O : Oracle} {L : Language} :
    InPSem O L ↔ InP O L := by
  constructor
  · rintro ⟨M, p, hDet, ⟨k, hk⟩, hDec⟩
    refine ⟨M, k, hDet, fun x => ?_⟩
    obtain ⟨hAcc, hHalt⟩ := hDec x
    have hstab : (runDet O M (init x) (x.length ^ k + k)).state
        = (runDet O M (init x) (p x.length)).state := by
      have hsplit : x.length ^ k + k
          = p x.length + (x.length ^ k + k - p x.length) := by
        have hle := hk x.length
        omega
      rw [hsplit]
      exact runDet_state_stable_of_sink M hDet O (init x) (p x.length) _
        hHalt
    constructor
    · constructor
      · intro h
        rw [hstab] at h
        exact hAcc.mp h
      · intro h
        have h' := hAcc.mpr h
        rwa [← hstab] at h'
    · rw [hstab]
      exact hHalt
  · rintro ⟨M, k, hDet, hDec⟩
    exact ⟨M, fun n => n ^ k + k, hDet, ⟨k, fun n => le_refl _⟩, hDec⟩

/-- The universal language: every string is a member. -/
def univLang : Language := fun _ => True

/-- The empty language: no string is a member. -/
def emptyLang : Language := fun _ => False

/-- The one-step accept-everything machine: from the start state,
either symbol goes to the accept state, which is a sink. -/
def acceptMachine : OMachine where
  table := [(0, false, 1, false, Move.stay), (0, true, 1, true, Move.stay),
            (1, false, 1, false, Move.stay), (1, true, 1, true, Move.stay)]
  queryStates := []
  queryTable := []
  acceptState := 1
  rejectState := 2

/-- The one-step reject-everything machine: mirror of
`acceptMachine`. -/
def rejectMachine : OMachine where
  table := [(0, false, 2, false, Move.stay), (0, true, 2, true, Move.stay),
            (2, false, 2, false, Move.stay), (2, true, 2, true, Move.stay)]
  queryStates := []
  queryTable := []
  acceptState := 1
  rejectState := 2

/-- Helper: a filterMap that keeps `f e` exactly on the elements
satisfying `p` has the length of the filter. -/
theorem length_filterMap_if {α β : Type} {l : List α} {p : α → Prop}
    [DecidablePred p] {f : α → β} :
    (l.filterMap (fun e => if p e then some (f e) else none)).length
      = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : p a <;> simp [h, ih]

/-- Helper: a filter over a duplicate-free list has length at most
one if any two elements passing it are equal. -/
theorem length_filter_le_one_of {α : Type} {l : List α} {p : α → Prop}
    [DecidablePred p] (hN : l.Nodup)
    (h : ∀ e₁ ∈ l, ∀ e₂ ∈ l, p e₁ → p e₂ → e₁ = e₂) :
    (l.filter p).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hN
      by_cases ha : p a
      · have hempty : (l.filter p) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro b hb
          rw [List.mem_filter] at hb
          have hab : a = b :=
            h a (by simp) b (List.mem_cons_of_mem a hb.1) ha
              (of_decide_eq_true hb.2)
          exact hN.1 (hab ▸ hb.1)
        simp [List.filter_cons, ha, hempty]
      · have hle := ih hN.2 (fun e₁ h₁ e₂ h₂ hp₁ hp₂ =>
          h e₁ (List.mem_cons_of_mem a h₁) e₂ (List.mem_cons_of_mem a h₂)
            hp₁ hp₂)
        simp [List.filter_cons, ha]
        exact hle

/-- The table successors of any machine whose table has distinct
keys number at most one. -/
theorem tableSucc_length_le_one {M : OMachine}
    (hN : M.table.Nodup)
    (hkey : ∀ e₁ ∈ M.table, ∀ e₂ ∈ M.table,
      e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂)
    (c : Cfg) : (tableSucc M c).length ≤ 1 := by
  unfold tableSucc
  rw [length_filterMap_if]
  apply length_filter_le_one_of hN
  intro e₁ h₁ e₂ h₂ hp₁ hp₂
  exact hkey e₁ h₁ e₂ h₂
    (hp₁.1.trans hp₂.1.symm) (hp₁.2.trans hp₂.2.symm)

theorem acceptMachine_table_nodup : acceptMachine.table.Nodup := by
  decide

theorem acceptMachine_table_keyuniq :
    ∀ e₁ ∈ acceptMachine.table, ∀ e₂ ∈ acceptMachine.table,
      e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
  intro e₁ h₁ e₂ h₂ hk₁ hk₂
  simp only [acceptMachine, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (hk₂) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₂) (by decide)
  · rfl
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · rfl
  · exact absurd (hk₂) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₂) (by decide)
  · rfl

theorem rejectMachine_table_nodup : rejectMachine.table.Nodup := by
  decide

theorem rejectMachine_table_keyuniq :
    ∀ e₁ ∈ rejectMachine.table, ∀ e₂ ∈ rejectMachine.table,
      e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
  intro e₁ h₁ e₂ h₂ hk₁ hk₂
  simp only [rejectMachine, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (hk₂) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₂) (by decide)
  · rfl
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · rfl
  · exact absurd (hk₂) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₁) (by decide)
  · exact absurd (hk₂) (by decide)
  · rfl

/-- Successor computation for a machine with no query states: the
successors are the table successors, or the frozen configuration
when there are none. -/
theorem succ_of_no_query {O : Oracle} {M : OMachine} {c : Cfg}
    (hq : c.state ∉ M.queryStates) :
    succ O M c = if (tableSucc M c).isEmpty then [c] else tableSucc M c := by
  unfold succ
  rw [if_neg hq]

theorem acceptMachine_succ_length (O : Oracle) (c : Cfg) :
    (succ O acceptMachine c).length ≤ 1 := by
  have hq : c.state ∉ acceptMachine.queryStates := by
    simp [acceptMachine]
  rw [succ_of_no_query hq]
  by_cases he : (tableSucc acceptMachine c).isEmpty
  · rw [if_pos he]
    simp
  · rw [if_neg he]
    exact tableSucc_length_le_one acceptMachine_table_nodup
      acceptMachine_table_keyuniq c

theorem rejectMachine_succ_length (O : Oracle) (c : Cfg) :
    (succ O rejectMachine c).length ≤ 1 := by
  have hq : c.state ∉ rejectMachine.queryStates := by
    simp [rejectMachine]
  rw [succ_of_no_query hq]
  by_cases he : (tableSucc rejectMachine c).isEmpty
  · rw [if_pos he]
    simp
  · rw [if_neg he]
    exact tableSucc_length_le_one rejectMachine_table_nodup
      rejectMachine_table_keyuniq c

/-- Table computation, accept machine from its accept state: the
single matching entry fires. -/
theorem tableSucc_acceptMachine_of_state_one (c : Cfg)
    (hc : c.state = 1) (hb : read c = false) :
    tableSucc acceptMachine c
      = [{ state := 1, tape := write c.tape c.head false,
           head := c.head }] := by
  unfold tableSucc acceptMachine
  rw [hc, hb]
  rfl

theorem tableSucc_acceptMachine_of_state_one_true (c : Cfg)
    (hc : c.state = 1) (hb : read c = true) :
    tableSucc acceptMachine c
      = [{ state := 1, tape := write c.tape c.head true,
           head := c.head }] := by
  unfold tableSucc acceptMachine
  rw [hc, hb]
  rfl

/-- Table computation, accept machine from its reject state: no
entry matches, the table successors are empty. -/
theorem tableSucc_acceptMachine_of_state_two (c : Cfg)
    (hc : c.state = 2) :
    tableSucc acceptMachine c = [] := by
  unfold tableSucc acceptMachine
  rw [hc]
  cases _hb : read c <;> rfl

/-- Table computation, reject machine from its reject state. -/
theorem tableSucc_rejectMachine_of_state_two (c : Cfg)
    (hc : c.state = 2) (hb : read c = false) :
    tableSucc rejectMachine c
      = [{ state := 2, tape := write c.tape c.head false,
           head := c.head }] := by
  unfold tableSucc rejectMachine
  rw [hc, hb]
  rfl

theorem tableSucc_rejectMachine_of_state_two_true (c : Cfg)
    (hc : c.state = 2) (hb : read c = true) :
    tableSucc rejectMachine c
      = [{ state := 2, tape := write c.tape c.head true,
           head := c.head }] := by
  unfold tableSucc rejectMachine
  rw [hc, hb]
  rfl

/-- Table computation, reject machine from its accept state: no
entry matches. -/
theorem tableSucc_rejectMachine_of_state_one (c : Cfg)
    (hc : c.state = 1) :
    tableSucc rejectMachine c = [] := by
  unfold tableSucc rejectMachine
  rw [hc]
  cases _hb : read c <;> rfl

/-- The deterministic step of the accept machine from its accept
state stays in the accept state. -/
theorem acceptMachine_acceptSink (O : Oracle) (c : Cfg)
    (hc : c.state = acceptMachine.acceptState) :
    (stepDet O acceptMachine c).state = acceptMachine.acceptState := by
  have hc1 : c.state = 1 := hc
  have hq : c.state ∉ acceptMachine.queryStates := by
    simp [acceptMachine]
  cases hb : read c with
  | false =>
      have hts := tableSucc_acceptMachine_of_state_one c hc1 hb
      have hsucc : succ O acceptMachine c
          = [{ state := 1, tape := write c.tape c.head false,
               head := c.head }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl
  | true =>
      have hts := tableSucc_acceptMachine_of_state_one_true c hc1 hb
      have hsucc : succ O acceptMachine c
          = [{ state := 1, tape := write c.tape c.head true,
               head := c.head }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl

/-- The deterministic step of the accept machine from its reject
state stays in the reject state (frozen). -/
theorem acceptMachine_rejectSink (O : Oracle) (c : Cfg)
    (hc : c.state = acceptMachine.rejectState) :
    (stepDet O acceptMachine c).state = acceptMachine.rejectState := by
  have hc2 : c.state = 2 := hc
  have hq : c.state ∉ acceptMachine.queryStates := by
    simp [acceptMachine]
  have hts := tableSucc_acceptMachine_of_state_two c hc2
  have hsucc : succ O acceptMachine c = [c] := by
    rw [succ_of_no_query hq, if_pos (by rw [hts]; simp)]
  unfold stepDet
  rw [hsucc]
  simp [stepDet, hsucc, hc]

/-- The deterministic step of the reject machine from its accept
state stays in the accept state (frozen). -/
theorem rejectMachine_acceptSink (O : Oracle) (c : Cfg)
    (hc : c.state = rejectMachine.acceptState) :
    (stepDet O rejectMachine c).state = rejectMachine.acceptState := by
  have hc1 : c.state = 1 := hc
  have hq : c.state ∉ rejectMachine.queryStates := by
    simp [rejectMachine]
  have hts := tableSucc_rejectMachine_of_state_one c hc1
  have hsucc : succ O rejectMachine c = [c] := by
    rw [succ_of_no_query hq, if_pos (by rw [hts]; simp)]
  unfold stepDet
  rw [hsucc]
  simp [stepDet, hsucc, hc]

/-- The deterministic step of the reject machine from its reject
state stays in the reject state. -/
theorem rejectMachine_rejectSink (O : Oracle) (c : Cfg)
    (hc : c.state = rejectMachine.rejectState) :
    (stepDet O rejectMachine c).state = rejectMachine.rejectState := by
  have hc2 : c.state = 2 := hc
  have hq : c.state ∉ rejectMachine.queryStates := by
    simp [rejectMachine]
  cases hb : read c with
  | false =>
      have hts := tableSucc_rejectMachine_of_state_two c hc2 hb
      have hsucc : succ O rejectMachine c
          = [{ state := 2, tape := write c.tape c.head false,
               head := c.head }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl
  | true =>
      have hts := tableSucc_rejectMachine_of_state_two_true c hc2 hb
      have hsucc : succ O rejectMachine c
          = [{ state := 2, tape := write c.tape c.head true,
               head := c.head }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl

theorem acceptMachine_det : Det acceptMachine :=
  ⟨acceptMachine_succ_length, acceptMachine_acceptSink,
   acceptMachine_rejectSink⟩

theorem rejectMachine_det : Det rejectMachine :=
  ⟨rejectMachine_succ_length, rejectMachine_acceptSink,
   rejectMachine_rejectSink⟩

/-- Table computation, accept machine from the initial
configuration: the start entry fires toward the accept state. -/
theorem tableSucc_acceptMachine_init (x : List Bool)
    (hb : read (init x) = false) :
    tableSucc acceptMachine (init x)
      = [{ state := 1, tape := write x 0 false, head := 0 }] := by
  unfold tableSucc acceptMachine
  have h0 : (init x).state = 0 := rfl
  have ht : (init x).tape = x := rfl
  have hh : (init x).head = 0 := rfl
  rw [h0, ht, hh, hb]
  rfl

theorem tableSucc_acceptMachine_init_true (x : List Bool)
    (hb : read (init x) = true) :
    tableSucc acceptMachine (init x)
      = [{ state := 1, tape := write x 0 true, head := 0 }] := by
  unfold tableSucc acceptMachine
  have h0 : (init x).state = 0 := rfl
  have ht : (init x).tape = x := rfl
  have hh : (init x).head = 0 := rfl
  rw [h0, ht, hh, hb]
  rfl

/-- Table computation, reject machine from the initial
configuration. -/
theorem tableSucc_rejectMachine_init (x : List Bool)
    (hb : read (init x) = false) :
    tableSucc rejectMachine (init x)
      = [{ state := 2, tape := write x 0 false, head := 0 }] := by
  unfold tableSucc rejectMachine
  have h0 : (init x).state = 0 := rfl
  have ht : (init x).tape = x := rfl
  have hh : (init x).head = 0 := rfl
  rw [h0, ht, hh, hb]
  rfl

theorem tableSucc_rejectMachine_init_true (x : List Bool)
    (hb : read (init x) = true) :
    tableSucc rejectMachine (init x)
      = [{ state := 2, tape := write x 0 true, head := 0 }] := by
  unfold tableSucc rejectMachine
  have h0 : (init x).state = 0 := rfl
  have ht : (init x).tape = x := rfl
  have hh : (init x).head = 0 := rfl
  rw [h0, ht, hh, hb]
  rfl

theorem acceptMachine_step_init (O : Oracle) (x : List Bool) :
    (stepDet O acceptMachine (init x)).state = 1 := by
  have hq : (init x).state ∉ acceptMachine.queryStates := by
    simp [acceptMachine, init]
  cases hb : read (init x) with
  | false =>
      have hts := tableSucc_acceptMachine_init x hb
      have hsucc : succ O acceptMachine (init x)
          = [{ state := 1, tape := write x 0 false, head := 0 }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl
  | true =>
      have hts := tableSucc_acceptMachine_init_true x hb
      have hsucc : succ O acceptMachine (init x)
          = [{ state := 1, tape := write x 0 true, head := 0 }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl

theorem rejectMachine_step_init (O : Oracle) (x : List Bool) :
    (stepDet O rejectMachine (init x)).state = 2 := by
  have hq : (init x).state ∉ rejectMachine.queryStates := by
    simp [rejectMachine, init]
  cases hb : read (init x) with
  | false =>
      have hts := tableSucc_rejectMachine_init x hb
      have hsucc : succ O rejectMachine (init x)
          = [{ state := 2, tape := write x 0 false, head := 0 }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl
  | true =>
      have hts := tableSucc_rejectMachine_init_true x hb
      have hsucc : succ O rejectMachine (init x)
          = [{ state := 2, tape := write x 0 true, head := 0 }] := by
        rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
      unfold stepDet
      rw [hsucc]
      rfl

/-- Non-degeneracy witness, accept side: the universal language is
in `InP O` for every oracle. -/
theorem univ_mem_inP (O : Oracle) : InP O univLang := by
  refine ⟨acceptMachine, 0, acceptMachine_det, fun x => ?_⟩
  have hb : x.length ^ 0 + 0 = 1 := by simp
  have hstep : runDet O acceptMachine (init x) 1
      = stepDet O acceptMachine (init x) := rfl
  rw [hb, hstep]
  have h1 := acceptMachine_step_init O x
  refine ⟨⟨?_, ?_⟩, Or.inl h1⟩
  · intro _
    exact True.intro
  · intro _
    exact h1

/-- Non-degeneracy witness, reject side: the empty language is in
`InP O` for every oracle. -/
theorem empty_mem_inP (O : Oracle) : InP O emptyLang := by
  refine ⟨rejectMachine, 0, rejectMachine_det, fun x => ?_⟩
  have hb : x.length ^ 0 + 0 = 1 := by simp
  have hstep : runDet O rejectMachine (init x) 1
      = stepDet O rejectMachine (init x) := rfl
  rw [hb, hstep]
  have h2 := rejectMachine_step_init O x
  have hne : (stepDet O rejectMachine (init x)).state
      ≠ rejectMachine.acceptState := by
    rw [h2]
    decide
  refine ⟨⟨?_, ?_⟩, Or.inr h2⟩
  · intro h
    exact absurd h hne
  · intro h
    exact h.elim

/-- The separation statement relative to an oracle: some language
is in `InNP O` but not in `InP O`. -/
def Sep (O : Oracle) : Prop := ∃ L, InNP O L ∧ ¬ InP O L

/-- What a relativizing separation proof would have to establish:
separation relative to *every* oracle, by one argument that works
unchanged in all oracle worlds. Track 1's corollary (File 4) is
that this statement is false. -/
def RelativizingSeparation : Prop := ∀ O, Sep O

end Worlds
