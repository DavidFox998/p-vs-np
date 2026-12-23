import WorldsTableau

/-!
# Worlds — Track 1, the MACHINE TOOLKIT, layer 1: composition and the scanner

Built under David's gadget fire (2026-12-11, "Lets build
the gadget"). The gadget's only viable route is the tableau
of an evaluator machine — a machine that evaluates QBF
strings, never queries, and whose run is proved — so the
gadget stands on a verified way to exhibit machines with
proved runs. This file is that foundation's first layer.

A correction to the tableau layer-1 report, banked here:
File 1 already constructs two machines with run proofs —
`acceptMachine` and `rejectMachine`, deciding the two
trivial languages. What the track lacked is not the
technique but its scale: composition, and a machine that
computes something input-dependent with its whole run
characterized. This layer supplies both.

## What is proved in this layer

* `runDet_add` — the sequencing law for deterministic
  runs: running `s + t` steps is running `s` steps and then
  `t` more from where the first run landed. Every staged
  machine construction composes through this.
* `scanMachine` — the scanner: it walks the tape rightward
  and accepts at the first `true` cell. Deterministic
  (`scanMachine_det`, by File 1's own `tableSucc` length
  machinery), with its step computed in all six
  (state, read) cases.
* The scanner's complete run characterization:
  `scanMachine_runDet_no_true` (after `t` steps with no
  `true` in the first `t` cells: still scanning, head at
  `t`, and the tape reads exactly as the input does), and
  `scanMachine_runDet_state_iff` (the state at time `t` is
  the accept state iff some cell before `t` is `true`).

## What remains on the gadget's path

The evaluator machine (a machine whose proved behavior is
`evalQ` on the decoded input) is the next system; the
oracle-free tableau over it comes after; the gadget is
that tableau's correctness instantiated at the evaluator.
The decider's machines continue on this same toolkit.
Nothing in this file discharges any part of File 2; the
collapse side of Track 1 is still conditional, exactly as
banked. No separation claim; no claim `SAT ∉ P`.
-/

namespace Worlds

/-- The sequencing law for deterministic runs: `s + t`
steps from `c` is `t` steps from where `s` steps land. -/
theorem runDet_add (O : Oracle) (M : OMachine) (c : Cfg)
    (s t : ℕ) :
    runDet O M c (s + t) = runDet O M (runDet O M c s) t := by
  induction s generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ s ih =>
      rw [show (s + 1) + t = (s + t) + 1 from by omega,
        runDet_step, runDet_step]
      exact ih _

/-- The scanner: walk right over the tape; accept at the
first `true` cell. State 0 scans, state 1 accepts (sink),
state 2 rejects (sink, unreached from the start state). -/
def scanMachine : OMachine where
  table := [(0, false, 0, false, Move.right),
            (0, true, 1, true, Move.stay),
            (1, false, 1, false, Move.stay),
            (1, true, 1, true, Move.stay),
            (2, false, 2, false, Move.stay),
            (2, true, 2, true, Move.stay)]
  queryStates := []
  queryTable := []
  acceptState := 1
  rejectState := 2

theorem scanMachine_table_nodup : scanMachine.table.Nodup := by
  decide

theorem scanMachine_table_keyuniq :
    ∀ e₁ ∈ scanMachine.table, ∀ e₂ ∈ scanMachine.table,
      e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
  decide

theorem scanMachine_succ_length (O : Oracle) (c : Cfg) :
    (succ O scanMachine c).length ≤ 1 := by
  have hq : c.state ∉ scanMachine.queryStates := by
    simp [scanMachine]
  rw [succ_of_no_query hq]
  by_cases he : (tableSucc scanMachine c).isEmpty
  · rw [if_pos he]
    simp
  · rw [if_neg he]
    exact tableSucc_length_le_one scanMachine_table_nodup
      scanMachine_table_keyuniq c

theorem tableSucc_scanMachine_zero_false (c : Cfg)
    (hc : c.state = 0) (hb : read c = false) :
    tableSucc scanMachine c
      = [{ state := 0, tape := write c.tape c.head false,
           head := c.head + 1 }] := by
  unfold tableSucc scanMachine
  rw [hc, hb]
  rfl

theorem tableSucc_scanMachine_zero_true (c : Cfg)
    (hc : c.state = 0) (hb : read c = true) :
    tableSucc scanMachine c
      = [{ state := 1, tape := write c.tape c.head true,
           head := c.head }] := by
  unfold tableSucc scanMachine
  rw [hc, hb]
  rfl

theorem tableSucc_scanMachine_one_false (c : Cfg)
    (hc : c.state = 1) (hb : read c = false) :
    tableSucc scanMachine c
      = [{ state := 1, tape := write c.tape c.head false,
           head := c.head }] := by
  unfold tableSucc scanMachine
  rw [hc, hb]
  rfl

theorem tableSucc_scanMachine_one_true (c : Cfg)
    (hc : c.state = 1) (hb : read c = true) :
    tableSucc scanMachine c
      = [{ state := 1, tape := write c.tape c.head true,
           head := c.head }] := by
  unfold tableSucc scanMachine
  rw [hc, hb]
  rfl

theorem tableSucc_scanMachine_two_false (c : Cfg)
    (hc : c.state = 2) (hb : read c = false) :
    tableSucc scanMachine c
      = [{ state := 2, tape := write c.tape c.head false,
           head := c.head }] := by
  unfold tableSucc scanMachine
  rw [hc, hb]
  rfl

theorem tableSucc_scanMachine_two_true (c : Cfg)
    (hc : c.state = 2) (hb : read c = true) :
    tableSucc scanMachine c
      = [{ state := 2, tape := write c.tape c.head true,
           head := c.head }] := by
  unfold tableSucc scanMachine
  rw [hc, hb]
  rfl

theorem scanMachine_stepDet_zero_false (O : Oracle) (c : Cfg)
    (hc : c.state = 0) (hb : read c = false) :
    stepDet O scanMachine c
      = { state := 0, tape := write c.tape c.head false,
          head := c.head + 1 } := by
  have hq : c.state ∉ scanMachine.queryStates := by
    simp [scanMachine]
  have hts := tableSucc_scanMachine_zero_false c hc hb
  have hsucc : succ O scanMachine c
      = [{ state := 0, tape := write c.tape c.head false,
           head := c.head + 1 }] := by
    rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
  unfold stepDet
  rw [hsucc]
  rfl

theorem scanMachine_stepDet_zero_true (O : Oracle) (c : Cfg)
    (hc : c.state = 0) (hb : read c = true) :
    stepDet O scanMachine c
      = { state := 1, tape := write c.tape c.head true,
          head := c.head } := by
  have hq : c.state ∉ scanMachine.queryStates := by
    simp [scanMachine]
  have hts := tableSucc_scanMachine_zero_true c hc hb
  have hsucc : succ O scanMachine c
      = [{ state := 1, tape := write c.tape c.head true,
           head := c.head }] := by
    rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
  unfold stepDet
  rw [hsucc]
  rfl

theorem scanMachine_stepDet_one_false (O : Oracle) (c : Cfg)
    (hc : c.state = 1) (hb : read c = false) :
    stepDet O scanMachine c
      = { state := 1, tape := write c.tape c.head false,
          head := c.head } := by
  have hq : c.state ∉ scanMachine.queryStates := by
    simp [scanMachine]
  have hts := tableSucc_scanMachine_one_false c hc hb
  have hsucc : succ O scanMachine c
      = [{ state := 1, tape := write c.tape c.head false,
           head := c.head }] := by
    rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
  unfold stepDet
  rw [hsucc]
  rfl

theorem scanMachine_stepDet_one_true (O : Oracle) (c : Cfg)
    (hc : c.state = 1) (hb : read c = true) :
    stepDet O scanMachine c
      = { state := 1, tape := write c.tape c.head true,
          head := c.head } := by
  have hq : c.state ∉ scanMachine.queryStates := by
    simp [scanMachine]
  have hts := tableSucc_scanMachine_one_true c hc hb
  have hsucc : succ O scanMachine c
      = [{ state := 1, tape := write c.tape c.head true,
           head := c.head }] := by
    rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
  unfold stepDet
  rw [hsucc]
  rfl

theorem scanMachine_stepDet_two_false (O : Oracle) (c : Cfg)
    (hc : c.state = 2) (hb : read c = false) :
    stepDet O scanMachine c
      = { state := 2, tape := write c.tape c.head false,
          head := c.head } := by
  have hq : c.state ∉ scanMachine.queryStates := by
    simp [scanMachine]
  have hts := tableSucc_scanMachine_two_false c hc hb
  have hsucc : succ O scanMachine c
      = [{ state := 2, tape := write c.tape c.head false,
           head := c.head }] := by
    rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
  unfold stepDet
  rw [hsucc]
  rfl

theorem scanMachine_stepDet_two_true (O : Oracle) (c : Cfg)
    (hc : c.state = 2) (hb : read c = true) :
    stepDet O scanMachine c
      = { state := 2, tape := write c.tape c.head true,
          head := c.head } := by
  have hq : c.state ∉ scanMachine.queryStates := by
    simp [scanMachine]
  have hts := tableSucc_scanMachine_two_true c hc hb
  have hsucc : succ O scanMachine c
      = [{ state := 2, tape := write c.tape c.head true,
           head := c.head }] := by
    rw [succ_of_no_query hq, if_neg (by rw [hts]; simp), hts]
  unfold stepDet
  rw [hsucc]
  rfl

theorem scanMachine_acceptSink (O : Oracle) (c : Cfg)
    (hc : c.state = scanMachine.acceptState) :
    (stepDet O scanMachine c).state = scanMachine.acceptState := by
  have hc1 : c.state = 1 := hc
  cases hb : read c with
  | false => rw [scanMachine_stepDet_one_false O c hc1 hb]; rfl
  | true => rw [scanMachine_stepDet_one_true O c hc1 hb]; rfl

theorem scanMachine_rejectSink (O : Oracle) (c : Cfg)
    (hc : c.state = scanMachine.rejectState) :
    (stepDet O scanMachine c).state = scanMachine.rejectState := by
  have hc2 : c.state = 2 := hc
  cases hb : read c with
  | false => rw [scanMachine_stepDet_two_false O c hc2 hb]; rfl
  | true => rw [scanMachine_stepDet_two_true O c hc2 hb]; rfl

theorem scanMachine_det : Det scanMachine :=
  ⟨scanMachine_succ_length, scanMachine_acceptSink,
   scanMachine_rejectSink⟩

/-- A block of `false` cells reads `false` at every
position, in range or off the end. -/
theorem getD_replicate_false (m p : ℕ) :
    ((List.replicate m false).get? p).getD false = false := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
      cases p with
      | zero => rfl
      | succ p => exact ih p

/-- Appending a block of `false` cells does not change
what a tape reads anywhere. -/
theorem getD_append_replicate_false (T : List Bool) (m p : ℕ) :
    ((T ++ List.replicate m false).get? p).getD false
      = (T.get? p).getD false := by
  induction T generalizing p with
  | nil => exact getD_replicate_false m p
  | cons b T ih =>
      cases p with
      | zero => rfl
      | succ p => exact ih p

/-- Writing `false` at a position that already reads
`false` does not change what the tape reads anywhere. The
tape may grow by padding, but padding reads `false`, as
does the off-tape it replaces. -/
theorem write_getD_false (T : List Bool) (t : ℕ)
    (ht : (T.get? t).getD false = false) :
    ∀ p, ((write T t false).get? p).getD false
      = (T.get? p).getD false := by
  intro p
  by_cases hp : p = t
  · have hL : ((write T t false).get? t).getD false = false := by
      unfold write
      rw [List.get?_set, if_pos rfl]
      cases _h : (T ++ List.replicate (t + 1 - T.length) false).get? t
        with
      | none => rfl
      | some v => rfl
    rw [hp, hL, ht]
  · have hstep : ((write T t false).get? p).getD false
        = ((T ++ List.replicate (t + 1 - T.length) false).get? p).getD
          false := by
      unfold write
      rw [List.get?_set, if_neg (Ne.symm hp)]
    rw [hstep]
    exact getD_append_replicate_false T _ p

/-- The scanner's run while no `true` has been seen: after
`t` steps, if none of the first `t` cells of the input is
`true`, the run is still in the scanning state, the head
is at `t`, and the tape reads exactly as the input reads
at every position. -/
theorem scanMachine_runDet_no_true (O : Oracle) (x : List Bool) :
    ∀ t, (∀ p < t, x.get? p ≠ some true) →
      (runDet O scanMachine (init x) t).state = 0 ∧
      (runDet O scanMachine (init x) t).head = t ∧
      ∀ p, ((runDet O scanMachine (init x) t).tape.get? p).getD
        false = (x.get? p).getD false := by
  intro t
  induction t with
  | zero => intro _; exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ t ih =>
      intro h
      have hlt : ∀ p < t, x.get? p ≠ some true :=
        fun p hp => h p (Nat.lt_succ_of_lt hp)
      obtain ⟨hs, hh, htape⟩ := ih hlt
      have hread : read (runDet O scanMachine (init x) t) = false := by
        have h1 : ((runDet O scanMachine (init x) t).tape.get?
            (runDet O scanMachine (init x) t).head).getD false
            = (x.get? t).getD false := by
          rw [hh]
          exact htape t
        have h2 : (x.get? t).getD false = false := by
          have hne := h t (Nat.lt_succ_self t)
          cases hx : x.get? t with
          | none => rfl
          | some b =>
              cases b with
              | false => rfl
              | true => exact absurd hx hne
        show ((runDet O scanMachine (init x) t).tape.get?
            (runDet O scanMachine (init x) t).head).getD false
            = false
        rw [h1, h2]
      have hstep := scanMachine_stepDet_zero_false O
        (runDet O scanMachine (init x) t) hs hread
      refine ⟨?_, ?_, ?_⟩
      · rw [runDet_succ, hstep]
      · rw [runDet_succ, hstep, hh]
      · intro p
        have htp : ((runDet O scanMachine (init x) t).tape.get?
            (runDet O scanMachine (init x) t).head).getD false
            = false := hread
        rw [runDet_succ, hstep]
        exact (write_getD_false _ _ htp p).trans (htape p)

/-- From an accepting configuration with the head at `p`,
the scanner's run stays accepting with the head at `p`
forever. -/
theorem scanMachine_runDet_of_accept (O : Oracle) (p : ℕ)
    (c : Cfg) :
    ∀ (s : ℕ), c.state = 1 → c.head = p →
      (runDet O scanMachine c s).state = 1 ∧
      (runDet O scanMachine c s).head = p := by
  intro s
  induction s generalizing c with
  | zero => intro hc hh; exact ⟨hc, hh⟩
  | succ s ih =>
      intro hc hh
      obtain ⟨ihs, ihh⟩ := ih c hc hh
      rw [runDet_succ]
      cases hb : read (runDet O scanMachine c s) with
      | false =>
          rw [scanMachine_stepDet_one_false O _ ihs hb]
          exact ⟨rfl, ihh⟩
      | true =>
          rw [scanMachine_stepDet_one_true O _ ihs hb]
          exact ⟨rfl, ihh⟩

/-- The scanner accepts exactly when a `true` cell has
been passed: the state at time `t` is the accept state iff
some cell before `t` is `true`. -/
theorem scanMachine_runDet_state_iff (O : Oracle) (x : List Bool)
    (t : ℕ) :
    (runDet O scanMachine (init x) t).state
        = scanMachine.acceptState ↔
      ∃ p < t, x.get? p = some true := by
  constructor
  · intro hacc
    by_contra hcon
    push_neg at hcon
    have h0 := (scanMachine_runDet_no_true O x t hcon).1
    rw [h0] at hacc
    simp [scanMachine] at hacc
  · rintro ⟨p, hpt, hp⟩
    classical
    have hex : ∃ q, x.get? q = some true := ⟨p, hp⟩
    set p₀ := Nat.find hex
    have hp₀ : x.get? p₀ = some true := Nat.find_spec hex
    have hmin : ∀ q < p₀, x.get? q ≠ some true :=
      fun q hq => Nat.find_min hex hq
    have hp₀t : p₀ < t :=
      lt_of_le_of_lt (Nat.find_min' hex hp) hpt
    have hdecomp : runDet O scanMachine (init x) t
        = runDet O scanMachine
            (runDet O scanMachine (init x) (p₀ + 1))
            (t - (p₀ + 1)) := by
      rw [← runDet_add]
      congr 1
      exact (Nat.add_sub_cancel' (Nat.succ_le_of_lt hp₀t)).symm
    rw [hdecomp]
    obtain ⟨hs, hh, htape⟩ := scanMachine_runDet_no_true O x p₀ hmin
    have hread : read (runDet O scanMachine (init x) p₀) = true := by
      have h1 : ((runDet O scanMachine (init x) p₀).tape.get?
          (runDet O scanMachine (init x) p₀).head).getD false
          = (x.get? p₀).getD false := by
        rw [hh]
        exact htape p₀
      show ((runDet O scanMachine (init x) p₀).tape.get?
          (runDet O scanMachine (init x) p₀).head).getD false
          = true
      rw [h1, hp₀]
      rfl
    have hstep : runDet O scanMachine (init x) (p₀ + 1)
        = { state := 1, tape := write
              (runDet O scanMachine (init x) p₀).tape p₀ true,
            head := p₀ } := by
      rw [runDet_succ,
        scanMachine_stepDet_zero_true O _ hs hread, hh]
    rw [hstep]
    exact (scanMachine_runDet_of_accept O p₀ _ _
      rfl rfl).1

end Worlds
