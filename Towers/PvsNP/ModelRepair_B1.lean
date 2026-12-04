/-
================================================================
Towers/PvsNP/ModelRepair_B1.lean — Path B, Unit B1 (FIRE B1,
David Fox, 2026-12-04)

MODEL REPAIR. The abstract model in `Towers.PvsNP.Complexity`
cannot say no: its `InP`/`InNP` hold for every language, because
the polynomial bound is never tied to a decider's runtime
(`InP_universal`, `InNP_universal` — restated below as the
disclosure lemma `old_model_degenerate`).

This file defines a repaired model in which the bound constrains
an explicit machine's actual step count, and proves B1's gates:

  * `exists_language_notInP_repaired` — non-universality:
    some language is NOT in repaired P (diagonalization over the
    machine codes, via Cantor).
  * `P_repaired_subset_NP_repaired` — P ⊆ NP, proved in the
    repaired frame.
  * `old_model_degenerate` — the old model is proved degenerate,
    as a disclosure lemma. The repaired model supersedes it.

THE REPAIRED MODEL (stated exactly, so its scope is checkable):
  * A machine is a binary-string code `m : BStr`. Its transition
    table is decoded arithmetically from `codeVal m : ℕ`: the
    entry for (state q, symbol s) is digit (q * 4 + s % 4) of the
    code in base 256. An entry packs: write-symbol = entry % 4,
    move-right = (entry / 4) % 2 = 1, next state = entry / 8
    (so states are 0..31; state 0 is HALT).
  * Tape cells hold ℕ: 0 = blank, 1 = bit false, 2 = bit true,
    3 = spare. One tape, head starts at cell 0, state starts at 1.
  * `runFrom code c f` runs configuration `c` for at most `f`
    steps: `some b` if the machine has halted with output `b`,
    `none` if it has not halted within `f` steps. `steps m x` is
    the least fuel at which machine `m` halts on `x` (0 if never).
    The polynomial bound in `InP_repaired` constrains exactly this
    `steps` — the machine's actual step count on each input.
  * A verifier (for `InNP_repaired`) is a table over
    (state, tape symbol, certificate symbol): it runs on the input
    tape with a second, read-only head reading the certificate at
    the same position. A decider embeds as the verifier that never
    reads the certificate tape (`vrun_embed`).

Axiom-Zero: classical trio only, zero sorry, no Cert_ axioms,
no placeholder Props. Nothing here is a separation claim: B1 is
lemmas about the repaired model only. B2 (SAT), B3 (the eutheos
language), B4 (separation attempt) are separate units, not in
this file.
================================================================
-/

import Towers.PvsNP.Complexity
import Mathlib.Logic.Function.Basic

namespace TheoremaAureum.Towers.PvsNP.ModelRepairB1

open TheoremaAureum.Towers.PvsNP.Complexity

-- ================================================================
-- §1  The machine model
-- ================================================================

/-- A machine configuration: state, head position, tape. -/
structure RCfg where
  q : Nat
  h : Nat
  tape : Nat → Nat

/-- The numeric value of a machine code (binary fold). -/
def codeVal (m : BStr) : Nat :=
  m.foldl (fun a b => 2 * a + (if b then 1 else 0)) 0

/-- The transition-table entry of code `code` at (state q, symbol s):
    digit (q * 4 + s % 4) of `code` in base 256. -/
def tmEntry (code q s : Nat) : Nat :=
  (code / 256 ^ (q * 4 + s % 4)) % 256

/-- One step of machine `code` from configuration `c`.
    State 0 is HALT (the configuration is frozen). -/
def tmStep (code : Nat) (c : RCfg) : RCfg :=
  if c.q = 0 then c
  else
    let e := tmEntry code c.q (c.tape c.h)
    { q := e / 8
      h := if (e / 4) % 2 = 1 then c.h + 1 else c.h - 1
      tape := Function.update c.tape c.h (e % 4) }

/-- The tape cell holding input bit `i` of `x`: 1/2 for false/true,
    0 (blank) beyond the input. -/
def inputCell (x : BStr) (i : Nat) : Nat :=
  match x[i]? with
  | some b => if b then 2 else 1
  | none => 0

/-- The initial configuration on input `x`: state 1, head at 0. -/
def initCfg (x : BStr) : RCfg :=
  { q := 1, h := 0, tape := inputCell x }

/-- Run machine `code` from configuration `c` for at most `f` steps.
    `some b` = halted with output `b`; `none` = not halted in `f` steps. -/
def runFrom (code : Nat) (c : RCfg) : Nat → Option Bool
  | 0 => if c.q = 0 then some (c.tape c.h == 2) else none
  | f + 1 => if c.q = 0 then some (c.tape c.h == 2)
             else runFrom code (tmStep code c) f

/-- Run machine code `code` on input `x` for at most `f` steps. -/
def run (code : Nat) (x : BStr) (f : Nat) : Option Bool :=
  runFrom code (initCfg x) f

/-- The machine's actual step count on `x`: the least fuel at which
    machine `m` halts on `x`, or 0 if it never halts. -/
noncomputable def steps (m : BStr) (x : BStr) : Nat :=
  letI : Decidable (∃ f, run (codeVal m) x f ≠ none) :=
    Classical.propDecidable _
  if h : ∃ f, run (codeVal m) x f ≠ none then Nat.find h else 0

theorem steps_le_of_run_ne_none {m : BStr} {x : BStr} {f : Nat}
    (h : run (codeVal m) x f ≠ none) : steps m x ≤ f := by
  unfold steps
  split
  · exact Nat.find_min' _ h
  · exact Nat.zero_le f

theorem run_steps_ne_none {m : BStr} {x : BStr}
    (h : ∃ f, run (codeVal m) x f ≠ none) :
    run (codeVal m) x (steps m x) ≠ none := by
  unfold steps
  split
  · rename_i hH
    exact Nat.find_spec hH
  · exact absurd h (by assumption)

-- ================================================================
-- §2  Run monotonicity and consistency
-- ================================================================

/-- More fuel never changes a halted result. -/
theorem runFrom_mono {code : Nat} {b : Bool} :
    ∀ (f : Nat) (c : RCfg), runFrom code c f = some b →
    ∀ (f' : Nat), f ≤ f' → runFrom code c f' = some b := by
  intro f
  induction f with
  | zero =>
      intro c h f' _
      have h0 : (if c.q = 0 then some (c.tape c.h == 2) else none) = some b := h
      cases f' with
      | zero => exact h
      | succ f'' =>
          have h1 : (if c.q = 0 then some (c.tape c.h == 2)
                     else runFrom code (tmStep code c) f'') = some b := by
            by_cases hq : c.q = 0
            · rw [if_pos hq] at h0 ⊢
              exact h0
            · rw [if_neg hq] at h0
              simp at h0
          exact h1
  | succ f ih =>
      intro c h f' hf'
      have h0 : (if c.q = 0 then some (c.tape c.h == 2)
                 else runFrom code (tmStep code c) f) = some b := h
      cases f' with
      | zero => omega
      | succ f'' =>
          have h1 : (if c.q = 0 then some (c.tape c.h == 2)
                     else runFrom code (tmStep code c) f'') = some b := by
            by_cases hq : c.q = 0
            · rw [if_pos hq] at h0 ⊢
              exact h0
            · rw [if_neg hq] at h0 ⊢
              exact ih (tmStep code c) h0 f'' (by omega)
          exact h1

/-- A machine's halted output is unique: two halting fuels agree. -/
theorem runFrom_consistent {code : Nat} {c : RCfg} {f f' : Nat} {b b' : Bool}
    (h : runFrom code c f = some b) (h' : runFrom code c f' = some b') :
    b = b' := by
  have h1 := runFrom_mono f c h (max f f') (Nat.le_max_left f f')
  have h2 := runFrom_mono f' c h' (max f f') (Nat.le_max_right f f')
  rw [h1] at h2
  exact Option.some.inj h2

theorem run_consistent {code : Nat} {x : BStr} {f f' : Nat} {b b' : Bool}
    (h : run code x f = some b) (h' : run code x f' = some b') :
    b = b' :=
  runFrom_consistent h h'

-- ================================================================
-- §3  The repaired classes
-- ================================================================

/-- **InP_repaired**: L is decided by an explicit machine whose actual
    step count on every input is polynomially bounded. The machine
    halts on every input within the bound, and its output at the
    bound is exactly membership. -/
def InP_repaired (L : Language) : Prop :=
  ∃ (m : BStr) (p : Nat → Nat),
    IsPolyBound p ∧
    ∀ x : BStr,
      (∃ b : Bool, run (codeVal m) x (p x.length) = some b) ∧
      steps m x ≤ p x.length ∧
      (run (codeVal m) x (p x.length) = some true ↔ x ∈ L)

/-- A verifier table: (state, tape symbol, certificate symbol) ↦ entry,
    packed exactly as `tmEntry` (write = % 4, move = /4 % 2, next = /8). -/
abbrev VTable := Nat → Nat → Nat → Nat

/-- One step of verifier `V` from `c`, reading certificate cell `cs`. -/
def vStep (V : VTable) (c : RCfg) (cs : Nat) : RCfg :=
  if c.q = 0 then c
  else
    let e := V c.q (c.tape c.h) cs
    { q := e / 8
      h := if (e / 4) % 2 = 1 then c.h + 1 else c.h - 1
      tape := Function.update c.tape c.h (e % 4) }

/-- Run verifier `V` from `c` for at most `f` steps, with the
    certificate `cert` read at the head position. -/
def vrunFrom (V : VTable) (cert : BStr) (c : RCfg) : Nat → Option Bool
  | 0 => if c.q = 0 then some (c.tape c.h == 2) else none
  | f + 1 => if c.q = 0 then some (c.tape c.h == 2)
             else vrunFrom V cert (vStep V c (inputCell cert c.h)) f

/-- Run verifier `V` on input `x` with certificate `cert`, ≤ `f` steps. -/
def vrun (V : VTable) (x cert : BStr) (f : Nat) : Option Bool :=
  vrunFrom V cert (initCfg x) f

/-- **InNP_repaired**: L is verified by an explicit step-counted
    verifier: x ∈ L ↔ some certificate of length ≤ p(|x|) makes the
    verifier accept x within p(|x|) of its own steps. -/
def InNP_repaired (L : Language) : Prop :=
  ∃ (V : VTable) (p : Nat → Nat),
    IsPolyBound p ∧
    ∀ x : BStr,
      x ∈ L ↔ ∃ cert : BStr,
        cert.length ≤ p x.length ∧ vrun V x cert (p x.length) = some true

-- ================================================================
-- §4  Gate 1 — non-universality (the repaired model can say no)
-- ================================================================

/-- The language of strings accepted by machine `m` at any fuel. -/
def acceptsLang (m : BStr) : Language :=
  {x | ∃ f, run (codeVal m) x f = some true}

/-- Cantor: every BStr-indexed family of languages misses one. -/
theorem cantor_escape (g : BStr → Language) :
    ∃ L : Language, ∀ s : BStr, g s ≠ L :=
  ⟨{x | x ∉ g x}, fun s h => by
    have h2 : s ∈ g s ↔ s ∈ {x | x ∉ g x} := by rw [h]
    have h1 : s ∈ g s ↔ s ∉ g s := by
      simp only [Set.mem_setOf_eq] at h2
      exact h2
    by_cases hs : s ∈ g s
    · exact h1.mp hs hs
    · exact hs (h1.mpr hs)⟩

/-- If L is in repaired P via machine `m` with bound `p`, then `m`'s
    accepts-language is exactly L: totality within the bound plus
    consistency force every halting computation to agree with the
    bounded one. -/
theorem acceptsLang_eq {L : Language} (m : BStr) (p : Nat → Nat)
    (htot : ∀ x : BStr,
      (∃ b : Bool, run (codeVal m) x (p x.length) = some b) ∧
      steps m x ≤ p x.length ∧
      (run (codeVal m) x (p x.length) = some true ↔ x ∈ L)) :
    acceptsLang m = L := by
  ext x
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨b, hb⟩ := (htot x).1
    have hbt : b = true := (run_consistent hf hb).symm
    exact (htot x).2.2.mp (hbt ▸ hb)
  · intro hx
    exact ⟨p x.length, (htot x).2.2.mpr hx⟩

/-- **B1 GATE — NON-UNIVERSALITY.** Some language is not in repaired P.
    The repaired model can say no. -/
theorem exists_language_notInP_repaired :
    ∃ L : Language, ¬ InP_repaired L := by
  obtain ⟨L, hL⟩ := cantor_escape acceptsLang
  refine ⟨L, fun h => ?_⟩
  obtain ⟨m, p, _hp, htot⟩ := h
  exact hL m (acceptsLang_eq m p htot)

-- ================================================================
-- §5  Gate 2 — P ⊆ NP in the repaired frame
-- ================================================================

/-- A decider, embedded as the verifier that never reads the
    certificate tape, takes exactly the decider's steps. -/
theorem vrun_embed (m : BStr) (x cert : BStr) (f : Nat) :
    vrun (fun q s _ => tmEntry (codeVal m) q s) x cert f
      = run (codeVal m) x f := by
  have key : ∀ (g : Nat) (c : RCfg),
      vrunFrom (fun q s _ => tmEntry (codeVal m) q s) cert c g
        = runFrom (codeVal m) c g := by
    intro g
    induction g with
    | zero => intro c; rfl
    | succ g ih =>
        intro c
        show (if c.q = 0 then some (c.tape c.h == 2)
              else vrunFrom (fun q s _ => tmEntry (codeVal m) q s)
                cert (vStep (fun q s _ => tmEntry (codeVal m) q s)
                  c (inputCell cert c.h)) g)
            = (if c.q = 0 then some (c.tape c.h == 2)
              else runFrom (codeVal m) (tmStep (codeVal m) c) g)
        by_cases hq : c.q = 0
        · rw [if_pos hq, if_pos hq]
        · rw [if_neg hq, if_neg hq]
          exact ih _
  exact key f (initCfg x)

/-- **B1 GATE — P ⊆ NP (repaired).** A repaired-P decider is a
    repaired-NP verifier with the empty certificate: the verifier
    that ignores the certificate tape accepts exactly when the
    decider does, in the same number of steps. -/
theorem P_repaired_subset_NP_repaired {L : Language}
    (h : InP_repaired L) : InNP_repaired L := by
  obtain ⟨m, p, hp, htot⟩ := h
  refine ⟨fun q s _ => tmEntry (codeVal m) q s, p, hp, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, by
      rw [vrun_embed]
      exact (htot x).2.2.mpr hx⟩
  · rintro ⟨cert, _hlen, hv⟩
    rw [vrun_embed] at hv
    exact (htot x).2.2.mp hv

-- ================================================================
-- §6  Gate 3 — disclosure: the old model was degenerate
-- ================================================================

/-- **DISCLOSURE LEMMA.** In the old abstract model, every language is
    in both P and NP — the Axiom-Zero pass finding, as a proved lemma
    about the old definitions. Old model degenerate — the repaired
    model above supersedes it. -/
theorem old_model_degenerate (L : Language) : InP L ∧ InNP L :=
  ⟨InP_universal L, InNP_universal L⟩

end TheoremaAureum.Towers.PvsNP.ModelRepairB1
