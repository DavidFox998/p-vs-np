import DecT4Run
import DecT4Dis

/-!
# Decode capstone (dev, 2026-12-28)

The composition of decode stages 1–4, keyed on `decCfgL`.
The four stage hosts were each built as complete machines
re-doing the earlier splits internally, so the composition
already exists as the single machine `decHost4`, and
`Det decHost4` is banked (`decHost4_det`). What the banked
state did not contain is the run characterization keyed on
the configuration decoder: `decHost4_run` concludes in raw
unpair components, nowhere tied to `decCfgL n`.

This file closes exactly that, in new dev text against the
gated stage-4 environment (import head: originally `auditS4`;
since the tail-form (b) repair, Update 95-TAIL/98, the repaired
dev chain `DecT4Run` + `DecT4Dis` — `hz0` is in tape-length
form and both run theorems carry the exit length conjunct in
the Update 96-DRAFT D4 shape):

* bridge lemmas (pure Option/Nat): the frame-tag
  characterization of `decFrameL` failure, the `decStackBody`
  length / per-frame / first-failure facts over `decB`, and
  the tag projections of the banked `decHost4_frameFail` /
  `decHost4_frameContract` packages;
* `decHost4_run_some`: `decCfgL n = some cfg` → the stable
  done state 95, every decoded component of `cfg` on its
  contract tracks;
* `decHost4_run_none`: `decCfgL n = none` → the stable
  FAIL park at state 92, in its frame-failure and
  mode-failure forms.

Gate form: chained-olean against the banked environment,
Axiom-Zero; the gate record for this file is banked in
DECSTAGE2-STATUS.md.
-/


namespace Worlds

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A frame code fails to decode iff its tag is at least 5:
tags 0–4 are exactly `decFrameL`'s some cases. -/
theorem decFrameL_none_iff_tag (m : ℕ) :
    decFrameL m = none ↔ 5 ≤ (Nat.unpair m).1 := by
  unfold decFrameL
  by_cases h0 : (Nat.unpair m).1 = 0
  · rw [if_pos h0]; simp [h0]
  · by_cases h1 : (Nat.unpair m).1 = 1
    · rw [if_neg h0, if_pos h1]; simp [h1]
    · by_cases h2 : (Nat.unpair m).1 = 2
      · rw [if_neg h0, if_neg h1, if_pos h2]; simp [h2]
      · by_cases h3 : (Nat.unpair m).1 = 3
        · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]; simp [h3]
        · by_cases h4 : (Nat.unpair m).1 = 4
          · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]; simp [h4]
          · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
            exact iff_of_true rfl (by omega)

/-- A mode code that decodes has tag 0 or 1. -/
theorem decModeL_eq_some_tag (M : ℕ) (md : CMode)
    (h : decModeL M = some md) :
    (Nat.unpair M).1 = 0 ∨ (Nat.unpair M).1 = 1 := by
  unfold decModeL at h
  by_cases h0 : (Nat.unpair M).1 = 0
  · exact Or.inl h0
  · by_cases h1 : (Nat.unpair M).1 = 1
    · exact Or.inr h1
    · rw [if_neg h0, if_neg h1] at h; simp at h

/-- A mode code that fails to decode has tag at least 2. -/
theorem decModeL_eq_none_tag (M : ℕ) (h : decModeL M = none) :
    2 ≤ (Nat.unpair M).1 := by
  unfold decModeL at h
  by_cases h0 : (Nat.unpair M).1 = 0
  · rw [if_pos h0] at h; simp at h
  · by_cases h1 : (Nat.unpair M).1 = 1
    · rw [if_neg h0, if_pos h1] at h; simp at h
    · omega

/-- The projections of a successful configuration decode. -/
theorem decCfgL_eq_some_proj (n : ℕ) (cfg : CCfgL)
    (h : decCfgL n = some cfg) :
    decModeL (Nat.unpair (Nat.unpair n).2).1 = some cfg.mode
    ∧ decStackL (Nat.unpair (Nat.unpair n).2).2 = some cfg.stack
    ∧ cfg.env = decBits (Nat.unpair n).1 := by
  cases hM : decModeL (Nat.unpair (Nat.unpair n).2).1 with
  | none => simp [decCfgL, hM] at h
  | some m =>
    cases hS : decStackL (Nat.unpair (Nat.unpair n).2).2 with
    | none => simp [decCfgL, hM, hS] at h
    | some S =>
      have h2 : (⟨decBits (Nat.unpair n).1, m, S⟩ : CCfgL) = cfg := by
        have h3 : decCfgL n
            = some ⟨decBits (Nat.unpair n).1, m, S⟩ := by
          simp [decCfgL, hM, hS]
        rw [h3] at h; exact Option.some.inj h
      subst h2
      exact ⟨rfl, rfl, rfl⟩

/-- A decoded stack body has exactly the stated frame count. -/
theorem decStackBody_length_of_some :
    ∀ {k B S}, decStackBody k B = some S → S.length = k := by
  intro k
  induction k with
  | zero =>
    intro B S h
    simp only [decStackBody] at h
    cases h
    rfl
  | succ k ih =>
    intro B S h
    simp only [decStackBody] at h
    cases hf : decFrameL (Nat.unpair B).1 with
    | none => simp [hf] at h
    | some f =>
      cases hr : decStackBody k (Nat.unpair B).2 with
      | none => simp [hf, hr] at h
      | some T =>
        simp [hf, hr] at h
        subst h
        simp [ih hr]

/-- In a successfully decoded stack body, every frame code
below the count decodes. -/
theorem decStackBody_frame_ne_none_of_some :
    ∀ {k B S}, decStackBody k B = some S →
      ∀ j, j < k → decFrameL (Nat.unpair (decB B j)).1 ≠ none := by
  intro k
  induction k with
  | zero => intro B S _h j hj; omega
  | succ k ih =>
    intro B S h j hj
    simp only [decStackBody] at h
    cases hf : decFrameL (Nat.unpair B).1 with
    | none => simp [hf] at h
    | some f =>
      cases hr : decStackBody k (Nat.unpair B).2 with
      | none => simp [hf, hr] at h
      | some T =>
        cases j with
        | zero =>
          rw [decB_zero, hf]
          exact Option.some_ne_none f
        | succ j =>
          have hshift : decB B (j + 1) = decB (Nat.unpair B).2 j := by
            rw [decB_shift, decB_one]
          rw [hshift]
          exact ih hr j (by omega)

/-- A stack body that fails to decode has a first failing
frame code below the count. -/
theorem decStackBody_none_exists :
    ∀ {k B}, decStackBody k B = none →
      ∃ j, j < k ∧ decFrameL (Nat.unpair (decB B j)).1 = none := by
  intro k
  induction k with
  | zero =>
    intro B h
    simp [decStackBody] at h
  | succ k ih =>
    intro B h
    simp only [decStackBody] at h
    cases hf : decFrameL (Nat.unpair B).1 with
    | some f =>
      cases hr : decStackBody k (Nat.unpair B).2 with
      | some T => simp [hf, hr] at h
      | none =>
        obtain ⟨j, hj, hjf⟩ := ih hr
        refine ⟨j + 1, by omega, ?_⟩
        have hshift : decB B (j + 1) = decB (Nat.unpair B).2 j := by
          rw [decB_shift, decB_one]
        rw [hshift]
        exact hjf
    | none =>
      refine ⟨0, by omega, ?_⟩
      rw [decB_zero]
      exact hf

/-- The frame-fail package pins the frame code's tag at 5
or above (a projection of the banked abbrev). -/
theorem decHost4_frameFail_tag_ge (Hb ℓ B c0 : ℕ) (c : Cfg)
    (h : decHost4_frameFail Hb ℓ B c0 c) :
    5 ≤ (Nat.unpair (Nat.unpair B).1).1 := h.2.2.2.2.1

/-- The completed-frame contract pins the frame code's tag
at 4 or below (a projection of the banked abbrev). -/
theorem decHost4_frameContract_tag_le (Hb ℓ B : ℕ) (c : Cfg)
    (h : decHost4_frameContract Hb ℓ B c) :
    (Nat.unpair (Nat.unpair B).1).1 ≤ 4 := by
  rcases h.2.2.2.2.2.1 with h5 | h5
  · omega
  · rcases h5.1 with h6 | h6 <;> omega

/-- **Decode capstone, some case.** The full decode host
`decHost4` — the composition of decode stages 1–4 — run from
the stage-4 entry configuration on a code `n` whose
configuration decode succeeds: the run reaches the stable
done state 95 with every decoded component on its contract
tracks, the components being exactly those of
`decCfgL n = some cfg`: one completed frame contract per
frame of `cfg.stack` at its own window group, the frame-done
package at the stack's end, the mode package `(tag, payload)`
at offset 14, the environment package `(length, value)` at
offset 17, and agreement with the entry tape far out.
Stated against `decHost4_run`'s raw-component
characterization: the mode-fail branch dies on
`decModeL = some`, the frame-fail branch on the failing
frame's tag against the decoded stack. -/
theorem decHost4_run_some (O : Oracle) (H ℓ n : ℕ)
    (hH : 3 ≤ H) (hℓ : 3 ≤ ℓ)
    (hn : n < 2 ^ ℓ) (hsq : 2 * Nat.sqrt n + 2 < 2 ^ ℓ)
    (c : Cfg) (hc : c.state = 100000) (hh : c.head = H)
    (hinv : SqrtInv c.tape H ℓ n 1 0)
    (hB1 : StrPkg c.tape (H + 3 * ℓ + 3) ℓ 0 0)
    (hC1 : StrPkg c.tape (H + 6 * ℓ + 6) ℓ 0 0)
    (hD1 : StrPkg c.tape (H + 9 * ℓ + 9) ℓ 0 0)
    (hW2A : StrPkg c.tape (H + (12 * ℓ + 12)) ℓ 0 0)
    (hW2B : StrPkg c.tape (H + (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW2C : StrPkg c.tape (H + (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW2D : StrPkg c.tape (H + (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hW3A : StrPkg c.tape (H + 2 * (12 * ℓ + 12)) ℓ 0 0)
    (hW3B : StrPkg c.tape (H + 2 * (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW3C : StrPkg c.tape (H + 2 * (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW3D : StrPkg c.tape (H + 2 * (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hW4A : StrPkg c.tape (H + 3 * (12 * ℓ + 12)) ℓ 0 0)
    (hW4B : StrPkg c.tape (H + 3 * (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW4C : StrPkg c.tape (H + 3 * (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW4D : StrPkg c.tape (H + 3 * (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hW5A : StrPkg c.tape (H + 4 * (12 * ℓ + 12)) ℓ 0 0)
    (hW5B : StrPkg c.tape (H + 4 * (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW5C : StrPkg c.tape (H + 4 * (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW5D : StrPkg c.tape (H + 4 * (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hP20 : StrPkg c.tape (H + 20 * (3 * ℓ + 3)) ℓ 0 0)
    (hP21 : StrPkg c.tape (H + 21 * (3 * ℓ + 3)) ℓ 0 0)
    (hP22 : StrPkg c.tape (H + 22 * (3 * ℓ + 3)) ℓ 0 0)
    (hP23 : StrPkg c.tape (H + 23 * (3 * ℓ + 3)) ℓ 0 0)
    (hlen0 : H + (44 + 20
        * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
        * (3 * ℓ + 3) ≤ c.tape.length)
    (hz0 : ∀ s, H + (25 + s) * (3 * ℓ + 3) ≤ c.tape.length →
        StrPkg c.tape (H + (24 + s) * (3 * ℓ + 3)) ℓ 0 0)
    (cfg : CCfgL) (hcfg : decCfgL n = some cfg) :
    ∃ T cfg', runDet O decHost4 c T = cfg'
      ∧ cfg'.state = 95
      ∧ cfg'.head = (H + 20 * (3 * ℓ + 3))
          + 20 * cfg.stack.length * (3 * ℓ + 3)
          + 3 * (3 * ℓ + 3) + 3 * ℓ
      ∧ (∀ j, j < cfg.stack.length →
          decHost4_frameContract
            ((H + 20 * (3 * ℓ + 3)) + 20 * j * (3 * ℓ + 3)) ℓ
            (decB (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2 j)
            cfg')
      ∧ decHost4_frameDone
          ((H + 20 * (3 * ℓ + 3))
            + 20 * cfg.stack.length * (3 * ℓ + 3)) ℓ
          (decB (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
            cfg.stack.length) cfg'
      ∧ StrPkg cfg'.tape (H + 14 * (3 * ℓ + 3)) ℓ
          (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).1
          (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).2
      ∧ StrPkg cfg'.tape (H + 17 * (3 * ℓ + 3)) ℓ
          (Nat.unpair (Nat.unpair n).1).1
          (Nat.unpair (Nat.unpair n).1).2
      ∧ decModeL (Nat.unpair (Nat.unpair n).2).1 = some cfg.mode
      ∧ decStackL (Nat.unpair (Nat.unpair n).2).2 = some cfg.stack
      ∧ cfg.env = decBits (Nat.unpair n).1
      ∧ (∀ p, (H + 20 * (3 * ℓ + 3))
          + (20 * cfg.stack.length + 24) * (3 * ℓ + 3) ≤ p →
          (cfg'.tape.get? p).getD false = (c.tape.get? p).getD false)
      ∧ (∀ s, (runDet O decHost4 cfg' s).state = 95)
      ∧ (H + 20 * (3 * ℓ + 3))
          + (24 + 20 * cfg.stack.length) * (3 * ℓ + 3)
          ≤ cfg'.tape.length := by
  obtain ⟨hmode, hstack, henv⟩ := decCfgL_eq_some_proj n cfg hcfg
  have htm : (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).1 ≤ 1 := by
    have h := decModeL_eq_some_tag _ _ hmode
    omega
  have hstack' : decStackBody
        (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
      = some cfg.stack := hstack
  have hlen : cfg.stack.length
      = (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1 :=
    decStackBody_length_of_some hstack'
  obtain ⟨T, cfg', hrun, hB⟩ := decHost4_run O H ℓ n hH hℓ hn hsq
    c c.tape.length hc hh hinv hB1 hC1 hD1 hW2A hW2B hW2C hW2D
    hW3A hW3B hW3C hW3D hW4A hW4B hW4C hW4D hW5A hW5B hW5C hW5D
    hP20 hP21 hP22 hP23 (le_refl _) hlen0 hz0
  have hexit : (H + 20 * (3 * ℓ + 3))
      + (24 + 20 * cfg.stack.length) * (3 * ℓ + 3)
      ≤ cfg'.tape.length := by
    have e : (H + 20 * (3 * ℓ + 3))
        + (24 + 20 * cfg.stack.length) * (3 * ℓ + 3)
      = H + (44 + 20
          * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
          * (3 * ℓ + 3) := by
      rw [hlen]; ring
    rw [e]
    exact le_trans hlen0 (hrun ▸ runDet_decHost4_length_ge O c T)
  refine ⟨T, cfg', hrun, ?_⟩
  rcases hB with hB | hB | hB
  · obtain ⟨hst, hhead, hframes, hdone, hmpkg, hepkg, hfar,
      hstab⟩ := hB
    rw [← hlen] at hhead hframes hdone hfar
    exact ⟨hst, hhead, hframes, hdone, hmpkg, hepkg, hmode, hstack,
      henv, hfar, hstab, hexit⟩
  · obtain ⟨j, hj, -, -, -, hfail, -, -, -⟩ := hB
    have htag := decHost4_frameFail_tag_ge _ _ _ _ _ hfail
    have hne := decStackBody_frame_ne_none_of_some hstack' j hj
    exact absurd ((decFrameL_none_iff_tag _).mpr htag) hne
  · have h2 := hB.1
    omega

/-- **Decode capstone, none case.** The full decode host
`decHost4` run from the stage-4 entry configuration on a
code `n` whose configuration decode fails: the run reaches
the stable FAIL park at state 92, with the mode and
environment packages exported, and the failure in one of
its two banked forms — a frame failure (some frame below
the count has tag at least 5; the completed frames below it
carry their contracts, the failing frame its fail package)
or a mode failure (tag at least 2, with the tag's tape
witness at offset 14). The mode route goes through the
stage-3 transfer `decHost4_phase_H3`, whose conclusion is
keyed on the tag; the frame route through `decHost4_run`,
whose done branch dies on the failing frame's tag against
its completed contract. -/
theorem decHost4_run_none (O : Oracle) (H ℓ n : ℕ)
    (hH : 3 ≤ H) (hℓ : 3 ≤ ℓ)
    (hn : n < 2 ^ ℓ) (hsq : 2 * Nat.sqrt n + 2 < 2 ^ ℓ)
    (c : Cfg) (hc : c.state = 100000) (hh : c.head = H)
    (hinv : SqrtInv c.tape H ℓ n 1 0)
    (hB1 : StrPkg c.tape (H + 3 * ℓ + 3) ℓ 0 0)
    (hC1 : StrPkg c.tape (H + 6 * ℓ + 6) ℓ 0 0)
    (hD1 : StrPkg c.tape (H + 9 * ℓ + 9) ℓ 0 0)
    (hW2A : StrPkg c.tape (H + (12 * ℓ + 12)) ℓ 0 0)
    (hW2B : StrPkg c.tape (H + (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW2C : StrPkg c.tape (H + (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW2D : StrPkg c.tape (H + (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hW3A : StrPkg c.tape (H + 2 * (12 * ℓ + 12)) ℓ 0 0)
    (hW3B : StrPkg c.tape (H + 2 * (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW3C : StrPkg c.tape (H + 2 * (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW3D : StrPkg c.tape (H + 2 * (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hW4A : StrPkg c.tape (H + 3 * (12 * ℓ + 12)) ℓ 0 0)
    (hW4B : StrPkg c.tape (H + 3 * (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW4C : StrPkg c.tape (H + 3 * (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW4D : StrPkg c.tape (H + 3 * (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hW5A : StrPkg c.tape (H + 4 * (12 * ℓ + 12)) ℓ 0 0)
    (hW5B : StrPkg c.tape (H + 4 * (12 * ℓ + 12) + 3 * ℓ + 3) ℓ 0 0)
    (hW5C : StrPkg c.tape (H + 4 * (12 * ℓ + 12) + 6 * ℓ + 6) ℓ 0 0)
    (hW5D : StrPkg c.tape (H + 4 * (12 * ℓ + 12) + 9 * ℓ + 9) ℓ 0 0)
    (hP20 : StrPkg c.tape (H + 20 * (3 * ℓ + 3)) ℓ 0 0)
    (hP21 : StrPkg c.tape (H + 21 * (3 * ℓ + 3)) ℓ 0 0)
    (hP22 : StrPkg c.tape (H + 22 * (3 * ℓ + 3)) ℓ 0 0)
    (hP23 : StrPkg c.tape (H + 23 * (3 * ℓ + 3)) ℓ 0 0)
    (hlen0 : H + (44 + 20
        * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
        * (3 * ℓ + 3) ≤ c.tape.length)
    (hz0 : ∀ s, H + (25 + s) * (3 * ℓ + 3) ≤ c.tape.length →
        StrPkg c.tape (H + (24 + s) * (3 * ℓ + 3)) ℓ 0 0)
    (hnone : decCfgL n = none) :
    ∃ T cfg', runDet O decHost4 c T = cfg'
      ∧ cfg'.state = 92
      ∧ (∀ s, (runDet O decHost4 cfg' s).state = 92)
      ∧ StrPkg cfg'.tape (H + 14 * (3 * ℓ + 3)) ℓ
          (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).1
          (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).2
      ∧ StrPkg cfg'.tape (H + 17 * (3 * ℓ + 3)) ℓ
          (Nat.unpair (Nat.unpair n).1).1
          (Nat.unpair (Nat.unpair n).1).2
      ∧ ((∃ j, j < (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1
            ∧ (∀ i, i < j →
                decHost4_frameContract
                  ((H + 20 * (3 * ℓ + 3)) + 20 * i * (3 * ℓ + 3)) ℓ
                  (decB (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
                    i) cfg')
            ∧ decHost4_frameFail
                ((H + 20 * (3 * ℓ + 3)) + 20 * j * (3 * ℓ + 3)) ℓ
                (decB (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
                  j)
                ((Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1 - j)
                cfg'
            ∧ (∀ p, (H + 20 * (3 * ℓ + 3))
                + (20 * j + 24) * (3 * ℓ + 3) ≤ p →
                (cfg'.tape.get? p).getD false
                  = (c.tape.get? p).getD false))
        ∨ (2 ≤ (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).1
            ∧ (∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ ℓ
                ∧ (∀ k, 1 ≤ k → k < i →
                    (cfg'.tape.get?
                      ((H + 14 * (3 * ℓ + 3)) + 3 * k + 1)).getD
                      false = false)
                ∧ (cfg'.tape.get?
                    ((H + 14 * (3 * ℓ + 3)) + 3 * i + 1)).getD
                    false = true
                ∧ (∀ k, i < k → k < j →
                    (cfg'.tape.get?
                      ((H + 14 * (3 * ℓ + 3)) + 3 * k + 1)).getD
                      false = true)
                ∧ (cfg'.tape.get?
                    ((H + 14 * (3 * ℓ + 3)) + 3 * j + 1)).getD
                    false = false
                ∧ cfg'.head = (H + 14 * (3 * ℓ + 3)) + 3 * j + 1)))
      ∧ (H + 20 * (3 * ℓ + 3))
          + (24 + 20
            * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
            * (3 * ℓ + 3)
          ≤ cfg'.tape.length := by
  cases hM : decModeL (Nat.unpair (Nat.unpair n).2).1 with
  | none =>
    have htm : 2 ≤ (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).1 :=
      decModeL_eq_none_tag _ hM
    obtain ⟨T, cfg', hrun, hdisj, hmpkg, hepkg, -, -, -, -, -⟩ :=
      decHost4_phase_H3 O H ℓ n hH (by omega) hn hsq c hc hh hinv
        hB1 hC1 hD1 hW2A hW2B hW2C hW2D hW3A hW3B hW3C hW3D
        hW4A hW4B hW4C hW4D hW5A hW5B hW5C hW5D
    have hexit : (H + 20 * (3 * ℓ + 3))
        + (24 + 20
          * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
          * (3 * ℓ + 3) ≤ cfg'.tape.length := by
      have e : (H + 20 * (3 * ℓ + 3))
          + (24 + 20
            * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
            * (3 * ℓ + 3)
        = H + (44 + 20
            * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
            * (3 * ℓ + 3) := by ring
      rw [e]
      exact le_trans hlen0 (hrun ▸ runDet_decHost4_length_ge O c T)
    rcases hdisj with h01 | h01 | h01
    · have h0 := h01.1
      omega
    · have h1 := h01.1
      omega
    · exact ⟨T, cfg', hrun, h01.2.1, h01.2.2.2, hmpkg, hepkg,
        Or.inr ⟨htm, h01.2.2.1⟩, hexit⟩
  | some md =>
    have htm : (Nat.unpair (Nat.unpair (Nat.unpair n).2).1).1 ≤ 1 := by
      have h := decModeL_eq_some_tag _ _ hM
      omega
    have hstack : decStackL (Nat.unpair (Nat.unpair n).2).2
        = none := by
      cases hS : decStackL (Nat.unpair (Nat.unpair n).2).2 with
      | some S =>
        exfalso
        have hsome : decCfgL n
            = some ⟨decBits (Nat.unpair n).1, md, S⟩ := by
          simp [decCfgL, hM, hS]
        rw [hnone] at hsome
        exact Option.noConfusion hsome
      | none => rfl
    have hstack' : decStackBody
          (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1
          (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
        = none := hstack
    obtain ⟨j, hj, hjf⟩ := decStackBody_none_exists hstack'
    have htag5 : 5 ≤ (Nat.unpair (Nat.unpair
          (decB (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
            j)).1).1 :=
      (decFrameL_none_iff_tag _).mp hjf
    obtain ⟨T, cfg', hrun, hB⟩ := decHost4_run O H ℓ n hH hℓ hn hsq
      c c.tape.length hc hh hinv hB1 hC1 hD1 hW2A hW2B hW2C hW2D
      hW3A hW3B hW3C hW3D hW4A hW4B hW4C hW4D hW5A hW5B hW5C hW5D
      hP20 hP21 hP22 hP23 (le_refl _) hlen0 hz0
    have hexit : (H + 20 * (3 * ℓ + 3))
        + (24 + 20
          * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
          * (3 * ℓ + 3) ≤ cfg'.tape.length := by
      have e : (H + 20 * (3 * ℓ + 3))
          + (24 + 20
            * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
            * (3 * ℓ + 3)
        = H + (44 + 20
            * (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
            * (3 * ℓ + 3) := by ring
      rw [e]
      exact le_trans hlen0 (hrun ▸ runDet_decHost4_length_ge O c T)
    refine ⟨T, cfg', hrun, ?_⟩
    rcases hB with hB | hB | hB
    · have hfc := hB.2.2.1 j hj
      have htag4 := decHost4_frameContract_tag_le _ _ _ _ hfc
      omega
    · obtain ⟨j', hj'lt, hj'st, hj'stab, hj'con, hj'fail, hj'mode,
        hj'env, hj'far⟩ := hB
      exact ⟨hj'st, hj'stab, hj'mode, hj'env,
        Or.inl ⟨j', hj'lt, hj'con, hj'fail, hj'far⟩, hexit⟩
    · have h2 := hB.1
      omega

end Worlds

#print axioms Worlds.decFrameL_none_iff_tag
#print axioms Worlds.decModeL_eq_some_tag
#print axioms Worlds.decModeL_eq_none_tag
#print axioms Worlds.decCfgL_eq_some_proj
#print axioms Worlds.decStackBody_length_of_some
#print axioms Worlds.decStackBody_frame_ne_none_of_some
#print axioms Worlds.decStackBody_none_exists
#print axioms Worlds.decHost4_frameFail_tag_ge
#print axioms Worlds.decHost4_frameContract_tag_le
#print axioms Worlds.decHost4_run_some
#print axioms Worlds.decHost4_run_none
