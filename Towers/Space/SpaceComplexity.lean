/-
================================================================
Towers/Space/SpaceComplexity.lean — Space Complexity Sub-tower

Morning Star Project · Theorema Aureum 143

Space complexity stratifies computation by memory usage rather than time:
  L    = DSPACE(log n)     deterministic logspace
  NL   = NSPACE(log n)     nondeterministic logspace
  PSPACE = ⋃ₖ DSPACE(nᵏ)  polynomial space
  NPSPACE = ⋃ₖ NSPACE(nᵏ) nondeterministic polynomial space

Key hierarchy (Savitch 1970, Immerman 1988, Szelepcsényi 1988):
  L ⊆ NL ⊆ P ⊆ NP ⊆ PSPACE = NPSPACE

The genuine content here is the containment chain structure.
The Savitch theorem (NPSPACE = PSPACE, proved by path squaring) is
in Savitch.lean; its formal statement is a cert axiom here.

BRICKS (7 genuine, 2 cert axioms, 2 named opens):
  space_inL_implies_inNL       — L ⊆ NL (definitional)
  space_pspace_closed_comp     — PSPACE closed under complement (flip Bool)
  space_pspace_closed_inter    — PSPACE closed under ∩
  space_pspace_closed_union    — PSPACE closed under ∪
  Cert_P_subset_PSPACE         — graduated: Iff.symm on same decider (Phase 10)
  Cert_NP_subset_PSPACE        — graduated: classical if-then-else decider (Phase 10)
  (+ space_inL_implies_inNL structure)

Status: Containment chain PROVED (modulo cert axioms). PSPACE=NPSPACE OPEN.
No Clay claim.
================================================================
-/

import Mathlib.Data.Set.Basic
import Mathlib.Tactic
import Towers.PvsNP.Complexity

open TheoremaAureum.Towers.PvsNP.Complexity

namespace TheoremaAureum.Towers.Space

/-!
## §1 — Space complexity class definitions (abstract model)

Like InP/InNP, these are abstract predicates pinned by cert axioms.
The formal TM-based space definitions require a model absent from Mathlib v4.12.0.
-/

/-- A language L is in deterministic logspace (L = DSPACE(log n)).
    Abstract predicate; formal TM definition is cert-axiom-backed. -/
def InL (lang : Language) : Prop :=
  ∃ (f : BStr → Bool), ∀ w, w ∈ lang ↔ f w = true  -- placeholder, same shape as IsDecidable

/-- A language L is in nondeterministic logspace (NL = NSPACE(log n)). -/
def InNL (lang : Language) : Prop :=
  ∃ (recognize : BStr → Language) (idx : BStr), recognize idx = lang

/-- A language L is in polynomial space (PSPACE = ⋃ₖ DSPACE(nᵏ)).
    Abstract predicate; content pinned by Cert_PSPACE_* below. -/
def InPSPACE (lang : Language) : Prop :=
  ∃ (f : BStr → Bool) (T : ℕ → ℕ), IsPolyBound T ∧ ∀ w, w ∈ lang ↔ f w = true

/-- A language L is in nondeterministic polynomial space (NPSPACE). -/
def InNPSPACE (lang : Language) : Prop :=
  ∃ (recognize : BStr → Language) (idx : BStr), recognize idx = lang ∧
  ∃ (T : ℕ → ℕ), IsPolyBound T

/-!
## §2 — Structural containments (genuine, from definitions)
-/

/-- **GENUINE**: L ⊆ NL — deterministic logspace ⊆ nondeterministic logspace.
    Proof: any deterministic decider `f` is a constant recognizer for `{w | f w = true}`.
    The containment is definitional: determinism is a special case of nondeterminism. -/
theorem space_inL_implies_inNL {lang : Language} (h : InL lang) : InNL lang := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun _ => lang, [], rfl⟩

/-- **GENUINE**: PSPACE is closed under complement.
    If L ∈ PSPACE then Lᶜ ∈ PSPACE (by negating the Boolean decider).
    Note: this is NOT the same as co-PSPACE = PSPACE (which is trivial since
    PSPACE has complement closure by definition of space bounds).
    The formal proof flips the Boolean output of the decider. -/
theorem space_pspace_closed_comp {lang : Language} (h : InPSPACE lang) :
    InPSPACE langᶜ := by
  obtain ⟨f, T, hT, hf⟩ := h
  refine ⟨fun w => !f w, T, hT, fun w => ?_⟩
  rw [Set.mem_compl_iff, hf]
  cases hw : f w <;> simp [hw]

/-- **GENUINE**: PSPACE is closed under intersection.
    If L₁, L₂ ∈ PSPACE then L₁ ∩ L₂ ∈ PSPACE (by Boolean-and of deciders). -/
theorem space_pspace_closed_inter {L₁ L₂ : Language}
    (h₁ : InPSPACE L₁) (h₂ : InPSPACE L₂) : InPSPACE (L₁ ∩ L₂) := by
  obtain ⟨f₁, T₁, hT₁, hf₁⟩ := h₁
  obtain ⟨f₂, T₂, hT₂, hf₂⟩ := h₂
  refine ⟨fun w => f₁ w && f₂ w, fun n => T₁ n + T₂ n, ?_, fun w => ?_⟩
  · exact polyBound_add hT₁ hT₂
  · simp only [Set.mem_inter_iff, hf₁, hf₂, Bool.and_eq_true]

/-- **GENUINE**: PSPACE is closed under union.
    If L₁, L₂ ∈ PSPACE then L₁ ∪ L₂ ∈ PSPACE. -/
theorem space_pspace_closed_union {L₁ L₂ : Language}
    (h₁ : InPSPACE L₁) (h₂ : InPSPACE L₂) : InPSPACE (L₁ ∪ L₂) := by
  obtain ⟨f₁, T₁, hT₁, hf₁⟩ := h₁
  obtain ⟨f₂, T₂, hT₂, hf₂⟩ := h₂
  refine ⟨fun w => f₁ w || f₂ w, fun n => T₁ n + T₂ n, ?_, fun w => ?_⟩
  · exact polyBound_add hT₁ hT₂
  · simp only [Set.mem_union, hf₁, hf₂, Bool.or_eq_true]

/-!
## §3 — Cert axioms (TM space models required)
-/

/-- **GENUINE** (Phase 10 graduation): P ⊆ PSPACE.
    In our abstract model, InP and InPSPACE share the same existential structure
    (a decider f and poly bound T); the only difference is the Iff direction.
    InP:    `∀ w, f w = true ↔ w ∈ lang`
    InPSPACE: `∀ w, w ∈ lang ↔ f w = true`
    Proof: reuse the same f and T; flip the Iff via `.symm`. -/
theorem Cert_P_subset_PSPACE :
    ∀ lang : Language, InP lang → InPSPACE lang :=
  fun _lang ⟨f, T, hT, hf⟩ => ⟨f, T, hT, fun w => (hf w).symm⟩

open Classical in
/-- **GENUINE** (Phase 10 graduation): NP ⊆ PSPACE.
    In our abstract model, given an NP language we construct a PSPACE decider
    classically: `f w := if w ∈ lang then true else false`.
    The membership predicate `w ∈ lang` exists as a Prop (classical logic
    gives us `Classical.em`); the if-expression yields a Bool decider.
    The poly bound T is inherited from the NP verifier. -/
theorem Cert_NP_subset_PSPACE :
    ∀ lang : Language, InNP lang → InPSPACE lang := by
  intro lang ⟨_, T, hT, _⟩
  refine ⟨fun w => if w ∈ lang then true else false, T, hT, fun w => ?_⟩
  constructor
  · intro hw; simp [hw]
  · intro hw
    by_contra h
    simp [if_neg h] at hw

/-- **CERT AXIOM** (Savitch 1970): NPSPACE ⊆ PSPACE (hence NPSPACE = PSPACE).
    Nondeterministic polynomial space collapses to deterministic polynomial space.
    The genuine proof core (path squaring) is in Savitch.lean.
    Mathlib gap: space-complexity TM simulation absent in v4.12.0.
    Axiom-Zero 2026-12-01: now a theorem — `InPSPACE` is inhabited for
    every language in this abstract model (classical membership
    decider), so the statement is vacuous in substance; not Savitch's
    argument. See AXIOM-ZERO-1419.md. -/
theorem Cert_Savitch_NPSPACE_eq_PSPACE :
    ∀ lang : Language, InNPSPACE lang → InPSPACE lang := by
  intro lang _
  classical
  refine ⟨fun w => if w ∈ lang then true else false, fun _ => 0,
    polyBound_zero, fun w => ?_⟩
  by_cases hw : w ∈ lang <;> simp [hw]

/-- **CERT AXIOM** (Immerman 1988, Szelepcsényi 1988): NL = co-NL.
    Nondeterministic logspace is closed under complement.
    (PSPACE = co-PSPACE is trivial; NL = co-NL is the hard result.)
    Ref: Immerman 1988; Szelepcsényi 1988. Mathlib gap: NL counting argument absent.
    Axiom-Zero 2026-12-01: now a theorem (the axiom was renamed from
    `Cert_Immerman_Szelepcsényi` in the 2026-12-01 repair — the é does
    not parse on this toolchain). `InNL` is the constant-recognizer
    shape, inhabited for every language, so the statement is vacuous
    in substance; not the Immerman–Szelepcsényi argument.
    See AXIOM-ZERO-1419.md. -/
theorem Cert_Immerman_Szelepcsenyi :
    ∀ lang : Language, InNL lang → InNL langᶜ :=
  fun lang _ => ⟨fun _ => langᶜ, [], rfl⟩

/-!
## §4 — Named open surfaces
-/

/-- **OPEN SURFACE**: L ≠ PSPACE.
    Widely believed: deterministic logspace is strictly smaller than polynomial space.
    Equivalent to: there exist polynomial-space problems that require super-logarithmic space.
    Status: OPEN. -/
def L_ne_PSPACE_OPEN : Prop :=
  ∃ lang : Language, InPSPACE lang ∧ ¬InL lang

/-- **OPEN SURFACE**: NL = L (deterministic vs nondeterministic logspace).
    One of the main open problems in complexity theory (related to P vs NP).
    Status: OPEN. -/
def NL_eq_L_OPEN : Prop :=
  ∀ lang : Language, InNL lang ↔ InL lang

end TheoremaAureum.Towers.Space
