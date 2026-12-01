/-
================================================================
QUARANTINE — Axiom-Zero pass, 2026-12-01.
Source module: Towers/PvsNP/EFGames.lean
These declarations were removed from the build under the
Axiom-Zero invariant (no axiom beyond propext,
Classical.choice, Quot.sound; zero sorry). Text is preserved
VERBATIM from the working tree at extraction time (audited
head 858ed7dc + 2026-12-01 repair + Axiom-Zero A-conversions).
This file is NOT part of the build and NOT part of any
presentation or filing record.
================================================================
-/

-- ---- IsPartialIso (decision C; block-comment quarantine moved) ----

/- **QUARANTINED 2026-12-01** (repair): `IsPartialIso` — partial isomorphism
    between two structures. The original definition is preserved below as a
    block comment. It cannot be repaired by drift fixes: its membership
    terms need `(pos.moveA (args j)).val % A.size < A.size` (and the B-side
    analogue), which requires `0 < A.size` / `0 < B.size` via `Nat.mod_lt`;
    the original text supplied `(by omega)` for those facts, but nothing in
    context bounds the sizes (`FinStructure.size` is an arbitrary `ℕ`, and
    the file's `FinStructure` has no positivity field), so the proofs are
    unprovable as stated. The definition is used nowhere else in the tree.
    Restoring it requires a positivity hypothesis or a `FinStructure`
    positivity field — a content change beyond repair scope. -/

/-
/-- A **partial isomorphism** between two structures (Fin n → Bool versions):
    the chosen elements respect the relation structure. -/
def IsPartialIso {σ : Signature} (A B : FinStructure σ)
    (pos : EFPosition (max A.size B.size) k) : Prop :=
  ∀ i : Fin σ.arities.length,
    ∀ args : Fin (σ.arities.get i) → Fin k,
      let aArgs := fun j => (pos.moveA (args j)).val % A.size
      let bArgs := fun j => (pos.moveB (args j)).val % B.size
      A.relations i (fun j => ⟨aArgs j, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩) =
      B.relations i (fun j => ⟨bArgs j, Nat.pos_of_ne_zero (by omega)⟩)

-/

-- ---- efEquiv_symm (decision C; block-comment quarantine moved) ----

/- **QUARANTINED 2026-12-01** (repair): `efEquiv_symm` — EFEquiv is symmetric.
    The original proof is preserved below as a block comment. It cannot be
    repaired by drift fixes: `DuplicatorWins` as defined in this file is
    ONE-SIDED — in every round Spoiler moves only in the first structure
    (∀ aMove : Fin A.size, ∃ bMove, ∀ aMove' : Fin A.size, ∃ bMove', …) —
    so a win for the pair (A, B) carries no information about B-side moves,
    and symmetry does not follow from the definition as stated. The original
    proof also fed a `Fin B.size` move where `Fin A.size` was required
    (application type mismatch at the second-round answer). Restoring this
    theorem requires redefining the game with a two-sided Spoiler, which is
    a content change beyond repair scope. -/

/-
/-- **GENUINE ⭐**: EFEquiv is symmetric — if A ≡_k B then B ≡_k A. -/
theorem efEquiv_symm {σ : Signature} {A B : FinStructure σ} {k : ℕ}
    (h : EFEquiv σ A B k) : EFEquiv σ B A k := by
  induction k with
  | zero => exact trivial
  | succ k ih =>
    intro bMove
    obtain ⟨aMatch, haMatch⟩ := h bMove
    exact ⟨aMatch, fun bMove' => by
      obtain ⟨aMatch', haMatch'⟩ := haMatch bMove'
      exact ⟨aMatch', ih haMatch'⟩⟩

-/
