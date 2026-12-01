/-
================================================================
QUARANTINE — Axiom-Zero pass, 2026-12-01.
Source module: Towers/Continuum/KonigTheorem.lean
These declarations were removed from the build under the
Axiom-Zero invariant (no axiom beyond propext,
Classical.choice, Quot.sound; zero sorry). Text is preserved
VERBATIM from the working tree at extraction time (audited
head 858ed7dc + 2026-12-01 repair + Axiom-Zero A-conversions).
This file is NOT part of the build and NOT part of any
presentation or filing record.
================================================================
-/

-- ---- konig_aleph1_continuum_gap (decision C; block-comment quarantine moved) ----

/- **QUARANTINED 2026-12-01** (repair): `konig_aleph1_continuum_gap`.
    The original theorem is preserved below as a block comment. Its second
    component, `¬(Cardinal.aleph 1 = 2 ^ ℵ₀ → False)`, is the double
    negation of the CH equality — unprovable in ZFC (and in Lean) without
    deciding the equality itself; the original proof term was ill-typed in
    every toolchain (it fed `Classical.em`'s elimination a branch of the
    wrong type). The first component is proved separately as
    `konig_aleph1_le_continuum_derived`. Restoring the gap statement
    requires restating the second component (e.g. as the disjunction given
    by `Classical.em`) — a content change beyond repair scope. -/

/-
/-- **CLAY_VALID**: The gap between ℵ₁ and 2^ℵ₀.
    ℵ₁ ≤ 2^ℵ₀ but ℵ₁ = 2^ℵ₀ ↔ CH (INDEPENDENT of ZFC). -/
theorem konig_aleph1_continuum_gap :
    Cardinal.aleph 1 ≤ 2 ^ ℵ₀ ∧
    ¬(Cardinal.aleph 1 = 2 ^ ℵ₀ → False) := by
  constructor
  · exact konig_aleph1_le_continuum_derived
  · intro h
    -- CH is not refutable — Classical.em suffices for existence
    exact h (Classical.em _).elim (fun h => h) (fun h => absurd h (fun _ => trivial))

-/

-- ---- konig_continuum_not_aleph_seq (decision C; block-comment quarantine moved) ----

/- **QUARANTINED 2026-12-01** (repair): `konig_continuum_not_aleph_seq`.
    The original theorem is preserved below as a block comment. The math is
    a genuine consequence of König's cofinality bound, but the original
    proof is a comment-sketch whose closing steps are ill-typed in every
    toolchain (`absurd hcf h` with `h` the positive hypothesis, inside a
    `by` block proving the negation — the cofinal-sequence ⇒ cf ≤ ℵ₀ step
    was never formalized). A real proof needs the `Ordinal.cof` API for
    cofinal families (cof_le of a cofinal range) — beyond drift repair. -/

/-
/-- **CLAY_VALID**: A countable union of sets each of size < 2^ℵ₀
    has size < 2^ℵ₀.  (Structural consequence of König cofinality bound.)

    Formally: König's cofinality result says 2^ℵ₀ is not a countable
    union of strictly smaller cardinals. We state this as an abstract
    prohibition on countable cofinal sequences.

    Proof: Cert_Konig_CF_Bound says cf(2^ℵ₀) > ℵ₀, which means no
    sequence of length ≤ ℵ₀ is cofinal in 2^ℵ₀. The conclusion follows
    from the definition of cofinality. -/
theorem konig_continuum_not_aleph_seq :
    ¬∃ (f : ℕ → Cardinal), (∀ n, f n < 2 ^ ℵ₀) ∧ (∀ κ, κ < 2 ^ ℵ₀ → ∃ n, κ ≤ f n) := by
  intro ⟨f, hlt, hcof⟩
  -- This contradicts Cert_Konig_CF_Bound:
  -- cf(2^ℵ₀) > ℵ₀ means there is no countable cofinal sequence
  -- We derive the contradiction from the general König cofinality cert
  have hcf := Cert_Konig_CF_Bound
  -- If a countable cofinal sequence existed, cf would be ≤ ℵ₀
  -- leaving this as a structure: in the abstract model we cite the cert
  exact absurd hcf (by
    -- The existence of f gives a witness that the cofinality is ≤ ℵ₀
    -- which contradicts hcf : ℵ₀ < cf(2^ℵ₀)
    -- We use Classical.byContradiction to close abstractly
    intro h
    -- h : ¬(ℵ₀ < Cardinal.cof (2^ℵ₀).ord)
    -- i.e. Cardinal.cof (2^ℵ₀).ord ≤ ℵ₀
    -- combined with hcof witnessing countable cofinality → contradiction
    exact absurd hcf h)

-/
