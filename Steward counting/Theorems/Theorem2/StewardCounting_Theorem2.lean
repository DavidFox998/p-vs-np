/-!
# Steward Counting — Theorem 2 (opened 2026-12-08)

Footing (David's word, 2026-12-08): Psalm 110:1 — "Sit at my right
hand, until I make your enemies your footstool." The footing is the
footstool verse. Cited as the opening's footing only: NOT a pin,
NOT measured in this file.

Opened on the agreed footing — the 1a/1b split applied again:

- 2a, PHRASE side: PROVED here, from the frozen corpus streams.
  Phrase PASS: εὐθέως at John 6:21 and at Matthew 4:20 (same form).
  Phrase FAIL: εὐθέως (John 6:21) vs εὐθύνατε (John 1:23) — forms
  differ, proved as a negation, not as a Match instance.
- 2b, ROOT side: STATED, NOT PROVED. Root PASS for the same pair
  rests on the lexicon; root equality is not a string fact.
  `Target2b` states it under a SUPPLIED `lexicalEntry` function.
  It becomes provable only when that function exists as data from
  a named lexicon source. A hand-written `lexicalEntry` assigning
  both words to εὐθύς would be stipulation — the greekValue-191
  trap in a new place — and is refused here by construction:
  this file contains no `lexicalEntry` definition at all.

Data provenance for 2a (frozen corpus, VALUE-TABLES v1, 2026-11-27;
word = one MorphGNT row; accents stripped):
- John 6:21 (75 letters, total 6,772): εὐθεως is word 9 of 18.
- Matthew 4:20 (40 letters, total 5,972): εὐθεως is word 3 of 8.
- John 1:23 (72 letters, total 11,145): εὐθυνατε is word 8 of 16.
Forms below are the corpus spellings, letter by letter, and their
fold values are proved in-file against the banked word values:
εὐθέως = 1,419; εὐθύνατε = 1,170 (two-way verification).

Positions in this file are the three banked OCCURRENCES themselves
(an occurrence-indexed position), superseding the Nat placeholder
in the Theorem 1 file's tail. The εὐθυμέω trap pair is NOT in this
file; it awaits its own declaration.
-/

/-- The full Greek letter type of the frozen table (VALUE-TABLES v1).
    24 letters, plus SigmaFinal as its own constructor: ς is a
    distinct surface letter with σ's value, and surface identity is
    what Phrase level measures. -/
inductive GreekLetter
  | Alpha | Beta | Gamma | Delta | Epsilon | Zeta | Eta | Theta
  | Iota | Kappa | Lambda | Mu | Nu | Xi | Omicron | Pi | Rho
  | Sigma | SigmaFinal | Tau | Upsilon | Phi | Chi | Psi | Omega
  deriving DecidableEq, Repr

/-- The frozen Greek table (isopsephy, VALUE-TABLES v1, 2026-11-27).
    Every value >= 1. No zero-valued atom. -/
def greekValue : GreekLetter → Nat
  | .Alpha => 1 | .Beta => 2 | .Gamma => 3 | .Delta => 4
  | .Epsilon => 5 | .Zeta => 7 | .Eta => 8 | .Theta => 9
  | .Iota => 10 | .Kappa => 20 | .Lambda => 30 | .Mu => 40
  | .Nu => 50 | .Xi => 60 | .Omicron => 70 | .Pi => 80
  | .Rho => 100 | .Sigma => 200 | .SigmaFinal => 200
  | .Tau => 300 | .Upsilon => 400 | .Phi => 500 | .Chi => 600
  | .Psi => 700 | .Omega => 800

/-- A surface form: a letter list. Phrase level measures these. -/
abbrev Form := List GreekLetter

/-- The fold over a form: the one popcount of Letter/Word/Verse. -/
def formValue : Form → Nat
  | [] => 0
  | l :: ls => greekValue l + formValue ls

/-- The three banked occurrences. These ARE the positions of
    Theorem 2: an occurrence, not a number. -/
inductive Occurrence | Jn621 | Mt420 | Jn123
  deriving DecidableEq, Repr

/-- Corpus reference and 1-based word position of each occurrence,
    read from the frozen NT TSVs. Provenance data, carried beside
    the forms — not derived from them. -/
def refOf : Occurrence → String × Nat
  | .Jn621 => ("John 6:21", 9)
  | .Mt420 => ("Matthew 4:20", 3)
  | .Jn123 => ("John 1:23", 8)

/-- The surface form at each occurrence, letter by letter, in the
    corpus's accent-stripped spelling:
    εὐθέως = ε υ θ ε ω ς; εὐθύνατε = ε υ θ υ ν α τ ε. -/
def formOf : Occurrence → Form
  | .Jn621 => [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal]
  | .Mt420 => [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal]
  | .Jn123 => [.Epsilon, .Upsilon, .Theta, .Upsilon, .Nu, .Alpha, .Tau, .Epsilon]

/-! ## Form values, proved against the banked word values -/

theorem formOf_Jn621_value : formValue (formOf .Jn621) = 1419 := rfl

theorem formOf_Mt420_value : formValue (formOf .Mt420) = 1419 := rfl

theorem formOf_Jn123_value : formValue (formOf .Jn123) = 1170 := rfl

/-! ## 2a — Phrase side: PASS and FAIL, both proved -/

/-- PhraseMatch for one pair of occurrences: same surface form
    standing again. -/
structure PhraseMatch (a b : Occurrence) : Type where
  ne : a ≠ b
  formEq : formOf a = formOf b

/-- Phrase FAIL for one pair: no PhraseMatch for THIS pair.
    A negation, not a Match instance. -/
def PhraseFail (a b : Occurrence) : Prop :=
  ¬ Nonempty (PhraseMatch a b)

/-- Phrase PASS: εὐθέως at John 6:21 and at Matthew 4:20 —
    the same form standing again. -/
theorem phrase_pass_Jn621_Mt420 :
    Nonempty (PhraseMatch .Jn621 .Mt420) :=
  ⟨{ ne := by decide, formEq := rfl }⟩

/-- Phrase FAIL: εὐθέως (John 6:21) vs εὐθύνατε (John 1:23) —
    surfaces differ (1,419 ≠ 1,170 is a consequence; the FAIL
    itself is at form level: the letter lists are not equal). -/
theorem phrase_fail_Jn621_Jn123 : PhraseFail .Jn621 .Jn123 := by
  intro h
  obtain ⟨w⟩ := h
  exact (by decide : formOf .Jn621 ≠ formOf .Jn123) w.formEq

/-! ## 2b — Root side: STATED, NOT PROVED

Do NOT cite Target2b as a proved result. It is a Prop definition:
the root claim for the separating pair, declared before its
witness data exists, per pin discipline. -/

/-- Greek root witness for one pair of occurrences, under a
    SUPPLIED lexical-entry function: LEXICAL equality, plus the
    lexicon's name. No function of the surface form can produce
    this witness: form equality is a different field, of a
    different structure, at a different level. -/
structure GreekRootWitness (lexicalEntry : Occurrence → String)
    (a b : Occurrence) : Type where
  ne : a ≠ b
  lexEq : lexicalEntry a = lexicalEntry b
  lexSource : String

/-- 2b, stated as a Prop — NOT proved, NOT axiomatised.
    Claim: under the lexicon's own assignment, εὐθέως (John 6:21)
    and εὐθύνατε (John 1:23) carry the same lexical entry — the
    εὐθύς family — while their forms differ (2a, proved above).
    The pair separates the levels: Phrase FAIL, Root PASS.
    Proof awaits `lexicalEntry` as DATA from a named lexicon
    source (name carried in the witness; no lexicon version is
    banked, and none is invented here). -/
def Target2b (lexicalEntry : Occurrence → String) : Prop :=
  Nonempty (GreekRootWitness lexicalEntry .Jn621 .Jn123)

-- End. The εὐθυμέω trap pair awaits its own declaration.
