/-!
# Steward Counting — Theorem 1a + 1b (repaired, 2026-12-08)

Repair of the uploaded `StewardCounting_Theorem1a_1b` file, which did
not compile on Lean 4.12.0 (house pin), 4.15.0, or 4.26.0. Repairs:

1. `count_ne_sum` proof term: `Nat.succ_inj.mp h1` was an unknown
   constant on 4.12/4.15 and ill-typed on 4.26 (`h1 : 1 = 2`).
   Replaced with a `decide`-backed disequality. No other change to 1a.
2. `axiom formAt` REMOVED. Under the axiom-zero gate a file may not
   declare its own axiom. `formAt`, `lexicalEntry`, and
   `consonantalRoot` are now PARAMETERS of the match/witness types —
   data to be supplied from the corpus and the named lexicon source,
   not axioms and not stipulated definitions.
3. Root witnesses given their own functions: `lexEq` is equality of
   `lexicalEntry` (Greek), `consEq` is equality of `consonantalRoot`
   (Hebrew, Arabic). The uploaded file used `formAt` for all three,
   collapsing Root into Phrase and making the εὐθέως/εὐθύνατε root
   witness unconstructible.
4. `PhraseMatch` is PARAMETERIZED by its position pair, and
   `PhraseFail p1 p2` is the negation for that pair. The uploaded
   `¬ ∃ _ : PhraseMatch, True` never mentioned its arguments.
5. `Position` is a structure (verse index + word offset), and a form
   is a `List Letter` — not a `Nat` code.

State, unchanged from the checked file:
- 1a: PROVED below (kernel-accepted; see build record).
- 1b: STATED, NOT PROVED. `Target1b` is a Prop definition.
  Do NOT cite it as a proved result.
-/

inductive House | Greek | Hebrew | Arabic
  deriving DecidableEq, Repr

inductive Level | Letter | Word | Verse | Phrase | Root | Corpus | Map
  deriving DecidableEq, Repr

/-- RESTRICTED SUBALPHABET for 1a only — NOT the full Greek Letter.
    Sufficient for this lemma and nothing more.
    A letter is not an integer. 191 never appears here.
    εὐθέως alone needs θ (9), υ (400), ς (200) — none in this type.
    The full table replaces it by design, not by repair. -/
inductive Letter | Alpha | Beta | Gamma | Epsilon | Omega
  deriving DecidableEq, Repr

/-- Frozen Greek table, Greek-only for Theorem 1a.
    Decision, not drift: House argument fixed to Greek here.
    Real values: Alpha = 1, Beta = 2, Gamma = 3, Epsilon = 5, Omega = 800.
    Every value >= 1. No zero-valued atom. -/
def greekValue : Letter → Nat
  | Letter.Alpha => 1
  | Letter.Beta => 2
  | Letter.Gamma => 3
  | Letter.Epsilon => 5
  | Letter.Omega => 800

/-- Parse: tokens + boundaries, separate data. -/
structure Parse (α : Type) where
  tokens : List α
  boundaries : List Nat

/-- Popcount 1: plain count. -/
def countLetters : List Letter → Nat
  | [] => 0
  | _ :: xs => 1 + countLetters xs

/-- Popcount 2: value-sum. Greek table, Greek-only Theorem 1a. -/
def sumLetters : List Letter → Nat
  | [] => 0
  | l :: xs => greekValue l + sumLetters xs

/-! ## Theorem 1a: count ≠ sum, witnessed by [Beta] -/

theorem count_singleton_beta : countLetters [Letter.Beta] = 1 := rfl

theorem sum_singleton_beta : sumLetters [Letter.Beta] = 2 := rfl

theorem count_ne_sum : countLetters ≠ sumLetters := by
  intro h
  have h1 : countLetters [Letter.Beta] = sumLetters [Letter.Beta] := by rw [h]
  rw [count_singleton_beta, sum_singleton_beta] at h1
  -- h1 : 1 = 2, contradiction
  exact (by decide : (1 : Nat) ≠ 2) h1

/-! ## Target 1b: STATED, NOT PROVED — the 191 separation, at verse / corpus level

Do NOT cite Target1b as a proved result. It is a Prop definition:
a target declared before execution, per pin discipline.
Proof, when built, must be by finite enumeration over a corpus
GENERATED from streams through the count and sum folds, or
mechanically imported from the pin index and checked
stream-sum = total (two-way verification). Never hand-entered
(count, sum) pairs. Otherwise the proof checks numbers someone
typed, not numbers the fold produces. -/

/-- A verse, at Verse level: its count and its sum are
    carried as data, not derived from an arbitrary List Letter.
    The corpus is the finite list of actual verses.
    PROOF REQUIREMENT for Target1b: corpus terms must be GENERATED
    (streams through folds, or pin-index import + stream-sum check),
    never hand-entered. -/
structure Verse where
  count : Nat
  sum : Nat

/-- Corpus: finite list of actual verses.
    Opaque here: data to be supplied by enumeration.
    No claim about its contents is made in this file. -/
abbrev Corpus := List Verse

/-- 1b, stated as a Prop — NOT proved, NOT axiomatised.
    To prove it: finite enumeration over the pin index.
    Count side: exactly three verses with count = 191:
      Revelation 6:8; Quran 4:176; Quran 57:27.
    Sum side: no verse among the 37,376 totals 191.
    Until the enumeration is in the project, this stays
    a stated target. -/
def Target1b (corpus : Corpus) : Prop :=
  (∃ v ∈ corpus, v.count = 191) ∧
  (∀ v ∈ corpus, v.sum ≠ 191)

/-! ## Theorem 2 types (repaired): FAIL is negation, not a Match instance

No axioms in this section. The text function and the root functions
are PARAMETERS: data to be supplied from the frozen corpus and from
the named lexicon / consonantal-analysis source. No lexicon version
is invented; the source is carried as a name in each witness. -/

/-- A position: one occurrence in the corpus, identified by verse
    index and word offset within the verse. An identifier only —
    no form, root, or value is encoded in it. -/
structure Position where
  verse : Nat
  word : Nat
  deriving DecidableEq, Repr

/-- A surface form: the letter list of the word at a position.
    Built on the current `Letter`; when the full Greek table
    replaces the restricted subalphabet, `Form` follows it. -/
abbrev Form := List Letter

/-- PhraseMatch for one pair of positions, under a supplied text
    function: same surface form standing again. -/
structure PhraseMatch (formAt : Position → Form) (p1 p2 : Position) : Type where
  ne : p1 ≠ p2
  formEq : formAt p1 = formAt p2

/-- Phrase FAIL for one pair: no PhraseMatch for THIS pair.
    A negation, not a PhraseMatch instance. -/
def PhraseFail (formAt : Position → Form) (p1 p2 : Position) : Prop :=
  ¬ Nonempty (PhraseMatch formAt p1 p2)

/-- Greek root witness: LEXICAL equality. `lexicalEntry` maps a
    position to its lexicon entry (headword, as a name);
    `lexSource` names the lexicon. Name only — no banked lexicon
    version exists, and none is invented here. -/
structure GreekRootWitness (lexicalEntry : Position → String) (p1 p2 : Position) : Type where
  ne : p1 ≠ p2
  lexEq : lexicalEntry p1 = lexicalEntry p2
  lexSource : String

/-- Hebrew root witness: CONSONANTAL equality. `consonantalRoot`
    maps a position to its consonantal skeleton (as a name);
    `consSource` names the analysis source. -/
structure HebrewRootWitness (consonantalRoot : Position → String) (p1 p2 : Position) : Type where
  ne : p1 ≠ p2
  consEq : consonantalRoot p1 = consonantalRoot p2
  consSource : String

/-- Arabic root witness: CONSONANTAL equality, same witness family
    as Hebrew. -/
structure ArabicRootWitness (consonantalRoot : Position → String) (p1 p2 : Position) : Type where
  ne : p1 ≠ p2
  consEq : consonantalRoot p1 = consonantalRoot p2
  consSource : String

/-- RootMatch: house-indexed, no generic form, no coercion between
    houses. There is no function PhraseMatch → RootMatch, no function
    RootMatch → PhraseMatch, and no function String → RootMatch:
    a string prefix is not a witness. -/
inductive RootMatch (lexicalEntry consonantalRoot : Position → String) : House → Type
  | greek {p1 p2 : Position} :
      GreekRootWitness lexicalEntry p1 p2 → RootMatch lexicalEntry consonantalRoot House.Greek
  | hebrew {p1 p2 : Position} :
      HebrewRootWitness consonantalRoot p1 p2 → RootMatch lexicalEntry consonantalRoot House.Hebrew
  | arabic {p1 p2 : Position} :
      ArabicRootWitness consonantalRoot p1 p2 → RootMatch lexicalEntry consonantalRoot House.Arabic

-- End. Next: Theorem 2 — 2a phrase side (provable from streams),
-- 2b root side (stated target until the lexicon witness is data).
