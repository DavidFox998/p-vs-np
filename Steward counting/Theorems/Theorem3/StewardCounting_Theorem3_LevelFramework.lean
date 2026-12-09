/-!
# Theorem 3 — the Level framework (2026-12-08)

Built on David's word in the Steward count room, 2026-12-08.
Spec: STRUCTURE-ANALYSIS-2026-12-08.md, "Beginning the relation
to Lean," with David's fixed vocabulary (houses Greek | Hebrew |
Arabic; levels Letter | Word | Verse | Phrase | Root | Corpus |
Map — Phrase and Root separate, per PHRASE-ROOT-BOUNDARY; no
Meaning level; no hash fields in the structures).

## Declaration, before execution
Claims, all decidable, all discharged inside this file:
- Frame: three houses, seven levels, pairwise distinct.
- Three letter types and three value functions, one per house,
  from VALUE-TABLES v1 (frozen 2026-11-27; standard values,
  final forms at base value). Never one merged table: a letter
  of one house cannot be fed to another house's function —
  the type forbids it.
- Word and verse values are the same fold at two types; the
  letter count is the second popcount (the length fold).
- 3a (Letter, positive): 60 is a letter value in every house
  (ξ / ס / ס — Greek Xi, Hebrew Samekh, Arabic Seen).
- 3b (Letter, refusal): 131, 191, 226 are letter values in NO
  house — exhaustive over the three finite letter types.
- 3c (Word, positives): εὐθέως folds to 1419 and ἄξιον folds
  to 191 (Greek house; ἄξιον at Matthew 3:8, verified against
  the frozen text during construction).
- 3d (capstone): the level relativity of 191 in one statement —
  absent at Letter level in every house, present at Word
  level — the two conjuncts different propositions by
  construction, their indices part of their types.
- The Map-level bridge pin (419 + 1000 = 1419) passes; the
  Map-level non-meeting (Δαυίδ 419 Greek ≠ داوود 21 Arabic)
  stands as a refusal.
Falsifier: any of 131/191/226 attained by a letter of the
frozen tables kills 3b; either word witness folding to any
other value kills 3c; a table mis-encoded against VALUE-TABLES
v1 kills the rfl/decide proofs at build. The build is the
falsifier's execution.
NOT claimed here: the verse-total absence of 191 (proved in
StewardCounting_Target1b_PROOF.lean, sum191_none — a separate
file, cross-referenced, not re-proved); the word-level census
of 191 (recounted during construction: 355 occurrences —
NT 65, Tanakh 228, Quran 62 — and 74 distinct forms, two-way
verified per verse against the frozen totals; the structure
analysis's parenthetical "308 words" is reproduced by neither
count and is flagged in the Theorem 3 record for David's
ruling; this file claims attainment, not the census).
-/

/- Recursion headroom is not needed in this file; every check is
   over a finite letter type or a short witness list. -/

/-- The three houses. Never merged: each has its own letter
    type and its own value function. -/
inductive House
  | Greek | Hebrew | Arabic
  deriving DecidableEq, Repr

/-- The seven levels, as David fixed them. Phrase and Root are
    separate levels (PHRASE-ROOT-BOUNDARY). -/
inductive Level
  | Letter | Word | Verse | Phrase | Root | Corpus | Map
  deriving DecidableEq, Repr

/-- The houses are pairwise distinct. -/
theorem houses_nodup : [House.Greek, House.Hebrew, House.Arabic].Nodup := by decide

/-- The levels are pairwise distinct — seven, not one. -/
theorem levels_nodup :
    [Level.Letter, Level.Word, Level.Verse, Level.Phrase,
     Level.Root, Level.Corpus, Level.Map].Nodup := by decide

/-! ## The three letter types and the three value functions
    (VALUE-TABLES v1, frozen 2026-11-27) -/

/-- Greek letters, isopsephy forms (24 + final sigma). -/
inductive GreekLetter
  | Alpha | Beta | Gamma | Delta | Epsilon | Zeta | Eta | Theta
  | Iota | Kappa | Lambda | Mu | Nu | Xi | Omicron | Pi | Rho
  | Sigma | SigmaFinal | Tau | Upsilon | Phi | Chi | Psi | Omega
  deriving DecidableEq, Repr

/-- The Greek table: one function, this house only. -/
def greekValue : GreekLetter → Nat
  | .Alpha => 1 | .Beta => 2 | .Gamma => 3 | .Delta => 4
  | .Epsilon => 5 | .Zeta => 7 | .Eta => 8 | .Theta => 9
  | .Iota => 10 | .Kappa => 20 | .Lambda => 30 | .Mu => 40
  | .Nu => 50 | .Xi => 60 | .Omicron => 70 | .Pi => 80
  | .Rho => 100 | .Sigma => 200 | .SigmaFinal => 200 | .Tau => 300
  | .Upsilon => 400 | .Phi => 500 | .Chi => 600 | .Psi => 700
  | .Omega => 800

/-- Hebrew letters (22 + 5 final forms, standard values;
    finals at base value, the standard-stream convention). -/
inductive HebrewLetter
  | Alef | Bet | Gimel | Dalet | He | Vav | Zayin | Het | Tet
  | Yod | Kaf | KafFinal | Lamed | Mem | MemFinal | Nun
  | NunFinal | Samekh | Ayin | Pe | PeFinal | Tsadi | TsadiFinal
  | Qof | Resh | Shin | Tav
  deriving DecidableEq, Repr

/-- The Hebrew table: one function, this house only. -/
def hebrewValue : HebrewLetter → Nat
  | .Alef => 1 | .Bet => 2 | .Gimel => 3 | .Dalet => 4 | .He => 5
  | .Vav => 6 | .Zayin => 7 | .Het => 8 | .Tet => 9 | .Yod => 10
  | .Kaf => 20 | .KafFinal => 20 | .Lamed => 30 | .Mem => 40
  | .MemFinal => 40 | .Nun => 50 | .NunFinal => 50
  | .Samekh => 60 | .Ayin => 70 | .Pe => 80 | .PeFinal => 80
  | .Tsadi => 90 | .TsadiFinal => 90 | .Qof => 100 | .Resh => 200
  | .Shin => 300 | .Tav => 400

/-- Arabic letters in abjad order (28). -/
inductive ArabicLetter
  | Alif | Ba | Jim | Dal | Ha | Waw | Zay | Hha | Tta | Ya
  | Kaf | Lam | Mim | Nun | Seen | Ain | Fa | Sad | Qaf | Ra
  | Shin | Ta | Tha | Kha | Dhal | Dad | Zah | Ghain
  deriving DecidableEq, Repr

/-- The Arabic table (abjad): one function, this house only. -/
def arabicValue : ArabicLetter → Nat
  | .Alif => 1 | .Ba => 2 | .Jim => 3 | .Dal => 4 | .Ha => 5
  | .Waw => 6 | .Zay => 7 | .Hha => 8 | .Tta => 9 | .Ya => 10
  | .Kaf => 20 | .Lam => 30 | .Mim => 40 | .Nun => 50
  | .Seen => 60 | .Ain => 70 | .Fa => 80 | .Sad => 90
  | .Qaf => 100 | .Ra => 200 | .Shin => 300 | .Ta => 400
  | .Tha => 500 | .Kha => 600 | .Dhal => 700 | .Dad => 800
  | .Zah => 900 | .Ghain => 1000

/-- Letters are house-typed: the letter type is a family over
    House, so a Greek letter is not a Hebrew letter and cannot
    be passed where one is expected. -/
def LetterOf : House → Type
  | .Greek => GreekLetter
  | .Hebrew => HebrewLetter
  | .Arabic => ArabicLetter

/-- The value function is house-indexed with the letter: three
    functions behind one name, dispatched by the house index —
    never one merged table. -/
def value : (h : House) → LetterOf h → Nat
  | .Greek, l => greekValue l
  | .Hebrew, l => hebrewValue l
  | .Arabic, l => arabicValue l

/-! ## The folds: the same fold at two types, and the second
    popcount (POPCOUNT-LAYERS) -/

/-- A word is a list of letters of one house. -/
abbrev WordOf (h : House) := List (LetterOf h)

/-- A verse is a list of words of one house. -/
abbrev VerseOf (h : House) := List (WordOf h)

/-- Word value: the fold of the house's value function. -/
def wordValue (h : House) (w : WordOf h) : Nat :=
  w.foldr (fun l acc => value h l + acc) 0

/-- Word count: the second popcount at word level — how many
    letters, not what they are worth. -/
def wordCount (h : House) (w : WordOf h) : Nat := w.length

/-- Verse total: the same fold, one type up. -/
def verseTotal (h : House) (v : VerseOf h) : Nat :=
  v.foldr (fun w acc => wordValue h w + acc) 0

/-- Verse count: the second popcount, one type up. -/
def verseCount (h : House) (v : VerseOf h) : Nat :=
  v.foldr (fun w acc => wordCount h w + acc) 0

/-- The fold at two types agrees on a one-word verse — the
    construction that makes L2 and L3 different Props about
    different terms, not a collapse. -/
theorem fold_two_types (h : House) (w : WordOf h) :
    verseTotal h [w] = wordValue h w ∧ verseCount h [w] = wordCount h w :=
  ⟨rfl, rfl⟩

/-! ## A pin: a decidable equality, with its level and corpus
    attached (PIN-PROVENANCE; no hash fields — David's rule) -/

/-- A pin is data: house, level and corpus in its type; the two
    numbers and nothing else in its body. -/
structure Pin (h : House) (l : Level) (corpus : String) where
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-- A pin's verdict is mechanical: anyone holding the corpus
    can re-measure. -/
def Pin.pass {h : House} {l : Level} {c : String} (p : Pin h l c) : Bool :=
  p.lhs == p.rhs

/-- The one pinned bridge of the name pins (L6): Δαυίδ's 419
    and the thousand of εὐθέως's last two letters meet 1419. -/
def bridgePin : Pin .Greek .Map "virtue-map name pins" :=
  ⟨1419, 419 + 1000⟩

/-- The bridge pin passes. -/
theorem bridge_pin_pass : bridgePin.pass = true := rfl

/-- The non-meeting, pinned as a pin (L6 refusal): the same
    name in two houses does NOT meet — Δαυίδ (Greek) 419,
    داوود (Arabic abjad: 4+1+6+6+4) 21. -/
theorem nonmeeting_david : (419 : Nat) ≠ 21 := by decide

/-! ## 3a — Letter level, positive: 60 in every house -/

/-- 60 is a letter value in every house: ξ, ס, س. -/
theorem sixty_everywhere :
    value .Greek .Xi = 60 ∧ value .Hebrew .Samekh = 60 ∧
    value .Arabic .Seen = 60 :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3b — Letter level, refusal: 131, 191, 226 in no house.
    Exhaustive over the finite letter types: cases on the
    letter, decide on the value. -/

/-- No Greek letter is worth 131, 191 or 226. -/
theorem greek_letter_refusals : ∀ l : GreekLetter,
    greekValue l ≠ 131 ∧ greekValue l ≠ 191 ∧ greekValue l ≠ 226 := by
  intro l; cases l <;> decide

/-- No Hebrew letter is worth 131, 191 or 226. -/
theorem hebrew_letter_refusals : ∀ l : HebrewLetter,
    hebrewValue l ≠ 131 ∧ hebrewValue l ≠ 191 ∧ hebrewValue l ≠ 226 := by
  intro l; cases l <;> decide

/-- No Arabic letter is worth 131, 191 or 226. -/
theorem arabic_letter_refusals : ∀ l : ArabicLetter,
    arabicValue l ≠ 131 ∧ arabicValue l ≠ 191 ∧ arabicValue l ≠ 226 := by
  intro l; cases l <;> decide

/-- 3b as one statement, through the house-indexed value. -/
theorem letter_refusals : ∀ (h : House) (l : LetterOf h),
    value h l ≠ 131 ∧ value h l ≠ 191 ∧ value h l ≠ 226 := by
  intro h l
  cases h with
  | Greek => exact greek_letter_refusals l
  | Hebrew => exact hebrew_letter_refusals l
  | Arabic => exact arabic_letter_refusals l

/-! ## 3c — Word level, positives -/

/-- εὐθέως as a Greek word: ε υ θ ε ω ς. -/
def eutheosWord : WordOf .Greek :=
  [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal]

/-- εὐθέως = 1419 exactly at word level (John 6:21; the whole
    verse is 6,772 — the word is not the verse). -/
theorem word_eutheos : wordValue .Greek eutheosWord = 1419 := rfl

/-- ἄξιον as a Greek word: α ξ ι ο ν (Matthew 3:8). -/
def axionWord : WordOf .Greek :=
  [.Alpha, .Xi, .Iota, .Omicron, .Nu]

/-- ἄξιον = 191 at word level. -/
theorem word_axion : wordValue .Greek axionWord = 191 := rfl

/-! ## 3d — Capstone: the level relativity of 191 -/

/-- Attainment at Letter level: some letter of the house is
    worth n. A Letter-indexed proposition. -/
def LetterAttained (h : House) (n : Nat) : Prop :=
  ∃ l : LetterOf h, value h l = n

/-- Attainment at Word level: some word of the house folds
    to n. A Word-indexed proposition — a different Prop from
    LetterAttained by construction, not by convention. -/
def WordAttained (h : House) (n : Nat) : Prop :=
  ∃ w : WordOf h, wordValue h w = n

/-- **Theorem 3.** The same integer is a different fact at
    different levels: 191 is attained at Word level and refused
    at Letter level in every house, and 1419 is attained at
    Word level — simultaneously, without contradiction, because
    the level is part of the proposition. (Its verse-total
    refusal is Target1b's sum191_none, proved in its own file;
    its letter-count presence is Target1b's first half.) -/
theorem level_relativity_191 :
    (∀ h : House, ¬ LetterAttained h 191) ∧
    WordAttained .Greek 191 ∧
    WordAttained .Greek 1419 :=
  ⟨fun h ⟨l, hl⟩ => (letter_refusals h l).2.1 hl,
   ⟨axionWord, word_axion⟩,
   ⟨eutheosWord, word_eutheos⟩⟩

-- Board after this file builds green:
-- 1a PROVED · Target1b PROVED · 2a PROVED (Phrase)
-- Target2b PROVED · Trap phrase PROVED · Target2c PROVED
-- Theorem 3 (Level framework) PROVED
