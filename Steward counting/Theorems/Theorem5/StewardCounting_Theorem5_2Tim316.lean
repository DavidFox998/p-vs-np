/-!
# Theorem 5 — the entry through 2 Timothy 3:16 (2026-12-08)

Built on David's word in the Steward count room. David's
direction: John 15:10 and Surah Ali 'Imran 3:31–32, the words
ἐλεγμός and θεόπνευστος, 2 Timothy 3:16 (paired with 3:17) —
on the word level. "We could have entered the narrow gate
through 2 Tim 3:16. We need to PYM them through the Tapestry."
The verses were PYM'd first (measured from the frozen text,
word folds summing exactly to the Pym totals); this file is
the proving step: the entry, in the frame.

## Declaration, before execution
- 5a (Word, Greek): θεόπνευστος folds to 1389; ἐλεγμόν — the
  verse's own form — folds to 203; the lemma form ἐλεγμός
  folds to 353, stated as a form beside the verse's word,
  neither blurred into the other.
- 5b (Verse, recomputed in-kernel): the five named verses —
  2 Timothy 3:16 and 3:17, John 15:10, Ali 'Imran 3:31 and
  3:32 — entered as word lists; verseTotal and verseCount
  through the folds must return Pym's pairs exactly:
  (99, 9025), (56, 5375), (102, 12354), (62, 5810), (47, 1840).
  A single wrong letter anywhere fails the build — the
  falsifier is the rfl itself.
- 5c (Word, companions): ἀγάπη folds to 93 (John 15:10, where
  it stands twice); the ḥ-b-b words of 3:31 fold — تحبون 466,
  يحببكم 82 — with رحيم 258 and 3:32's يحب 20, Arabic house.
NOT claimed in-kernel: the hapax censuses — θεόπνευστος
stands exactly once in the NT, ἐλεγμόν exactly once, the
lemma form ἐλεγμός zero times, ἀγάπη 64 times — measured
from the frozen text during preparation and carried in the
Theorem 5 record as census, per the discipline of Theorems
3 and 4. The kernel proves the folds and the verse entries;
the census stands as measured record.
-/

/-- The three houses (the frame, restated — these files
    stand alone). -/
inductive House
  | Greek | Hebrew | Arabic
  deriving DecidableEq, Repr

/-- Greek letters, isopsephy forms (24 + final sigma). -/
inductive GreekLetter
  | Alpha | Beta | Gamma | Delta | Epsilon | Zeta | Eta | Theta
  | Iota | Kappa | Lambda | Mu | Nu | Xi | Omicron | Pi | Rho
  | Sigma | SigmaFinal | Tau | Upsilon | Phi | Chi | Psi | Omega
  deriving DecidableEq, Repr

/-- The Greek table (VALUE-TABLES v1, frozen 2026-11-27). -/
def greekValue : GreekLetter → Nat
  | .Alpha => 1 | .Beta => 2 | .Gamma => 3 | .Delta => 4
  | .Epsilon => 5 | .Zeta => 7 | .Eta => 8 | .Theta => 9
  | .Iota => 10 | .Kappa => 20 | .Lambda => 30 | .Mu => 40
  | .Nu => 50 | .Xi => 60 | .Omicron => 70 | .Pi => 80
  | .Rho => 100 | .Sigma => 200 | .SigmaFinal => 200 | .Tau => 300
  | .Upsilon => 400 | .Phi => 500 | .Chi => 600 | .Psi => 700
  | .Omega => 800

/-- Hebrew letters (22 + 5 finals, standard values). -/
inductive HebrewLetter
  | Alef | Bet | Gimel | Dalet | He | Vav | Zayin | Het | Tet
  | Yod | Kaf | KafFinal | Lamed | Mem | MemFinal | Nun
  | NunFinal | Samekh | Ayin | Pe | PeFinal | Tsadi | TsadiFinal
  | Qof | Resh | Shin | Tav
  deriving DecidableEq, Repr

/-- The Hebrew table (VALUE-TABLES v1). -/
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

/-- The Arabic table, abjad (VALUE-TABLES v1). -/
def arabicValue : ArabicLetter → Nat
  | .Alif => 1 | .Ba => 2 | .Jim => 3 | .Dal => 4 | .Ha => 5
  | .Waw => 6 | .Zay => 7 | .Hha => 8 | .Tta => 9 | .Ya => 10
  | .Kaf => 20 | .Lam => 30 | .Mim => 40 | .Nun => 50
  | .Seen => 60 | .Ain => 70 | .Fa => 80 | .Sad => 90
  | .Qaf => 100 | .Ra => 200 | .Shin => 300 | .Ta => 400
  | .Tha => 500 | .Kha => 600 | .Dhal => 700 | .Dad => 800
  | .Zah => 900 | .Ghain => 1000

/-- Letters are house-typed (Theorem 3's family). -/
def LetterOf : House → Type
  | .Greek => GreekLetter
  | .Hebrew => HebrewLetter
  | .Arabic => ArabicLetter

/-- The house-indexed value function. -/
def value : (h : House) → LetterOf h → Nat
  | .Greek, l => greekValue l
  | .Hebrew, l => hebrewValue l
  | .Arabic, l => arabicValue l

/-- A word is a list of letters of one house. -/
abbrev WordOf (h : House) := List (LetterOf h)

/-- A verse is a list of words of one house. -/
abbrev VerseOf (h : House) := List (WordOf h)

/-- Word value: the fold of the house's value function. -/
def wordValue (h : House) (w : WordOf h) : Nat :=
  w.foldr (fun l acc => value h l + acc) 0

/-- Word count: the second popcount at word level. -/
def wordCount (h : House) (w : WordOf h) : Nat := w.length

/-- Verse total: the same fold, one type up. -/
def verseTotal (h : House) (v : VerseOf h) : Nat :=
  v.foldr (fun w acc => wordValue h w + acc) 0

/-- Verse count: the second popcount, one type up. -/
def verseCount (h : House) (v : VerseOf h) : Nat :=
  v.foldr (fun w acc => wordCount h w + acc) 0

/-- Attainment at Word level (Theorem 3's predicate). -/
def WordAttained (h : House) (n : Nat) : Prop :=
  ∃ w : WordOf h, wordValue h w = n

/-! ## 5a — the two named words of 2 Timothy 3:16 -/

/-- θεόπνευστος — God-breathed: θ ε ο π ν ε υ σ τ ο σ. -/
def theopneustosWord : WordOf .Greek :=
  [.Theta, .Epsilon, .Omicron, .Pi, .Nu, .Epsilon, .Upsilon,
   .Sigma, .Tau, .Omicron, .Sigma]

/-- θεόπνευστος = 1389. -/
theorem word_theopneustos : wordValue .Greek theopneustosWord = 1389 := rfl

/-- ἐλεγμόν — reproof, the verse's own form: ε λ ε γ μ ο ν. -/
def elegmonWord : WordOf .Greek :=
  [.Epsilon, .Lambda, .Epsilon, .Gamma, .Mu, .Omicron, .Nu]

/-- ἐλεγμόν = 203. -/
theorem word_elegmon : wordValue .Greek elegmonWord = 203 := rfl

/-- ἐλεγμός — the lemma form: ε λ ε γ μ ο σ. -/
def elegmosWord : WordOf .Greek :=
  [.Epsilon, .Lambda, .Epsilon, .Gamma, .Mu, .Omicron, .Sigma]

/-- ἐλεγμός = 353 — the lemma's fold, stated as a form beside
    the verse's word (203), neither blurred into the other. -/
theorem word_elegmos : wordValue .Greek elegmosWord = 353 := rfl

/-! ## 5c — companions at word level -/

/-- ἀγάπη — love: α γ α π η (John 15:10, twice standing). -/
def agapeWord : WordOf .Greek := [.Alpha, .Gamma, .Alpha, .Pi, .Eta]

/-- ἀγάπη = 93. -/
theorem word_agape : wordValue .Greek agapeWord = 93 := rfl

/-- تحبون — "you love" (ḥ-b-b; Ali 'Imran 3:31): ت ح ب و ن. -/
def tuhibbunWord : WordOf .Arabic := [.Ta, .Hha, .Ba, .Waw, .Nun]

/-- تحبون = 466. -/
theorem word_tuhibbun : wordValue .Arabic tuhibbunWord = 466 := rfl

/-- يحببكم — "He will love you" (3:31): ي ح ب ب ك م. -/
def yuhbibkumWord : WordOf .Arabic := [.Ya, .Hha, .Ba, .Ba, .Kaf, .Mim]

/-- يحببكم = 82. -/
theorem word_yuhbibkum : wordValue .Arabic yuhbibkumWord = 82 := rfl

/-- رحيم — Merciful (3:31's closing name): ر ح ي م. -/
def rahimWord : WordOf .Arabic := [.Ra, .Hha, .Ya, .Mim]

/-- رحيم = 258. -/
theorem word_rahim : wordValue .Arabic rahimWord = 258 := rfl

/-- يحب — "loves" (3:32): ي ح ب. -/
def yuhibWord : WordOf .Arabic := [.Ya, .Hha, .Ba]

/-- يحب = 20. -/
theorem word_yuhib : wordValue .Arabic yuhibWord = 20 := rfl

/-! ## 5b — the five verses entered, recomputed in-kernel -/

/-- 2 Timothy 3:16, as its sixteen words. -/
def tim316 : VerseOf .Greek :=
  [ [.Pi, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    theopneustosWord,
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Epsilon, .Lambda, .Iota, .Mu, .Omicron, .Sigma],
    [.Pi, .Rho, .Omicron, .Sigma],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma],
    elegmonWord,
    [.Pi, .Rho, .Omicron, .Sigma],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Rho, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta] ]

/-- 2 Timothy 3:16 recomputed: Pym's pair (99, 9025). -/
theorem verse_tim316 :
    verseCount .Greek tim316 = 99 ∧ verseTotal .Greek tim316 = 9025 :=
  ⟨rfl, rfl⟩

/-- 2 Timothy 3:17, the paired verse, as its thirteen words. -/
def tim317 : VerseOf .Greek :=
  [ [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Tau, .Iota, .Omicron, .Sigma],
    [.Eta],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Sigma],
    [.Pi, .Rho, .Omicron, .Sigma],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Rho, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Sigma] ]

/-- 2 Timothy 3:17 recomputed: Pym's pair (56, 5375). -/
theorem verse_tim317 :
    verseCount .Greek tim317 = 56 ∧ verseTotal .Greek tim317 = 5375 :=
  ⟨rfl, rfl⟩

/-- John 15:10, as its twenty-four words. -/
def john1510 : VerseOf .Greek :=
  [ [.Epsilon, .Alpha, .Nu],
    [.Tau, .Alpha, .Sigma],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .Sigma],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    agapeWord,
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .Sigma],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Alpha, .Sigma],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .Sigma],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .Sigma],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    agapeWord ]

/-- John 15:10 recomputed: Pym's pair (102, 12354). -/
theorem verse_john1510 :
    verseCount .Greek john1510 = 102 ∧ verseTotal .Greek john1510 = 12354 :=
  ⟨rfl, rfl⟩

/-- Ali 'Imran 3:31, as its fourteen words. -/
def aliImran331 : VerseOf .Arabic :=
  [ [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    tuhibbunWord,
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Nun, .Ya],
    yuhbibkumWord,
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    rahimWord ]

/-- Ali 'Imran 3:31 recomputed: Pym's pair (62, 5810). -/
theorem verse_aliImran331 :
    verseCount .Arabic aliImran331 = 62 ∧ verseTotal .Arabic aliImran331 = 5810 :=
  ⟨rfl, rfl⟩

/-- Ali 'Imran 3:32, as its eleven words. -/
def aliImran332 : VerseOf .Arabic :=
  [ [.Qaf, .Lam],
    [.Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    yuhibWord,
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun] ]

/-- Ali 'Imran 3:32 recomputed: Pym's pair (47, 1840). -/
theorem verse_aliImran332 :
    verseCount .Arabic aliImran332 = 47 ∧ verseTotal .Arabic aliImran332 = 1840 :=
  ⟨rfl, rfl⟩

/-- **Theorem 5 — the entry through 2 Timothy 3:16.** The
    God-breathed word and the reproof stand at word level,
    each exactly as folded; the five named verses stand
    recomputed at verse level, their Pym pairs returned by
    the folds; the love words of John 15:10 and Ali 'Imran
    stand beside them across two houses. -/
theorem entry_2tim316 :
    WordAttained .Greek 1389 ∧ WordAttained .Greek 203 ∧
    wordValue .Greek elegmosWord = 353 ∧
    WordAttained .Greek 93 ∧
    WordAttained .Arabic 466 ∧ WordAttained .Arabic 82 ∧
    WordAttained .Arabic 258 ∧ WordAttained .Arabic 20 ∧
    verseTotal .Greek tim316 = 9025 ∧
    verseTotal .Arabic aliImran331 = 5810 :=
  ⟨⟨theopneustosWord, word_theopneustos⟩,
   ⟨elegmonWord, word_elegmon⟩,
   word_elegmos,
   ⟨agapeWord, word_agape⟩,
   ⟨tuhibbunWord, word_tuhibbun⟩,
   ⟨yuhbibkumWord, word_yuhbibkum⟩,
   ⟨rahimWord, word_rahim⟩,
   ⟨yuhibWord, word_yuhib⟩,
   verse_tim316.2,
   verse_aliImran331.2⟩

-- Board after this file builds green:
-- Theorems 1–2c closed · Theorem 3 (Level framework) PROVED
-- Theorem 4 (301 profile) PROVED
-- Theorem 5 (2 Timothy 3:16 entry) PROVED
