/-!
# The Tapestry — Tanakh 37-Neh, part 2 of 2

Every verse of this part entered as its word list and
recomputed in-kernel to Pym's (letters, total) pair.
Generated from the frozen text; per-verse two-way
verification during generation (letters and fold against
the frozen pair, cross-checked against Pym;
PIN-INDEX-FULL-2026-12-08.tsv, SHA-256
f465b38e29e066ac93f8962f763c9837de04e0dda6048d5aed46fd560e031f7e).
Marks and elision signs skipped as non-letters
(VALUE-TABLES v1), every skip judged by the check.
-/

/- Long verses (Revelation 20:4 is 269 letters; Quran 2:282
   is 551) exceed the default elaborator heartbeat budget
   as nested list literals — measured on the first canary,
   2026-12-08. The budget is lifted for these files; the
   kernel's rfl checks are unaffected. -/
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The three houses (the frame, restated — these files stand alone). -/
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


/-- Nehemiah 13:27 (Pym 57, 4265). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .MemFinal],
    [.He, .Nun, .Shin, .Mem, .Ayin],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Mem, .Ayin, .Lamed],
    [.Bet, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 57 ∧ verseTotal .Hebrew v1_0 = 4265 := ⟨rfl, rfl⟩

/-- Nehemiah 13:28 (Pym 53, 2041). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Het, .Tav, .NunFinal],
    [.Lamed, .Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.He, .Het, .Resh, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Resh, .Yod, .Het, .He, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 53 ∧ verseTotal .Hebrew v1_1 = 2041 := ⟨rfl, rfl⟩

/-- Nehemiah 13:29 (Pym 38, 1382). -/
def v1_2 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .He],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Lamed],
    [.Gimel, .Alef, .Lamed, .Yod],
    [.He, .Kaf, .He, .Nun, .He],
    [.Vav, .Bet, .Resh, .Yod, .Tav],
    [.He, .Kaf, .He, .Nun, .He],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 38 ∧ verseTotal .Hebrew v1_2 = 1382 := ⟨rfl, rfl⟩

/-- Nehemiah 13:30 (Pym 48, 3239). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Tet, .He, .Resh, .Tav, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Nun, .Kaf, .Resh],
    [.Vav, .Alef, .Ayin, .Mem, .Yod, .Dalet, .He],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .Tav],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 48 ∧ verseTotal .Hebrew v1_3 = 3239 := ⟨rfl, rfl⟩

/-- Nehemiah 13:31 (Pym 45, 2352). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Resh, .Bet, .NunFinal],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Mem, .Zayin, .Mem, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Bet, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Zayin, .Kaf, .Resh, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Tet, .Vav, .Bet, .He]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 45 ∧ verseTotal .Hebrew v1_4 = 2352 := ⟨rfl, rfl⟩
