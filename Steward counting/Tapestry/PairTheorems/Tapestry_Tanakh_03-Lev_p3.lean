/-!
# The Tapestry — Tanakh 03-Lev, part 3 of 3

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


/-- Leviticus 26:22 (Pym 65, 5632). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Shin, .Kaf, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Yod, .Tav, .He],
    [.Alef, .Tav],
    [.Bet, .He, .Mem, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Mem, .Ayin, .Yod, .Tet, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Mem, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 65 ∧ verseTotal .Hebrew v2_0 = 5632 := ⟨rfl, rfl⟩

/-- Leviticus 26:23 (Pym 28, 1759). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Ayin, .Mem, .Yod],
    [.Qof, .Resh, .Yod]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 28 ∧ verseTotal .Hebrew v2_1 = 1759 := ⟨rfl, rfl⟩

/-- Leviticus 26:24 (Pym 46, 3071). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Bet, .Qof, .Resh, .Yod],
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 46 ∧ verseTotal .Hebrew v2_2 = 3071 := ⟨rfl, rfl⟩

/-- Leviticus 26:25 (Pym 66, 5583). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Nun, .Qof, .Mem, .Tav],
    [.Nun, .Qof, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 66 ∧ verseTotal .Hebrew v2_3 = 5583 := ⟨rfl, rfl⟩

/-- Leviticus 26:26 (Pym 68, 4859). -/
def v2_4 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Bet, .Resh, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Tet, .He],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Pe, .Vav],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Het, .Mem, .Kaf, .MemFinal],
    [.Bet, .Tav, .Nun, .Vav, .Resh],
    [.Alef, .Het, .Dalet],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Het, .Mem, .Kaf, .MemFinal],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 68 ∧ verseTotal .Hebrew v2_4 = 4859 := ⟨rfl, rfl⟩

/-- Leviticus 26:27 (Pym 29, 2277). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Qof, .Resh, .Yod]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 29 ∧ verseTotal .Hebrew v2_5 = 2277 := ⟨rfl, rfl⟩

/-- Leviticus 26:28 (Pym 44, 3650). -/
def v2_6 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Bet, .Het, .Mem, .Tav],
    [.Qof, .Resh, .Yod],
    [.Vav, .Yod, .Samekh, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 44 ∧ verseTotal .Hebrew v2_6 = 3650 := ⟨rfl, rfl⟩

/-- Leviticus 26:29 (Pym 29, 2608). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Shin, .Resh],
    [.Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 29 ∧ verseTotal .Hebrew v2_7 = 2608 := ⟨rfl, rfl⟩

/-- Leviticus 26:30 (Pym 68, 6055). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Mem, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .Mem, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Gimel, .Resh, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Gimel, .Resh, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Gimel, .Ayin, .Lamed, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 68 ∧ verseTotal .Hebrew v2_8 = 6055 := ⟨rfl, rfl⟩

/-- Leviticus 26:31 (Pym 49, 4116). -/
def v2_9 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Het, .Resh, .Bet, .He],
    [.Vav, .He, .Shin, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Yod, .Het],
    [.Bet, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het, .Kaf, .MemFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 49 ∧ verseTotal .Hebrew v2_9 = 4116 := ⟨rfl, rfl⟩

/-- Leviticus 26:32 (Pym 38, 2483). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Mem, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .He]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 38 ∧ verseTotal .Hebrew v2_10 = 2483 := ⟨rfl, rfl⟩

/-- Leviticus 26:33 (Pym 58, 3715). -/
def v2_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Zayin, .Resh, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Yod, .Qof, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Het, .Resh, .Bet, .He]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 58 ∧ verseTotal .Hebrew v2_11 = 3715 := ⟨rfl, rfl⟩

/-- Leviticus 26:34 (Pym 64, 7425). -/
def v2_12 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Resh, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Shin, .Mem, .He],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Zayin],
    [.Tav, .Shin, .Bet, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Resh, .Tsadi, .Tav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod, .He]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 64 ∧ verseTotal .Hebrew v2_12 = 7425 := ⟨rfl, rfl⟩

/-- Leviticus 26:35 (Pym 42, 5255). -/
def v2_13 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Shin, .Mem, .He],
    [.Tav, .Shin, .Bet, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Bet, .Tav, .He],
    [.Bet, .Shin, .Bet, .Tav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Shin, .Bet, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 42 ∧ verseTotal .Hebrew v2_13 = 5255 := ⟨rfl, rfl⟩

/-- Leviticus 26:36 (Pym 75, 4706). -/
def v2_14 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Mem, .Resh, .KafFinal],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Dalet, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Ayin, .Lamed, .He],
    [.Nun, .Dalet, .PeFinal],
    [.Vav, .Nun, .Samekh, .Vav],
    [.Mem, .Nun, .Samekh, .Tav],
    [.Het, .Resh, .Bet],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Resh, .Dalet, .PeFinal]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 75 ∧ verseTotal .Hebrew v2_14 = 4706 := ⟨rfl, rfl⟩

/-- Leviticus 26:37 (Pym 53, 2812). -/
def v2_15 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Shin, .Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Kaf, .Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Resh, .Dalet, .PeFinal],
    [.Alef, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Qof, .Vav, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 53 ∧ verseTotal .Hebrew v2_15 = 2812 := ⟨rfl, rfl⟩

/-- Leviticus 26:38 (Pym 29, 1411). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 29 ∧ verseTotal .Hebrew v2_16 = 1411 := ⟨rfl, rfl⟩

/-- Leviticus 26:39 (Pym 50, 3429). -/
def v2_17 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .MemFinal],
    [.Yod, .Mem, .Qof, .Vav],
    [.Bet, .Ayin, .Vav, .Nun, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .PeFinal],
    [.Bet, .Ayin, .Vav, .Nun, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Mem, .Qof, .Vav]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 50 ∧ verseTotal .Hebrew v2_17 = 3429 := ⟨rfl, rfl⟩

/-- Leviticus 26:40 (Pym 53, 3892). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod],
    [.Vav, .Alef, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Qof, .Resh, .Yod]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 53 ∧ verseTotal .Hebrew v2_18 = 3892 := ⟨rfl, rfl⟩

/-- Leviticus 26:41 (Pym 63, 3312). -/
def v2_19 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .KafFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Bet, .Qof, .Resh, .Yod],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Vav],
    [.Alef, .Zayin],
    [.Yod, .Kaf, .Nun, .Ayin],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.He, .Ayin, .Resh, .Lamed],
    [.Vav, .Alef, .Zayin],
    [.Yod, .Resh, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .MemFinal]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 63 ∧ verseTotal .Hebrew v2_19 = 3312 := ⟨rfl, rfl⟩

/-- Leviticus 26:42 (Pym 60, 5288). -/
def v2_20 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Yod, .Ayin, .Qof, .Vav, .Bet],
    [.Vav, .Alef, .PeFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Alef, .PeFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Zayin, .Kaf, .Resh],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Zayin, .Kaf, .Resh]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 60 ∧ verseTotal .Hebrew v2_20 = 5288 := ⟨rfl, rfl⟩

/-- Leviticus 26:43 (Pym 78, 6760). -/
def v2_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Mem, .He, .MemFinal],
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod, .He],
    [.Bet, .He, .Shin, .Mem, .He],
    [.Mem, .He, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Yod, .Resh, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Yod, .Ayin, .NunFinal],
    [.Vav, .Bet, .Yod, .Ayin, .NunFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Gimel, .Ayin, .Lamed, .He],
    [.Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 78 ∧ verseTotal .Hebrew v2_21 = 6760 := ⟨rfl, rfl⟩

/-- Leviticus 26:44 (Pym 73, 4640). -/
def v2_22 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Gimel, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.Bet, .He, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Alef, .Samekh, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Gimel, .Ayin, .Lamed, .Tav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Lamed, .He, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 73 ∧ verseTotal .Hebrew v2_22 = 4640 := ⟨rfl, rfl⟩

/-- Leviticus 26:45 (Pym 70, 5053). -/
def v2_23 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 70 ∧ verseTotal .Hebrew v2_23 = 5053 := ⟨rfl, rfl⟩

/-- Leviticus 26:46 (Pym 61, 4170). -/
def v2_24 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Vav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 61 ∧ verseTotal .Hebrew v2_24 = 4170 := ⟨rfl, rfl⟩

/-- Leviticus 27:1 (Pym 18, 895). -/
def v2_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 18 ∧ verseTotal .Hebrew v2_25 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 27:2 (Pym 48, 3477). -/
def v2_26 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Lamed, .Alef],
    [.Nun, .Dalet, .Resh],
    [.Bet, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Nun, .Pe, .Shin, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 48 ∧ verseTotal .Hebrew v2_26 = 3477 := ⟨rfl, rfl⟩

/-- Leviticus 27:3 (Pym 62, 4937). -/
def v2_27 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.He, .Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 62 ∧ verseTotal .Hebrew v2_27 = 4937 := ⟨rfl, rfl⟩

/-- Leviticus 27:4 (Pym 26, 1662). -/
def v2_28 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Qof, .Bet, .He],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 26 ∧ verseTotal .Hebrew v2_28 = 1662 := ⟨rfl, rfl⟩

/-- Leviticus 27:5 (Pym 63, 5305). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.He, .Zayin, .Kaf, .Resh],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Vav, .Lamed, .Nun, .Qof, .Bet, .He],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 63 ∧ verseTotal .Hebrew v2_29 = 5305 := ⟨rfl, rfl⟩

/-- Leviticus 27:6 (Pym 67, 5065). -/
def v2_30 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.He, .Zayin, .Kaf, .Resh],
    [.Het, .Mem, .Shin, .He],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Nun, .Qof, .Bet, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 67 ∧ verseTotal .Hebrew v2_30 = 5065 := ⟨rfl, rfl⟩

/-- Leviticus 27:7 (Pym 56, 4500). -/
def v2_31 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Qof, .Lamed],
    [.Vav, .Lamed, .Nun, .Qof, .Bet, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 56 ∧ verseTotal .Hebrew v2_31 = 4500 := ⟨rfl, rfl⟩

/-- Leviticus 27:8 (Pym 69, 3781). -/
def v2_32 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .KafFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet],
    [.He, .Nun, .Dalet, .Resh],
    [.Yod, .Ayin, .Resh, .Yod, .Kaf, .Nun, .Vav],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 69 ∧ verseTotal .Hebrew v2_32 = 3781 := ⟨rfl, rfl⟩

/-- Leviticus 27:9 (Pym 53, 3108). -/
def v2_33 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Mem, .Mem, .Nun, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 53 ∧ verseTotal .Hebrew v2_33 = 3108 := ⟨rfl, rfl⟩

/-- Leviticus 27:10 (Pym 73, 3702). -/
def v2_34 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Het, .Lamed, .Yod, .Pe, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Resh],
    [.Alef, .Tav, .Vav],
    [.Tet, .Vav, .Bet],
    [.Bet, .Resh, .Ayin],
    [.Alef, .Vav],
    [.Resh, .Ayin],
    [.Bet, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.He, .Mem, .Resh],
    [.Yod, .Mem, .Yod, .Resh],
    [.Bet, .He, .Mem, .He],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Mem, .Vav, .Resh, .Tav, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 73 ∧ verseTotal .Hebrew v2_34 = 3702 := ⟨rfl, rfl⟩

/-- Leviticus 27:11 (Pym 58, 2450). -/
def v2_35 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Tet, .Mem, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Mem, .Mem, .Nun, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 58 ∧ verseTotal .Hebrew v2_35 = 2450 := ⟨rfl, rfl⟩

/-- Leviticus 27:12 (Pym 40, 1724). -/
def v2_36 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Yod, .KafFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.Kaf, .Ayin, .Resh, .Kaf, .KafFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .NunFinal],
    [.Yod, .He, .Yod, .He]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 40 ∧ verseTotal .Hebrew v2_36 = 1724 := ⟨rfl, rfl⟩

/-- Leviticus 27:13 (Pym 28, 1510). -/
def v2_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Gimel, .Alef, .Lamed],
    [.Yod, .Gimel, .Alef, .Lamed, .Nun, .He],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Het, .Mem, .Yod, .Shin, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Kaf, .KafFinal]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 28 ∧ verseTotal .Hebrew v2_37 = 1510 := ⟨rfl, rfl⟩

/-- Leviticus 27:14 (Pym 69, 4398). -/
def v2_38 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Ayin, .Resh, .Yod, .Kaf, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Qof, .Vav, .MemFinal]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 69 ∧ verseTotal .Hebrew v2_38 = 4398 := ⟨rfl, rfl⟩

/-- Leviticus 27:15 (Pym 46, 2941). -/
def v2_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Mem, .Qof, .Dalet, .Yod, .Shin],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Het, .Mem, .Yod, .Shin, .Yod, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Vav]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 46 ∧ verseTotal .Hebrew v2_39 = 2941 := ⟨rfl, rfl⟩

/-- Leviticus 27:16 (Pym 63, 4483). -/
def v2_40 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Shin, .Dalet, .He],
    [.Alef, .Het, .Zayin, .Tav, .Vav],
    [.Yod, .Qof, .Dalet, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Lamed, .Pe, .Yod],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Zayin, .Resh, .Ayin],
    [.Het, .Mem, .Resh],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 63 ∧ verseTotal .Hebrew v2_40 = 4483 := ⟨rfl, rfl⟩

/-- Leviticus 27:17 (Pym 28, 2103). -/
def v2_41 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Mem, .Shin, .Nun, .Tav],
    [.He, .Yod, .Bet, .Lamed],
    [.Yod, .Qof, .Dalet, .Yod, .Shin],
    [.Shin, .Dalet, .He, .Vav],
    [.Kaf, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Yod, .Qof, .Vav, .MemFinal]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 28 ∧ verseTotal .Hebrew v2_41 = 2103 := ⟨rfl, rfl⟩

/-- Leviticus 27:18 (Pym 69, 5246). -/
def v2_42 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Het, .Resh],
    [.He, .Yod, .Bet, .Lamed],
    [.Yod, .Qof, .Dalet, .Yod, .Shin],
    [.Shin, .Dalet, .He, .Vav],
    [.Vav, .Het, .Shin, .Bet],
    [.Lamed, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Tav],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Yod, .Bet, .Lamed],
    [.Vav, .Nun, .Gimel, .Resh, .Ayin],
    [.Mem, .Ayin, .Resh, .Kaf, .KafFinal]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 69 ∧ verseTotal .Hebrew v2_42 = 5246 := ⟨rfl, rfl⟩

/-- Leviticus 27:19 (Pym 50, 3388). -/
def v2_43 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Gimel, .Alef, .Lamed],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.He, .Mem, .Qof, .Dalet, .Yod, .Shin],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Het, .Mem, .Shin, .Yod, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Qof, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 50 ∧ verseTotal .Hebrew v2_43 = 3388 := ⟨rfl, rfl⟩

/-- Leviticus 27:20 (Pym 43, 2564). -/
def v2_44 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Kaf, .Resh],
    [.Alef, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 43 ∧ verseTotal .Hebrew v2_44 = 2564 := ⟨rfl, rfl⟩

/-- Leviticus 27:21 (Pym 46, 2872). -/
def v2_45 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Bet, .Yod, .Bet, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Shin, .Dalet, .He],
    [.He, .Het, .Resh, .MemFinal],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Het, .Zayin, .Tav, .Vav]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 46 ∧ verseTotal .Hebrew v2_45 = 2872 := ⟨rfl, rfl⟩

/-- Leviticus 27:22 (Pym 37, 3136). -/
def v2_46 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Dalet, .He],
    [.Mem, .Qof, .Nun, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Shin, .Dalet, .He],
    [.Alef, .Het, .Zayin, .Tav, .Vav],
    [.Yod, .Qof, .Dalet, .Yod, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 37 ∧ verseTotal .Hebrew v2_46 = 3136 := ⟨rfl, rfl⟩

/-- Leviticus 27:23 (Pym 57, 4296). -/
def v2_47 : VerseOf .Hebrew := [
    [.Vav, .Het, .Shin, .Bet],
    [.Lamed, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Samekh, .Tav],
    [.He, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Yod, .Bet, .Lamed],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 57 ∧ verseTotal .Hebrew v2_47 = 4296 := ⟨rfl, rfl⟩

/-- Leviticus 27:24 (Pym 43, 3855). -/
def v2_48 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Yod, .Vav, .Bet, .Lamed],
    [.Yod, .Shin, .Vav, .Bet],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Qof, .Nun, .He, .Vav],
    [.Mem, .Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Het, .Zayin, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 43 ∧ verseTotal .Hebrew v2_48 = 3855 := ⟨rfl, rfl⟩

/-- Leviticus 27:25 (Pym 35, 2530). -/
def v2_49 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Resh, .He],
    [.Yod, .He, .Yod, .He],
    [.He, .Shin, .Qof, .Lamed]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 35 ∧ verseTotal .Hebrew v2_49 = 2530 := ⟨rfl, rfl⟩

/-- Leviticus 27:26 (Pym 53, 3226). -/
def v2_50 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Kaf, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Dalet, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .Vav],
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Resh],
    [.Alef, .MemFinal],
    [.Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 53 ∧ verseTotal .Hebrew v2_50 = 3226 := ⟨rfl, rfl⟩

/-- Leviticus 27:27 (Pym 54, 2344). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Bet, .He, .Mem, .He],
    [.He, .Tet, .Mem, .Alef, .He],
    [.Vav, .Pe, .Dalet, .He],
    [.Bet, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Het, .Mem, .Shin, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Vav, .Nun, .Mem, .Kaf, .Resh],
    [.Bet, .Ayin, .Resh, .Kaf, .KafFinal]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 54 ∧ verseTotal .Hebrew v2_51 = 2344 := ⟨rfl, rfl⟩

/-- Leviticus 27:28 (Pym 83, 4598). -/
def v2_52 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Kaf, .Lamed],
    [.Het, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Resh, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Vav, .Mem, .Shin, .Dalet, .He],
    [.Alef, .Het, .Zayin, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Resh, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 83 ∧ verseTotal .Hebrew v2_52 = 4598 := ⟨rfl, rfl⟩

/-- Leviticus 27:29 (Pym 31, 2229). -/
def v2_53 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Het, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Resh, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Dalet, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 31 ∧ verseTotal .Hebrew v2_53 = 2229 := ⟨rfl, rfl⟩

/-- Leviticus 27:30 (Pym 42, 2598). -/
def v2_54 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Resh, .Yod],
    [.He, .Ayin, .TsadiFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 42 ∧ verseTotal .Hebrew v2_54 = 2598 := ⟨rfl, rfl⟩

/-- Leviticus 27:31 (Pym 32, 2122). -/
def v2_55 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Gimel, .Alef, .Lamed],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Ayin, .Shin, .Resh, .Vav],
    [.Het, .Mem, .Shin, .Yod, .Tav, .Vav],
    [.Yod, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 32 ∧ verseTotal .Hebrew v2_55 = 2122 := ⟨rfl, rfl⟩

/-- Leviticus 27:32 (Pym 48, 4157). -/
def v2_56 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Bet, .Qof, .Resh],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Bet, .Tet],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 48 ∧ verseTotal .Hebrew v2_56 = 4157 := ⟨rfl, rfl⟩

/-- Leviticus 27:33 (Pym 63, 3288). -/
def v2_57 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Qof, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Resh, .Nun, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.He, .Mem, .Resh],
    [.Yod, .Mem, .Yod, .Resh, .Nun, .Vav],
    [.Vav, .He, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Mem, .Vav, .Resh, .Tav, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 63 ∧ verseTotal .Hebrew v2_57 = 3288 := ⟨rfl, rfl⟩

/-- Leviticus 27:34 (Pym 40, 2922). -/
def v2_58 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 40 ∧ verseTotal .Hebrew v2_58 = 2922 := ⟨rfl, rfl⟩
