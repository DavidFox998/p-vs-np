/-!
# The Tapestry — Tanakh 29-Job, part 3 of 3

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


/-- Job 33:20 (Pym 26, 1911). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He, .Mem, .Tav, .Vav],
    [.Het, .Yod, .Tav, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Tav, .Alef, .Vav, .He]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 26 ∧ verseTotal .Hebrew v2_0 = 1911 := ⟨rfl, rfl⟩

/-- Job 33:21 (Pym 27, 2075). -/
def v2_1 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Resh, .Alef, .Yod],
    [.Vav, .Shin, .Pe, .Yod],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 27 ∧ verseTotal .Hebrew v2_1 = 2075 := ⟨rfl, rfl⟩

/-- Job 33:22 (Pym 24, 2872). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Bet],
    [.Lamed, .Shin, .Het, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Het, .Yod, .Tav, .Vav],
    [.Lamed, .Mem, .Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 24 ∧ verseTotal .Hebrew v2_2 = 2872 := ⟨rfl, rfl⟩

/-- Job 33:23 (Pym 38, 1595). -/
def v2_3 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Mem, .Lamed, .Yod, .TsadiFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Nun, .Yod],
    [.Alef, .Lamed, .PeFinal],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Yod, .Shin, .Resh, .Vav]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 38 ∧ verseTotal .Hebrew v2_3 = 1595 := ⟨rfl, rfl⟩

/-- Job 33:24 (Pym 31, 2745). -/
def v2_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Nun, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Dalet, .Ayin, .He, .Vav],
    [.Mem, .Resh, .Dalet, .Tav],
    [.Shin, .Het, .Tav],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Kaf, .Pe, .Resh]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 31 ∧ verseTotal .Hebrew v2_4 = 2745 := ⟨rfl, rfl⟩

/-- Job 33:25 (Pym 26, 2027). -/
def v2_5 : VerseOf .Hebrew := [
    [.Resh, .Tet, .Pe, .Shin],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Nun, .Ayin, .Resh],
    [.Yod, .Shin, .Vav, .Bet],
    [.Lamed, .Yod, .Mem, .Yod],
    [.Ayin, .Lamed, .Vav, .Mem, .Yod, .Vav]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 26 ∧ verseTotal .Hebrew v2_5 = 2027 := ⟨rfl, rfl⟩

/-- Job 33:26 (Pym 44, 3421). -/
def v2_6 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Tav, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Vav, .Yod, .Resh, .Tsadi, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Alef, .Nun, .Vav, .Shin],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 44 ∧ verseTotal .Hebrew v2_6 = 3421 := ⟨rfl, rfl⟩

/-- Job 33:27 (Pym 38, 3101). -/
def v2_7 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .Yod, .Shin, .Resh],
    [.He, .Ayin, .Vav, .Yod, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Vav, .He],
    [.Lamed, .Yod]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 38 ∧ verseTotal .Hebrew v2_7 = 3101 := ⟨rfl, rfl⟩

/-- Job 33:28 (Pym 28, 2800). -/
def v2_8 : VerseOf .Hebrew := [
    [.Pe, .Dalet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Bet, .Shin, .Het, .Tav],
    [.Vav, .Het, .Yod, .Tav, .Yod],
    [.Bet, .Alef, .Vav, .Resh],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 28 ∧ verseTotal .Hebrew v2_8 = 2800 := ⟨rfl, rfl⟩

/-- Job 33:29 (Pym 27, 1553). -/
def v2_9 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Yod, .Pe, .Ayin, .Lamed],
    [.Alef, .Lamed],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Ayin, .MemFinal],
    [.Gimel, .Bet, .Resh]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 27 ∧ verseTotal .Hebrew v2_9 = 1553 := ⟨rfl, rfl⟩

/-- Job 33:30 (Pym 28, 2110). -/
def v2_10 : VerseOf .Hebrew := [
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Nun, .Yod],
    [.Shin, .Het, .Tav],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Bet, .Alef, .Vav, .Resh],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 28 ∧ verseTotal .Hebrew v2_10 = 2110 := ⟨rfl, rfl⟩

/-- Job 33:31 (Pym 26, 1683). -/
def v2_11 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Bet],
    [.Alef, .Yod, .Vav, .Bet],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.He, .Het, .Resh, .Shin],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 26 ∧ verseTotal .Hebrew v2_11 = 1683 := ⟨rfl, rfl⟩

/-- Job 33:32 (Pym 28, 1896). -/
def v2_12 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.He, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 28 ∧ verseTotal .Hebrew v2_12 = 1896 := ⟨rfl, rfl⟩

/-- Job 33:33 (Pym 27, 1682). -/
def v2_13 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.He, .Het, .Resh, .Shin],
    [.Vav, .Alef, .Alef, .Lamed, .Pe, .KafFinal],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 27 ∧ verseTotal .Hebrew v2_13 = 1682 := ⟨rfl, rfl⟩

/-- Job 34:1 (Pym 15, 446). -/
def v2_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 15 ∧ verseTotal .Hebrew v2_14 = 446 := ⟨rfl, rfl⟩

/-- Job 34:2 (Pym 26, 873). -/
def v2_15 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Mem, .Lamed, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin, .Yod, .MemFinal],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Lamed, .Yod]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 26 ∧ verseTotal .Hebrew v2_15 = 873 := ⟨rfl, rfl⟩

/-- Job 34:3 (Pym 24, 922). -/
def v2_16 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Zayin, .NunFinal],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Tav, .Bet, .Het, .NunFinal],
    [.Vav, .Het, .KafFinal],
    [.Yod, .Tet, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 24 ∧ verseTotal .Hebrew v2_16 = 922 := ⟨rfl, rfl⟩

/-- Job 34:4 (Pym 27, 1099). -/
def v2_17 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Pe, .Tet],
    [.Nun, .Bet, .Het, .Resh, .He],
    [.Lamed, .Nun, .Vav],
    [.Nun, .Dalet, .Ayin, .He],
    [.Bet, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Mem, .He],
    [.Tet, .Vav, .Bet]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 27 ∧ verseTotal .Hebrew v2_17 = 1099 := ⟨rfl, rfl⟩

/-- Job 34:5 (Pym 26, 1645). -/
def v2_18 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Yod, .Vav, .Bet],
    [.Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Lamed],
    [.He, .Samekh, .Yod, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Yod]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 26 ∧ verseTotal .Hebrew v2_18 = 1645 := ⟨rfl, rfl⟩

/-- Job 34:6 (Pym 24, 1526). -/
def v2_19 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Alef, .Kaf, .Zayin, .Bet],
    [.Alef, .Nun, .Vav, .Shin],
    [.Het, .Tsadi, .Yod],
    [.Bet, .Lamed, .Yod],
    [.Pe, .Shin, .Ayin]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 24 ∧ verseTotal .Hebrew v2_19 = 1526 := ⟨rfl, rfl⟩

/-- Job 34:7 (Pym 21, 1222). -/
def v2_20 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Kaf, .Alef, .Yod, .Vav, .Bet],
    [.Yod, .Shin, .Tav, .He],
    [.Lamed, .Ayin, .Gimel],
    [.Kaf, .Mem, .Yod, .MemFinal]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 21 ∧ verseTotal .Hebrew v2_20 = 1222 := ⟨rfl, rfl⟩

/-- Job 34:8 (Pym 32, 2344). -/
def v2_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Het],
    [.Lamed, .Het, .Bet, .Resh, .He],
    [.Ayin, .MemFinal],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Lamed, .Lamed, .Kaf, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Resh, .Shin, .Ayin]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 32 ∧ verseTotal .Hebrew v2_21 = 2344 := ⟨rfl, rfl⟩

/-- Job 34:9 (Pym 26, 1541). -/
def v2_22 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Kaf, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Bet, .Resh, .Tsadi, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 26 ∧ verseTotal .Hebrew v2_22 = 1541 := ⟨rfl, rfl⟩

/-- Job 34:10 (Pym 35, 2161). -/
def v2_23 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Lamed, .Bet, .Bet],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Het, .Lamed, .Lamed, .He],
    [.Lamed, .Alef, .Lamed],
    [.Mem, .Resh, .Shin, .Ayin],
    [.Vav, .Shin, .Dalet, .Yod],
    [.Mem, .Ayin, .Vav, .Lamed]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 35 ∧ verseTotal .Hebrew v2_23 = 2161 := ⟨rfl, rfl⟩

/-- Job 34:11 (Pym 28, 1414). -/
def v2_24 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Ayin, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Alef, .Resh, .Het],
    [.Alef, .Yod, .Shin],
    [.Yod, .Mem, .Tsadi, .Alef, .Nun, .Vav]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 28 ∧ verseTotal .Hebrew v2_24 = 1414 := ⟨rfl, rfl⟩

/-- Job 34:12 (Pym 29, 2130). -/
def v2_25 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Shin, .Yod, .Ayin],
    [.Vav, .Shin, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 29 ∧ verseTotal .Hebrew v2_25 = 2130 := ⟨rfl, rfl⟩

/-- Job 34:13 (Pym 24, 1529). -/
def v2_26 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Tav, .Bet, .Lamed],
    [.Kaf, .Lamed, .He]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 24 ∧ verseTotal .Hebrew v2_26 = 1529 := ⟨rfl, rfl⟩

/-- Job 34:14 (Pym 31, 1706). -/
def v2_27 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Bet, .Vav],
    [.Resh, .Vav, .Het, .Vav],
    [.Vav, .Nun, .Shin, .Mem, .Tav, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Alef, .Samekh, .PeFinal]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 31 ∧ verseTotal .Hebrew v2_27 = 1706 := ⟨rfl, rfl⟩

/-- Job 34:15 (Pym 25, 1482). -/
def v2_28 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Vav, .Ayin],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Yod, .Het, .Dalet],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Yod, .Shin, .Vav, .Bet]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 25 ∧ verseTotal .Hebrew v2_28 = 1482 := ⟨rfl, rfl⟩

/-- Job 34:16 (Pym 27, 1261). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Yod, .Nun, .He],
    [.Shin, .Mem, .Ayin, .He],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Mem, .Lamed, .Yod]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 27 ∧ verseTotal .Hebrew v2_29 = 1261 := ⟨rfl, rfl⟩

/-- Job 34:17 (Pym 32, 2661). -/
def v2_30 : VerseOf .Hebrew := [
    [.He, .Alef, .PeFinal],
    [.Shin, .Vav, .Nun, .Alef],
    [.Mem, .Shin, .Pe, .Tet],
    [.Yod, .Het, .Bet, .Vav, .Shin],
    [.Vav, .Alef, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Kaf, .Bet, .Yod, .Resh],
    [.Tav, .Resh, .Shin, .Yod, .Ayin]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 32 ∧ verseTotal .Hebrew v2_30 = 2661 := ⟨rfl, rfl⟩

/-- Job 34:18 (Pym 24, 1225). -/
def v2_31 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Resh, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 24 ∧ verseTotal .Hebrew v2_31 = 1225 := ⟨rfl, rfl⟩

/-- Job 34:19 (Pym 43, 3025). -/
def v2_32 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Pe, .Nun, .Yod],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Kaf, .Resh],
    [.Shin, .Vav, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Dalet, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 43 ∧ verseTotal .Hebrew v2_32 = 3025 := ⟨rfl, rfl⟩

/-- Job 34:20 (Pym 44, 2659). -/
def v2_33 : VerseOf .Hebrew := [
    [.Resh, .Gimel, .Ayin],
    [.Yod, .Mem, .Tav, .Vav],
    [.Vav, .Het, .Tsadi, .Vav, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Yod, .Gimel, .Ayin, .Shin, .Vav],
    [.Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Bet, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Yod, .Dalet]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 44 ∧ verseTotal .Hebrew v2_33 = 2659 := ⟨rfl, rfl⟩

/-- Job 34:21 (Pym 28, 1273). -/
def v2_34 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Ayin, .Dalet, .Yod, .Vav],
    [.Yod, .Resh, .Alef, .He]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 28 ∧ verseTotal .Hebrew v2_34 = 1273 := ⟨rfl, rfl⟩

/-- Job 34:22 (Pym 29, 2304). -/
def v2_35 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .He, .Samekh, .Tav, .Resh],
    [.Shin, .MemFinal],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 29 ∧ verseTotal .Hebrew v2_35 = 2304 := ⟨rfl, rfl⟩

/-- Job 34:23 (Pym 29, 1490). -/
def v2_36 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .He, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 29 ∧ verseTotal .Hebrew v2_36 = 1490 := ⟨rfl, rfl⟩

/-- Job 34:24 (Pym 28, 2138). -/
def v2_37 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Ayin],
    [.Kaf, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Qof, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .MemFinal]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 28 ∧ verseTotal .Hebrew v2_37 = 2138 := ⟨rfl, rfl⟩

/-- Job 34:25 (Pym 28, 744). -/
def v2_38 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Kaf, .Yod, .Resh],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Pe, .KafFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Dalet, .Kaf, .Alef, .Vav]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 28 ∧ verseTotal .Hebrew v2_38 = 744 := ⟨rfl, rfl⟩

/-- Job 34:26 (Pym 21, 2147). -/
def v2_39 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Samekh, .Pe, .Qof, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Resh, .Alef, .Yod, .MemFinal]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 21 ∧ verseTotal .Hebrew v2_39 = 2147 := ⟨rfl, rfl⟩

/-- Job 34:27 (Pym 32, 1900). -/
def v2_40 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Samekh, .Resh, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Shin, .Kaf, .Yod, .Lamed, .Vav]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 32 ∧ verseTotal .Hebrew v2_40 = 1900 := ⟨rfl, rfl⟩

/-- Job 34:28 (Pym 29, 2124). -/
def v2_41 : VerseOf .Hebrew := [
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tsadi, .Ayin, .Qof, .Tav],
    [.Dalet, .Lamed],
    [.Vav, .Tsadi, .Ayin, .Qof, .Tav],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 29 ∧ verseTotal .Hebrew v2_41 = 2124 := ⟨rfl, rfl⟩

/-- Job 34:29 (Pym 48, 2855). -/
def v2_42 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Qof, .Tet],
    [.Vav, .Mem, .Yod],
    [.Yod, .Resh, .Shin, .Ayin],
    [.Vav, .Yod, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod],
    [.Yod, .Shin, .Vav, .Resh, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Het, .Dalet]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 48 ∧ verseTotal .Hebrew v2_42 = 2855 := ⟨rfl, rfl⟩

/-- Job 34:30 (Pym 17, 913). -/
def v2_43 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Nun, .PeFinal],
    [.Mem, .Mem, .Qof, .Shin, .Yod],
    [.Ayin, .MemFinal]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 17 ∧ verseTotal .Hebrew v2_43 = 913 := ⟨rfl, rfl⟩

/-- Job 34:31 (Pym 21, 1171). -/
def v2_44 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Alef, .Mem, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Bet, .Lamed]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 21 ∧ verseTotal .Hebrew v2_44 = 1171 := ⟨rfl, rfl⟩

/-- Job 34:32 (Pym 32, 1727). -/
def v2_45 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Het, .Zayin, .He],
    [.Alef, .Tav, .He],
    [.He, .Resh, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Vav, .Lamed],
    [.Pe, .Ayin, .Lamed, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Yod, .PeFinal]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 32 ∧ verseTotal .Hebrew v2_45 = 1727 := ⟨rfl, rfl⟩

/-- Job 34:33 (Pym 42, 3026). -/
def v2_46 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Lamed, .Mem, .Nun, .He],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Bet, .Het, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Nun, .Yod],
    [.Vav, .Mem, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 42 ∧ verseTotal .Hebrew v2_46 = 3026 := ⟨rfl, rfl⟩

/-- Job 34:34 (Pym 26, 1421). -/
def v2_47 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Lamed, .Bet, .Bet],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Gimel, .Bet, .Resh],
    [.Het, .Kaf, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Yod]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 26 ∧ verseTotal .Hebrew v2_47 = 1421 := ⟨rfl, rfl⟩

/-- Job 34:35 (Pym 28, 1368). -/
def v2_48 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Vav, .Bet],
    [.Lamed, .Alef],
    [.Bet, .Dalet, .Ayin, .Tav],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Bet, .He, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 28 ∧ verseTotal .Hebrew v2_48 = 1368 := ⟨rfl, rfl⟩

/-- Job 34:36 (Pym 30, 1946). -/
def v2_49 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod],
    [.Yod, .Bet, .Het, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Ayin, .Dalet],
    [.Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Tav, .Shin, .Bet, .Tav],
    [.Bet, .Alef, .Nun, .Shin, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 30 ∧ verseTotal .Hebrew v2_49 = 1946 := ⟨rfl, rfl⟩

/-- Job 34:37 (Pym 39, 2084). -/
def v2_50 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Pe, .Shin, .Ayin],
    [.Bet, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Yod, .Samekh, .Pe, .Vav, .Qof],
    [.Vav, .Yod, .Resh, .Bet],
    [.Alef, .Mem, .Resh, .Yod, .Vav],
    [.Lamed, .Alef, .Lamed]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 39 ∧ verseTotal .Hebrew v2_50 = 2084 := ⟨rfl, rfl⟩

/-- Job 35:1 (Pym 14, 445). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 14 ∧ verseTotal .Hebrew v2_51 = 445 := ⟨rfl, rfl⟩

/-- Job 35:2 (Pym 24, 2498). -/
def v2_52 : VerseOf .Hebrew := [
    [.He, .Zayin, .Alef, .Tav],
    [.Het, .Shin, .Bet, .Tav],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Mem, .Resh, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod],
    [.Mem, .Alef, .Lamed]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 24 ∧ verseTotal .Hebrew v2_52 = 2498 := ⟨rfl, rfl⟩

/-- Job 35:3 (Pym 26, 1530). -/
def v2_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Yod, .Samekh, .Kaf, .NunFinal],
    [.Lamed, .KafFinal],
    [.Mem, .He],
    [.Alef, .Ayin, .Yod, .Lamed],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Yod]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 26 ∧ verseTotal .Hebrew v2_53 = 1530 := ⟨rfl, rfl⟩

/-- Job 35:4 (Pym 22, 1361). -/
def v2_54 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Shin, .Yod, .Bet, .KafFinal],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 22 ∧ verseTotal .Hebrew v2_54 = 1361 := ⟨rfl, rfl⟩

/-- Job 35:5 (Pym 27, 1704). -/
def v2_55 : VerseOf .Hebrew := [
    [.He, .Bet, .Tet],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .Shin, .Vav, .Resh],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Gimel, .Bet, .He, .Vav],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 27 ∧ verseTotal .Hebrew v2_55 = 1704 := ⟨rfl, rfl⟩

/-- Job 35:6 (Pym 31, 2642). -/
def v2_56 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Tet, .Alef, .Tav],
    [.Mem, .He],
    [.Tav, .Pe, .Ayin, .Lamed],
    [.Bet, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Pe, .Shin, .Ayin, .Yod, .KafFinal],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 31 ∧ verseTotal .Hebrew v2_56 = 2642 := ⟨rfl, rfl⟩

/-- Job 35:7 (Pym 24, 1810). -/
def v2_57 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.Mem, .He],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Vav],
    [.Mem, .He],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Yod, .Qof, .Het]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 24 ∧ verseTotal .Hebrew v2_57 = 1810 := ⟨rfl, rfl⟩

/-- Job 35:8 (Pym 24, 1764). -/
def v2_58 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Resh, .Shin, .Ayin, .KafFinal],
    [.Vav, .Lamed, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 24 ∧ verseTotal .Hebrew v2_58 = 1764 := ⟨rfl, rfl⟩

/-- Job 35:9 (Pym 29, 1938). -/
def v2_59 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Bet],
    [.Ayin, .Shin, .Vav, .Qof, .Yod, .MemFinal],
    [.Yod, .Zayin, .Ayin, .Yod, .Qof, .Vav],
    [.Yod, .Shin, .Vav, .Ayin, .Vav],
    [.Mem, .Zayin, .Resh, .Vav, .Ayin],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 29 ∧ verseTotal .Hebrew v2_59 = 1938 := ⟨rfl, rfl⟩

/-- Job 35:10 (Pym 29, 1946). -/
def v2_60 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Resh],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .Vav, .He],
    [.Ayin, .Shin, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Bet, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 29 ∧ verseTotal .Hebrew v2_60 = 1946 := ⟨rfl, rfl⟩

/-- Job 35:11 (Pym 30, 1721). -/
def v2_61 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Pe, .Nun, .Vav],
    [.Mem, .Bet, .He, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Het, .Kaf, .Mem, .Nun, .Vav]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 30 ∧ verseTotal .Hebrew v2_61 = 1721 := ⟨rfl, rfl⟩

/-- Job 35:12 (Pym 26, 1348). -/
def v2_62 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 26 ∧ verseTotal .Hebrew v2_62 = 1348 := ⟨rfl, rfl⟩

/-- Job 35:13 (Pym 25, 1732). -/
def v2_63 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Shin, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Vav, .Shin, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Resh, .Nun, .He]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 25 ∧ verseTotal .Hebrew v2_63 = 1732 := ⟨rfl, rfl⟩

/-- Job 35:14 (Pym 32, 2501). -/
def v2_64 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Resh, .Nun, .Vav],
    [.Dalet, .Yod, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Het, .Vav, .Lamed, .Lamed],
    [.Lamed, .Vav]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 32 ∧ verseTotal .Hebrew v2_64 = 2501 := ⟨rfl, rfl⟩

/-- Job 35:15 (Pym 27, 1391). -/
def v2_65 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Pe, .Qof, .Dalet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Bet, .Pe, .Shin],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 27 ∧ verseTotal .Hebrew v2_65 = 1391 := ⟨rfl, rfl⟩

/-- Job 35:16 (Pym 31, 1228). -/
def v2_66 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Vav, .Bet],
    [.He, .Bet, .Lamed],
    [.Yod, .Pe, .Tsadi, .He],
    [.Pe, .Yod, .He, .Vav],
    [.Bet, .Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Yod, .Kaf, .Bet, .Resh]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 31 ∧ verseTotal .Hebrew v2_66 = 1228 := ⟨rfl, rfl⟩

/-- Job 36:1 (Pym 15, 466). -/
def v2_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 15 ∧ verseTotal .Hebrew v2_67 = 466 := ⟨rfl, rfl⟩

/-- Job 36:2 (Pym 28, 1290). -/
def v2_68 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Resh],
    [.Lamed, .Yod],
    [.Zayin, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Het, .Vav, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Alef, .Lamed, .Vav, .He],
    [.Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 28 ∧ verseTotal .Hebrew v2_68 = 1290 := ⟨rfl, rfl⟩

/-- Job 36:3 (Pym 24, 1641). -/
def v2_69 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Alef],
    [.Dalet, .Ayin, .Yod],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Lamed, .Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 24 ∧ verseTotal .Hebrew v2_69 = 1641 := ⟨rfl, rfl⟩

/-- Job 36:4 (Pym 25, 1972). -/
def v2_70 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Qof, .Resh],
    [.Mem, .Lamed, .Yod],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Dalet, .Ayin, .Vav, .Tav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 25 ∧ verseTotal .Hebrew v2_70 = 1972 := ⟨rfl, rfl⟩

/-- Job 36:5 (Pym 23, 758). -/
def v2_71 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Lamed],
    [.Kaf, .Bet, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Alef, .Samekh],
    [.Kaf, .Bet, .Yod, .Resh],
    [.Kaf, .Het],
    [.Lamed, .Bet]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 23 ∧ verseTotal .Hebrew v2_71 = 758 := ⟨rfl, rfl⟩

/-- Job 36:6 (Pym 22, 1709). -/
def v2_72 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 22 ∧ verseTotal .Hebrew v2_72 = 1709 := ⟨rfl, rfl⟩

/-- Job 36:7 (Pym 44, 1940). -/
def v2_73 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Resh, .Ayin],
    [.Mem, .Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .MemFinal],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .Yod, .Gimel, .Bet, .He, .Vav]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 44 ∧ verseTotal .Hebrew v2_73 = 1940 := ⟨rfl, rfl⟩

/-- Job 36:8 (Pym 28, 825). -/
def v2_74 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Zayin, .Qof, .Yod, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Dalet, .Vav, .NunFinal],
    [.Bet, .Het, .Bet, .Lamed, .Yod],
    [.Ayin, .Nun, .Yod]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 28 ∧ verseTotal .Hebrew v2_74 = 825 := ⟨rfl, rfl⟩

/-- Job 36:9 (Pym 26, 1480). -/
def v2_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Pe, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tav, .Gimel, .Bet, .Resh, .Vav]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 26 ∧ verseTotal .Hebrew v2_75 = 1480 := ⟨rfl, rfl⟩

/-- Job 36:10 (Pym 29, 1235). -/
def v2_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.Lamed, .Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Bet, .Vav, .NunFinal],
    [.Mem, .Alef, .Vav, .NunFinal]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 29 ∧ verseTotal .Hebrew v2_76 = 1235 := ⟨rfl, rfl⟩

/-- Job 36:11 (Pym 39, 1388). -/
def v2_77 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Yod, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .Tet, .Vav, .Bet],
    [.Vav, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Nun, .Ayin, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 39 ∧ verseTotal .Hebrew v2_77 = 1388 := ⟨rfl, rfl⟩

/-- Job 36:12 (Pym 32, 1769). -/
def v2_78 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Shin, .Lamed, .Het],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Gimel, .Vav, .Ayin, .Vav],
    [.Kaf, .Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 32 ∧ verseTotal .Hebrew v2_78 = 1769 := ⟨rfl, rfl⟩

/-- Job 36:13 (Pym 27, 1387). -/
def v2_79 : VerseOf .Hebrew := [
    [.Vav, .Het, .Nun, .Pe, .Yod],
    [.Lamed, .Bet],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .PeFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Samekh, .Resh, .MemFinal]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 27 ∧ verseTotal .Hebrew v2_79 = 1387 := ⟨rfl, rfl⟩

/-- Job 36:14 (Pym 22, 2552). -/
def v2_80 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Tav],
    [.Bet, .Nun, .Ayin, .Resh],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Het, .Yod, .Tav, .MemFinal],
    [.Bet, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 22 ∧ verseTotal .Hebrew v2_80 = 2552 := ⟨rfl, rfl⟩

/-- Job 36:15 (Pym 24, 683). -/
def v2_81 : VerseOf .Hebrew := [
    [.Yod, .Het, .Lamed, .TsadiFinal],
    [.Ayin, .Nun, .Yod],
    [.Bet, .Ayin, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Bet, .Lamed, .Het, .TsadiFinal],
    [.Alef, .Zayin, .Nun, .MemFinal]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 24 ∧ verseTotal .Hebrew v2_81 = 683 := ⟨rfl, rfl⟩

/-- Job 36:16 (Pym 42, 3599). -/
def v2_82 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.He, .Samekh, .Yod, .Tav, .KafFinal],
    [.Mem, .Pe, .Yod],
    [.Tsadi, .Resh],
    [.Resh, .Het, .Bet],
    [.Lamed, .Alef],
    [.Mem, .Vav, .Tsadi, .Qof],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Vav, .Nun, .Het, .Tav],
    [.Shin, .Lamed, .Het, .Nun, .KafFinal],
    [.Mem, .Lamed, .Alef],
    [.Dalet, .Shin, .NunFinal]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 42 ∧ verseTotal .Hebrew v2_82 = 3599 := ⟨rfl, rfl⟩

/-- Job 36:17 (Pym 24, 2086). -/
def v2_83 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Yod, .NunFinal],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Dalet, .Yod, .NunFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Yod, .Tav, .Mem, .Kaf, .Vav]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 24 ∧ verseTotal .Hebrew v2_83 = 2086 := ⟨rfl, rfl⟩

/-- Job 36:18 (Pym 27, 1533). -/
def v2_84 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Mem, .He],
    [.Pe, .NunFinal],
    [.Yod, .Samekh, .Yod, .Tav, .KafFinal],
    [.Bet, .Samekh, .Pe, .Qof],
    [.Vav, .Resh, .Bet],
    [.Kaf, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Tet, .KafFinal]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 27 ∧ verseTotal .Hebrew v2_84 = 1533 := ⟨rfl, rfl⟩

/-- Job 36:19 (Pym 24, 1289). -/
def v2_85 : VerseOf .Hebrew := [
    [.He, .Yod, .Ayin, .Resh, .KafFinal],
    [.Shin, .Vav, .Ayin, .KafFinal],
    [.Lamed, .Alef],
    [.Bet, .Tsadi, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Alef, .Mem, .Tsadi, .Yod],
    [.Kaf, .Het]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 24 ∧ verseTotal .Hebrew v2_85 = 1289 := ⟨rfl, rfl⟩

/-- Job 36:20 (Pym 24, 2436). -/
def v2_86 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Alef, .PeFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .MemFinal]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 24 ∧ verseTotal .Hebrew v2_86 = 2436 := ⟨rfl, rfl⟩

/-- Job 36:21 (Pym 28, 2116). -/
def v2_87 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Pe, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Zayin, .He],
    [.Bet, .Het, .Resh, .Tav],
    [.Mem, .Ayin, .Nun, .Yod]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 28 ∧ verseTotal .Hebrew v2_87 = 2116 := ⟨rfl, rfl⟩

/-- Job 36:22 (Pym 23, 819). -/
def v2_88 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Gimel, .Yod, .Bet],
    [.Bet, .Kaf, .Het, .Vav],
    [.Mem, .Yod],
    [.Kaf, .Mem, .He, .Vav],
    [.Mem, .Vav, .Resh, .He]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 23 ∧ verseTotal .Hebrew v2_88 = 819 := ⟨rfl, rfl⟩

/-- Job 36:23 (Pym 27, 1568). -/
def v2_89 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Mem, .Yod],
    [.Alef, .Mem, .Resh],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 27 ∧ verseTotal .Hebrew v2_89 = 1568 := ⟨rfl, rfl⟩

/-- Job 36:24 (Pym 26, 2765). -/
def v2_90 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Gimel, .Yod, .Alef],
    [.Pe, .Ayin, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Resh, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 26 ∧ verseTotal .Hebrew v2_90 = 2765 := ⟨rfl, rfl⟩

/-- Job 36:25 (Pym 23, 866). -/
def v2_91 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Zayin, .Vav],
    [.Bet, .Vav],
    [.Alef, .Nun, .Vav, .Shin],
    [.Yod, .Bet, .Yod, .Tet],
    [.Mem, .Resh, .Het, .Vav, .Qof]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 23 ∧ verseTotal .Hebrew v2_91 = 866 := ⟨rfl, rfl⟩

/-- Job 36:26 (Pym 28, 1652). -/
def v2_92 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Lamed],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Dalet, .Ayin],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Het, .Qof, .Resh]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 28 ∧ verseTotal .Hebrew v2_92 = 1652 := ⟨rfl, rfl⟩

/-- Job 36:27 (Pym 24, 965). -/
def v2_93 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Resh, .Ayin],
    [.Nun, .Tet, .Pe, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Zayin, .Qof, .Vav],
    [.Mem, .Tet, .Resh],
    [.Lamed, .Alef, .Dalet, .Vav]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 24 ∧ verseTotal .Hebrew v2_93 = 965 := ⟨rfl, rfl⟩

/-- Job 36:28 (Pym 25, 1735). -/
def v2_94 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Zayin, .Lamed, .Vav],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Yod, .Resh, .Ayin, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Resh, .Bet]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 25 ∧ verseTotal .Hebrew v2_94 = 1735 := ⟨rfl, rfl⟩

/-- Job 36:29 (Pym 24, 2489). -/
def v2_95 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Alef, .MemFinal],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Pe, .Resh, .Shin, .Yod],
    [.Ayin, .Bet],
    [.Tav, .Shin, .Alef, .Vav, .Tav],
    [.Samekh, .Kaf, .Tav, .Vav]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 24 ∧ verseTotal .Hebrew v2_95 = 2489 := ⟨rfl, rfl⟩

/-- Job 36:30 (Pym 24, 1920). -/
def v2_96 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Pe, .Resh, .Shin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Vav, .Resh, .Vav],
    [.Vav, .Shin, .Resh, .Shin, .Yod],
    [.He, .Yod, .MemFinal],
    [.Kaf, .Samekh, .He]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 24 ∧ verseTotal .Hebrew v2_96 = 1920 := ⟨rfl, rfl⟩

/-- Job 36:31 (Pym 24, 1119). -/
def v2_97 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .MemFinal],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Mem, .Kaf, .Bet, .Yod, .Resh]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 24 ∧ verseTotal .Hebrew v2_97 = 1119 := ⟨rfl, rfl⟩

/-- Job 36:32 (Pym 26, 974). -/
def v2_98 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod, .MemFinal],
    [.Kaf, .Samekh, .He],
    [.Alef, .Vav, .Resh],
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Bet, .Mem, .Pe, .Gimel, .Yod, .Ayin]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 26 ∧ verseTotal .Hebrew v2_98 = 974 := ⟨rfl, rfl⟩

/-- Job 36:33 (Pym 23, 906). -/
def v2_99 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Ayin, .Vav],
    [.Mem, .Qof, .Nun, .He],
    [.Alef, .PeFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 23 ∧ verseTotal .Hebrew v2_99 = 906 := ⟨rfl, rfl⟩

/-- Job 37:1 (Pym 23, 1631). -/
def v2_100 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Lamed, .Zayin, .Alef, .Tav],
    [.Yod, .Het, .Resh, .Dalet],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Yod, .Tav, .Resh],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 23 ∧ verseTotal .Hebrew v2_100 = 1631 := ⟨rfl, rfl⟩

/-- Job 37:2 (Pym 26, 1436). -/
def v2_101 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Bet, .Resh, .Gimel, .Zayin],
    [.Qof, .Lamed, .Vav],
    [.Vav, .He, .Gimel, .He],
    [.Mem, .Pe, .Yod, .Vav],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 26 ∧ verseTotal .Hebrew v2_101 = 1436 := ⟨rfl, rfl⟩

/-- Job 37:3 (Pym 31, 2945). -/
def v2_102 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh, .He, .Vav],
    [.Vav, .Alef, .Vav, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Pe, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 31 ∧ verseTotal .Hebrew v2_102 = 2945 := ⟨rfl, rfl⟩

/-- Job 37:4 (Pym 43, 2050). -/
def v2_103 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Yod, .Shin, .Alef, .Gimel],
    [.Qof, .Vav, .Lamed],
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Alef, .Vav, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Qof, .Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .Vav]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 43 ∧ verseTotal .Hebrew v2_103 = 2050 := ⟨rfl, rfl⟩

/-- Job 37:5 (Pym 31, 2041). -/
def v2_104 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Qof, .Vav, .Lamed, .Vav],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Dalet, .Ayin]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 31 ∧ verseTotal .Hebrew v2_104 = 2041 := ⟨rfl, rfl⟩

/-- Job 37:6 (Pym 35, 2632). -/
def v2_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Shin, .Lamed, .Gimel],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Vav, .Alef],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.Mem, .Tet, .Resh],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.Mem, .Tet, .Resh, .Vav, .Tav],
    [.Ayin, .Zayin, .Vav]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 35 ∧ verseTotal .Hebrew v2_105 = 2632 := ⟨rfl, rfl⟩

/-- Job 37:7 (Pym 28, 1911). -/
def v2_106 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Het, .Tav, .Vav, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Ayin, .Shin, .He, .Vav]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 28 ∧ verseTotal .Hebrew v2_106 = 1911 := ⟨rfl, rfl⟩

/-- Job 37:8 (Pym 26, 2042). -/
def v2_107 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Het, .Yod, .He],
    [.Bet, .Mem, .Vav],
    [.Alef, .Resh, .Bet],
    [.Vav, .Bet, .Mem, .Ayin, .Vav, .Nun, .Tav, .Yod, .He],
    [.Tav, .Shin, .Kaf, .NunFinal]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 26 ∧ verseTotal .Hebrew v2_107 = 2042 := ⟨rfl, rfl⟩

/-- Job 37:9 (Pym 24, 1515). -/
def v2_108 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Het, .Dalet, .Resh],
    [.Tav, .Bet, .Vav, .Alef],
    [.Samekh, .Vav, .Pe, .He],
    [.Vav, .Mem, .Mem, .Zayin, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .He]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 24 ∧ verseTotal .Hebrew v2_108 = 1515 := ⟨rfl, rfl⟩

/-- Job 37:10 (Pym 25, 2173). -/
def v2_109 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Shin, .Mem, .Tav],
    [.Alef, .Lamed],
    [.Yod, .Tav, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Resh, .Het, .Bet],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Vav, .Tsadi, .Qof]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 25 ∧ verseTotal .Hebrew v2_109 = 2173 := ⟨rfl, rfl⟩

/-- Job 37:11 (Pym 23, 1175). -/
def v2_110 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Bet, .Resh, .Yod],
    [.Yod, .Tet, .Resh, .Yod, .Het],
    [.Ayin, .Bet],
    [.Yod, .Pe, .Yod, .TsadiFinal],
    [.Ayin, .Nun, .NunFinal],
    [.Alef, .Vav, .Resh, .Vav]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 23 ∧ verseTotal .Hebrew v2_110 = 1175 := ⟨rfl, rfl⟩

/-- Job 37:12 (Pym 48, 3840). -/
def v2_111 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Samekh, .Bet, .Vav, .Tav],
    [.Mem, .Tav, .He, .Pe, .KafFinal],
    [.Bet, .Tav, .Het, .Bet, .Vav, .Lamed, .Tav, .Vav],
    [.Lamed, .Pe, .Ayin, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tav, .Bet, .Lamed],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 48 ∧ verseTotal .Hebrew v2_111 = 3840 := ⟨rfl, rfl⟩

/-- Job 37:13 (Pym 25, 1045). -/
def v2_112 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tet],
    [.Alef, .MemFinal],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Het, .Samekh, .Dalet],
    [.Yod, .Mem, .Tsadi, .Alef, .He, .Vav]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 25 ∧ verseTotal .Hebrew v2_112 = 1045 := ⟨rfl, rfl⟩

/-- Job 37:14 (Pym 31, 1736). -/
def v2_113 : VerseOf .Hebrew := [
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Ayin, .Mem, .Dalet],
    [.Vav, .He, .Tav, .Bet, .Vav, .Nun, .NunFinal],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Alef, .Lamed]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 31 ∧ verseTotal .Hebrew v2_113 = 1736 := ⟨rfl, rfl⟩

/-- Job 37:15 (Pym 30, 1584). -/
def v2_114 : VerseOf .Hebrew := [
    [.He, .Tav, .Dalet, .Ayin],
    [.Bet, .Shin, .Vav, .MemFinal],
    [.Alef, .Lamed, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .Vav, .Pe, .Yod, .Ayin],
    [.Alef, .Vav, .Resh],
    [.Ayin, .Nun, .Nun, .Vav]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 30 ∧ verseTotal .Hebrew v2_114 = 1584 := ⟨rfl, rfl⟩

/-- Job 37:16 (Pym 27, 2282). -/
def v2_115 : VerseOf .Hebrew := [
    [.He, .Tav, .Dalet, .Ayin],
    [.Ayin, .Lamed],
    [.Mem, .Pe, .Lamed, .Shin, .Yod],
    [.Ayin, .Bet],
    [.Mem, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Dalet, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 27 ∧ verseTotal .Hebrew v2_115 = 2282 := ⟨rfl, rfl⟩

/-- Job 37:17 (Pym 25, 1635). -/
def v2_116 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Het, .Mem, .Yod, .MemFinal],
    [.Bet, .He, .Shin, .Qof, .Tet],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Dalet, .Resh, .Vav, .MemFinal]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 25 ∧ verseTotal .Hebrew v2_116 = 1635 := ⟨rfl, rfl⟩

/-- Job 37:18 (Pym 27, 2016). -/
def v2_117 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Qof, .Yod, .Ayin],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .MemFinal],
    [.Kaf, .Resh, .Alef, .Yod],
    [.Mem, .Vav, .Tsadi, .Qof]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 27 ∧ verseTotal .Hebrew v2_117 = 2016 := ⟨rfl, rfl⟩

/-- Job 37:19 (Pym 28, 1402). -/
def v2_118 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Vav],
    [.Mem, .He],
    [.Nun, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Resh, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Shin, .KafFinal]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 28 ∧ verseTotal .Hebrew v2_118 = 1402 := ⟨rfl, rfl⟩

/-- Job 37:20 (Pym 27, 1363). -/
def v2_119 : VerseOf .Hebrew := [
    [.He, .Yod, .Samekh, .Pe, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Lamed, .Ayin]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 27 ∧ verseTotal .Hebrew v2_119 = 1363 := ⟨rfl, rfl⟩

/-- Job 37:21 (Pym 39, 2772). -/
def v2_120 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Vav, .Resh],
    [.Bet, .He, .Yod, .Resh],
    [.He, .Vav, .Alef],
    [.Bet, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Ayin, .Bet, .Resh, .He],
    [.Vav, .Tav, .Tet, .He, .Resh, .MemFinal]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 39 ∧ verseTotal .Hebrew v2_120 = 2772 := ⟨rfl, rfl⟩

/-- Job 37:22 (Pym 25, 1110). -/
def v2_121 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Yod, .Alef, .Tav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Nun, .Vav, .Resh, .Alef],
    [.He, .Vav, .Dalet]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 25 ∧ verseTotal .Hebrew v2_121 = 1110 := ⟨rfl, rfl⟩

/-- Job 37:23 (Pym 35, 1887). -/
def v2_122 : VerseOf .Hebrew := [
    [.Shin, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Nun, .He, .Vav],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Kaf, .Het],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Resh, .Bet],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 35 ∧ verseTotal .Hebrew v2_122 = 1887 := ⟨rfl, rfl⟩

/-- Job 37:24 (Pym 28, 1136). -/
def v2_123 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Resh, .Alef, .Vav, .He, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .Yod],
    [.Lamed, .Bet]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 28 ∧ verseTotal .Hebrew v2_123 = 1136 := ⟨rfl, rfl⟩

/-- Job 38:1 (Pym 26, 1269). -/
def v2_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Mem, .Nun],
    [.He, .Samekh, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 26 ∧ verseTotal .Hebrew v2_124 = 1269 := ⟨rfl, rfl⟩

/-- Job 38:2 (Pym 23, 1253). -/
def v2_125 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .He],
    [.Mem, .Het, .Shin, .Yod, .KafFinal],
    [.Ayin, .Tsadi, .He],
    [.Bet, .Mem, .Lamed, .Yod, .NunFinal],
    [.Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 23 ∧ verseTotal .Hebrew v2_125 = 1253 := ⟨rfl, rfl⟩

/-- Job 38:3 (Pym 28, 1161). -/
def v2_126 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Resh],
    [.Nun, .Alef],
    [.Kaf, .Gimel, .Bet, .Resh],
    [.Het, .Lamed, .Tsadi, .Yod, .KafFinal],
    [.Vav, .Alef, .Shin, .Alef, .Lamed, .KafFinal],
    [.Vav, .He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 28 ∧ verseTotal .Hebrew v2_126 = 1161 := ⟨rfl, rfl⟩

/-- Job 38:4 (Pym 29, 1502). -/
def v2_127 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Pe, .He],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Yod, .Samekh, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Dalet],
    [.Alef, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 29 ∧ verseTotal .Hebrew v2_127 = 1502 := ⟨rfl, rfl⟩

/-- Job 38:5 (Pym 27, 1335). -/
def v2_128 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Shin, .MemFinal],
    [.Mem, .Mem, .Dalet, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Dalet, .Ayin],
    [.Alef, .Vav],
    [.Mem, .Yod],
    [.Nun, .Tet, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Qof, .Vav]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 27 ∧ verseTotal .Hebrew v2_128 = 1335 := ⟨rfl, rfl⟩

/-- Job 38:6 (Pym 28, 1167). -/
def v2_129 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.He, .Tet, .Bet, .Ayin, .Vav],
    [.Alef, .Vav],
    [.Mem, .Yod],
    [.Yod, .Resh, .He],
    [.Alef, .Bet, .NunFinal],
    [.Pe, .Nun, .Tav, .He]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 28 ∧ verseTotal .Hebrew v2_129 = 1167 := ⟨rfl, rfl⟩

/-- Job 38:7 (Pym 30, 1134). -/
def v2_130 : VerseOf .Hebrew := [
    [.Bet, .Resh, .NunFinal],
    [.Yod, .Het, .Dalet],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.Bet, .Qof, .Resh],
    [.Vav, .Yod, .Resh, .Yod, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 30 ∧ verseTotal .Hebrew v2_130 = 1134 := ⟨rfl, rfl⟩

/-- Job 38:8 (Pym 24, 1050). -/
def v2_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .KafFinal],
    [.Bet, .Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Yod, .MemFinal],
    [.Bet, .Gimel, .Yod, .Het, .Vav],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 24 ∧ verseTotal .Hebrew v2_131 = 1050 := ⟨rfl, rfl⟩

/-- Job 38:9 (Pym 22, 2096). -/
def v2_132 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Mem, .Yod],
    [.Ayin, .Nun, .NunFinal],
    [.Lamed, .Bet, .Shin, .Vav],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed],
    [.Het, .Tav, .Lamed, .Tav, .Vav]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 22 ∧ verseTotal .Hebrew v2_132 = 2096 := ⟨rfl, rfl⟩

/-- Job 38:10 (Pym 27, 1810). -/
def v2_133 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Qof, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .MemFinal],
    [.Bet, .Resh, .Yod, .Het],
    [.Vav, .Dalet, .Lamed, .Tav, .Yod, .MemFinal]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 27 ∧ verseTotal .Hebrew v2_133 = 1810 := ⟨rfl, rfl⟩

/-- Job 38:11 (Pym 35, 2334). -/
def v2_134 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Ayin, .Dalet],
    [.Pe, .He],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Yod, .PeFinal],
    [.Vav, .Pe, .Alef],
    [.Yod, .Shin, .Yod, .Tav],
    [.Bet, .Gimel, .Alef, .Vav, .NunFinal],
    [.Gimel, .Lamed, .Yod, .KafFinal]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 35 ∧ verseTotal .Hebrew v2_134 = 2334 := ⟨rfl, rfl⟩

/-- Job 38:12 (Pym 25, 2116). -/
def v2_135 : VerseOf .Hebrew := [
    [.He, .Mem, .Yod, .Mem, .Yod, .KafFinal],
    [.Tsadi, .Vav, .Yod, .Tav],
    [.Bet, .Qof, .Resh],
    [.Yod, .Dalet, .Ayin, .Tav, .He],
    [.Shin, .Het, .Resh],
    [.Mem, .Qof, .Mem, .Vav]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 25 ∧ verseTotal .Hebrew v2_135 = 2116 := ⟨rfl, rfl⟩

/-- Job 38:13 (Pym 29, 1997). -/
def v2_136 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Het, .Zayin],
    [.Bet, .Kaf, .Nun, .Pe, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Nun, .Ayin, .Resh, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 29 ∧ verseTotal .Hebrew v2_136 = 1997 := ⟨rfl, rfl⟩

/-- Job 38:14 (Pym 27, 2555). -/
def v2_137 : VerseOf .Hebrew := [
    [.Tav, .Tav, .He, .Pe, .KafFinal],
    [.Kaf, .Het, .Mem, .Resh],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Lamed, .Bet, .Vav, .Shin]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 27 ∧ verseTotal .Hebrew v2_137 = 2555 := ⟨rfl, rfl⟩

/-- Job 38:15 (Pym 27, 2519). -/
def v2_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Nun, .Ayin],
    [.Mem, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Vav, .Resh, .MemFinal],
    [.Vav, .Zayin, .Resh, .Vav, .Ayin],
    [.Resh, .Mem, .He],
    [.Tav, .Shin, .Bet, .Resh]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 27 ∧ verseTotal .Hebrew v2_138 = 2519 := ⟨rfl, rfl⟩

/-- Job 38:16 (Pym 27, 2241). -/
def v2_139 : VerseOf .Hebrew := [
    [.He, .Bet, .Alef, .Tav],
    [.Ayin, .Dalet],
    [.Nun, .Bet, .Kaf, .Yod],
    [.Yod, .MemFinal],
    [.Vav, .Bet, .Het, .Qof, .Resh],
    [.Tav, .He, .Vav, .MemFinal],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 27 ∧ verseTotal .Hebrew v2_139 = 2241 := ⟨rfl, rfl⟩

/-- Job 38:17 (Pym 28, 2928). -/
def v2_140 : VerseOf .Hebrew := [
    [.He, .Nun, .Gimel, .Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Vav, .Shin, .Ayin, .Resh, .Yod],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 28 ∧ verseTotal .Hebrew v2_140 = 2928 := ⟨rfl, rfl⟩

/-- Job 38:18 (Pym 27, 2084). -/
def v2_141 : VerseOf .Hebrew := [
    [.He, .Tav, .Bet, .Nun, .Nun, .Tav],
    [.Ayin, .Dalet],
    [.Resh, .Het, .Bet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Dalet],
    [.Alef, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Lamed, .He]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 27 ∧ verseTotal .Hebrew v2_141 = 2084 := ⟨rfl, rfl⟩

/-- Job 38:19 (Pym 27, 1382). -/
def v2_142 : VerseOf .Hebrew := [
    [.Alef, .Yod],
    [.Zayin, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Alef, .Vav, .Resh],
    [.Vav, .Het, .Shin, .KafFinal],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Mem, .Qof, .Mem, .Vav]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 27 ∧ verseTotal .Hebrew v2_142 = 1382 := ⟨rfl, rfl⟩

/-- Job 38:20 (Pym 31, 2456). -/
def v2_143 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Qof, .Het, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Tav, .Bet, .Yod, .NunFinal],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 31 ∧ verseTotal .Hebrew v2_143 = 2456 := ⟨rfl, rfl⟩

/-- Job 38:21 (Pym 25, 1680). -/
def v2_144 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Tav, .Vav, .Lamed, .Dalet],
    [.Vav, .Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 25 ∧ verseTotal .Hebrew v2_144 = 1680 := ⟨rfl, rfl⟩

/-- Job 38:22 (Pym 27, 2984). -/
def v2_145 : VerseOf .Hebrew := [
    [.He, .Bet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Shin, .Lamed, .Gimel],
    [.Vav, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Resh, .Dalet],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 27 ∧ verseTotal .Hebrew v2_145 = 2984 := ⟨rfl, rfl⟩

/-- Job 38:23 (Pym 26, 2546). -/
def v2_146 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Kaf, .Tav, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.Tsadi, .Resh],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Bet],
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 26 ∧ verseTotal .Hebrew v2_146 = 2546 := ⟨rfl, rfl⟩

/-- Job 38:24 (Pym 28, 1342). -/
def v2_147 : VerseOf .Hebrew := [
    [.Alef, .Yod],
    [.Zayin, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Yod, .Het, .Lamed, .Qof],
    [.Alef, .Vav, .Resh],
    [.Yod, .Pe, .TsadiFinal],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 28 ∧ verseTotal .Hebrew v2_147 = 1342 := ⟨rfl, rfl⟩

/-- Job 38:25 (Pym 26, 1915). -/
def v2_148 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Pe, .Lamed, .Gimel],
    [.Lamed, .Shin, .Tet, .PeFinal],
    [.Tav, .Ayin, .Lamed, .He],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Het, .Zayin, .Yod, .Zayin],
    [.Qof, .Lamed, .Vav, .Tav]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 26 ∧ verseTotal .Hebrew v2_148 = 1915 := ⟨rfl, rfl⟩

/-- Job 38:26 (Pym 27, 1357). -/
def v2_149 : VerseOf .Hebrew := [
    [.Lamed, .He, .Mem, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 27 ∧ verseTotal .Hebrew v2_149 = 1357 := ⟨rfl, rfl⟩

/-- Job 38:27 (Pym 27, 1700). -/
def v2_150 : VerseOf .Hebrew := [
    [.Lamed, .He, .Shin, .Bet, .Yod, .Ayin],
    [.Shin, .Alef, .He],
    [.Vav, .Mem, .Shin, .Alef, .He],
    [.Vav, .Lamed, .He, .Tsadi, .Mem, .Yod, .Het],
    [.Mem, .Tsadi, .Alef],
    [.Dalet, .Shin, .Alef]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 27 ∧ verseTotal .Hebrew v2_150 = 1700 := ⟨rfl, rfl⟩

/-- Job 38:28 (Pym 24, 792). -/
def v2_151 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin],
    [.Lamed, .Mem, .Tet, .Resh],
    [.Alef, .Bet],
    [.Alef, .Vav],
    [.Mem, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Gimel, .Lamed, .Yod],
    [.Tet, .Lamed]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 24 ∧ verseTotal .Hebrew v2_151 = 792 := ⟨rfl, rfl⟩

/-- Job 38:29 (Pym 27, 1361). -/
def v2_152 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Mem, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.He, .Qof, .Resh, .Het],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Lamed, .Dalet, .Vav]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 27 ∧ verseTotal .Hebrew v2_152 = 1361 := ⟨rfl, rfl⟩

/-- Job 38:30 (Pym 27, 1657). -/
def v2_153 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Bet, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .Het, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Nun, .Yod],
    [.Tav, .He, .Vav, .MemFinal],
    [.Yod, .Tav, .Lamed, .Kaf, .Dalet, .Vav]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 27 ∧ verseTotal .Hebrew v2_153 = 1657 := ⟨rfl, rfl⟩

/-- Job 38:31 (Pym 30, 3431). -/
def v2_154 : VerseOf .Hebrew := [
    [.He, .Tav, .Qof, .Shin, .Resh],
    [.Mem, .Ayin, .Dalet, .Nun, .Vav, .Tav],
    [.Kaf, .Yod, .Mem, .He],
    [.Alef, .Vav],
    [.Mem, .Shin, .Kaf, .Vav, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Tav, .Pe, .Tav, .Het]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 30 ∧ verseTotal .Hebrew v2_154 = 3431 := ⟨rfl, rfl⟩

/-- Job 38:32 (Pym 28, 2688). -/
def v2_155 : VerseOf .Hebrew := [
    [.He, .Tav, .Tsadi, .Yod, .Alef],
    [.Mem, .Zayin, .Resh, .Vav, .Tav],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Vav, .Ayin, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .He],
    [.Tav, .Nun, .Het, .MemFinal]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 28 ∧ verseTotal .Hebrew v2_155 = 2688 := ⟨rfl, rfl⟩

/-- Job 38:33 (Pym 28, 3032). -/
def v2_156 : VerseOf .Hebrew := [
    [.He, .Yod, .Dalet, .Ayin, .Tav],
    [.Het, .Qof, .Vav, .Tav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Mem, .Shin, .Tet, .Resh, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 28 ∧ verseTotal .Hebrew v2_156 = 3032 := ⟨rfl, rfl⟩

/-- Job 38:34 (Pym 24, 2359). -/
def v2_157 : VerseOf .Hebrew := [
    [.He, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .Shin, .Pe, .Ayin, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .Samekh, .KafFinal]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 24 ∧ verseTotal .Hebrew v2_157 = 2359 := ⟨rfl, rfl⟩

/-- Job 38:35 (Pym 27, 1591). -/
def v2_158 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Lamed, .Het],
    [.Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.He, .Nun, .Nun, .Vav]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 27 ∧ verseTotal .Hebrew v2_158 = 1591 := ⟨rfl, rfl⟩

/-- Job 38:36 (Pym 29, 2238). -/
def v2_159 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Shin, .Tav],
    [.Bet, .Tet, .Het, .Vav, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Alef, .Vav],
    [.Mem, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Shin, .Kaf, .Vav, .Yod],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 29 ∧ verseTotal .Hebrew v2_159 = 2238 := ⟨rfl, rfl⟩

/-- Job 38:37 (Pym 32, 1813). -/
def v2_160 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Vav, .Nun, .Bet, .Lamed, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Shin, .Kaf, .Yod, .Bet]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 32 ∧ verseTotal .Hebrew v2_160 = 1813 := ⟨rfl, rfl⟩

/-- Job 38:38 (Pym 23, 1591). -/
def v2_161 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Qof, .Tav],
    [.Ayin, .Pe, .Resh],
    [.Lamed, .Mem, .Vav, .Tsadi, .Qof],
    [.Vav, .Resh, .Gimel, .Bet, .Yod, .MemFinal],
    [.Yod, .Dalet, .Bet, .Qof, .Vav]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 23 ∧ verseTotal .Hebrew v2_161 = 1591 := ⟨rfl, rfl⟩

/-- Job 38:39 (Pym 27, 2122). -/
def v2_162 : VerseOf .Hebrew := [
    [.He, .Tav, .Tsadi, .Vav, .Dalet],
    [.Lamed, .Lamed, .Bet, .Yod, .Alef],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Het, .Yod, .Tav],
    [.Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Tav, .Mem, .Lamed, .Alef]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 27 ∧ verseTotal .Hebrew v2_162 = 2122 := ⟨rfl, rfl⟩

/-- Job 38:40 (Pym 27, 1612). -/
def v2_163 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Het, .Vav],
    [.Bet, .Mem, .Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Samekh, .Kaf, .He],
    [.Lamed, .Mem, .Vav],
    [.Alef, .Resh, .Bet]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 27 ∧ verseTotal .Hebrew v2_163 = 1612 := ⟨rfl, rfl⟩

/-- Job 38:41 (Pym 40, 1695). -/
def v2_164 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Ayin, .Resh, .Bet],
    [.Tsadi, .Yod, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin, .Vav],
    [.Yod, .Tav, .Ayin, .Vav],
    [.Lamed, .Bet, .Lamed, .Yod],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 40 ∧ verseTotal .Hebrew v2_164 = 1695 := ⟨rfl, rfl⟩

/-- Job 39:1 (Pym 29, 3128). -/
def v2_165 : VerseOf .Hebrew := [
    [.He, .Yod, .Dalet, .Ayin, .Tav],
    [.Ayin, .Tav],
    [.Lamed, .Dalet, .Tav],
    [.Yod, .Ayin, .Lamed, .Yod],
    [.Samekh, .Lamed, .Ayin],
    [.Het, .Lamed, .Lamed],
    [.Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Tav, .Shin, .Mem, .Resh]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 29 ∧ verseTotal .Hebrew v2_165 = 3128 := ⟨rfl, rfl⟩

/-- Job 39:2 (Pym 27, 2983). -/
def v2_166 : VerseOf .Hebrew := [
    [.Tav, .Samekh, .Pe, .Resh],
    [.Yod, .Resh, .Het, .Yod, .MemFinal],
    [.Tav, .Mem, .Lamed, .Alef, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Ayin, .Tav],
    [.Lamed, .Dalet, .Tav, .Nun, .He]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 27 ∧ verseTotal .Hebrew v2_166 = 2983 := ⟨rfl, rfl⟩

/-- Job 39:3 (Pym 30, 2315). -/
def v2_167 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Resh, .Ayin, .Nun, .He],
    [.Yod, .Lamed, .Dalet, .Yod, .He, .NunFinal],
    [.Tav, .Pe, .Lamed, .Het, .Nun, .He],
    [.Het, .Bet, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .He]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 30 ∧ verseTotal .Hebrew v2_167 = 2315 := ⟨rfl, rfl⟩

/-- Job 39:4 (Pym 30, 1151). -/
def v2_168 : VerseOf .Hebrew := [
    [.Yod, .Het, .Lamed, .Mem, .Vav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Bet, .Vav],
    [.Bet, .Bet, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Vav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 30 ∧ verseTotal .Hebrew v2_168 = 1151 := ⟨rfl, rfl⟩

/-- Job 39:5 (Pym 27, 2597). -/
def v2_169 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Shin, .Lamed, .Het],
    [.Pe, .Resh, .Alef],
    [.Het, .Pe, .Shin, .Yod],
    [.Vav, .Mem, .Samekh, .Resh, .Vav, .Tav],
    [.Ayin, .Resh, .Vav, .Dalet],
    [.Mem, .Yod],
    [.Pe, .Tav, .Het]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 27 ∧ verseTotal .Hebrew v2_169 = 2597 := ⟨rfl, rfl⟩

/-- Job 39:6 (Pym 28, 2867). -/
def v2_170 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Ayin, .Resh, .Bet, .He],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Mem, .Shin, .Kaf, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Mem, .Lamed, .Het, .He]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 28 ∧ verseTotal .Hebrew v2_170 = 2867 := ⟨rfl, rfl⟩

/-- Job 39:7 (Pym 28, 2781). -/
def v2_171 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Het, .Qof],
    [.Lamed, .He, .Mem, .Vav, .NunFinal],
    [.Qof, .Resh, .Yod, .He],
    [.Tav, .Shin, .Alef, .Vav, .Tav],
    [.Nun, .Vav, .Gimel, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 28 ∧ verseTotal .Hebrew v2_171 = 2781 := ⟨rfl, rfl⟩

/-- Job 39:8 (Pym 28, 2293). -/
def v2_172 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Vav, .Resh],
    [.He, .Resh, .Yod, .MemFinal],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Kaf, .Lamed],
    [.Yod, .Resh, .Vav, .Qof],
    [.Yod, .Dalet, .Resh, .Vav, .Shin]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 28 ∧ verseTotal .Hebrew v2_172 = 2293 := ⟨rfl, rfl⟩

/-- Job 39:9 (Pym 25, 699). -/
def v2_173 : VerseOf .Hebrew := [
    [.He, .Yod, .Alef, .Bet, .He],
    [.Resh, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .MemFinal],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Vav, .Samekh, .KafFinal]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 25 ∧ verseTotal .Hebrew v2_173 = 699 := ⟨rfl, rfl⟩

/-- Job 39:10 (Pym 32, 3063). -/
def v2_174 : VerseOf .Hebrew := [
    [.He, .Tav, .Qof, .Shin, .Resh],
    [.Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Lamed, .MemFinal],
    [.Ayin, .Bet, .Tav, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Dalet, .Dalet],
    [.Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 32 ∧ verseTotal .Hebrew v2_174 = 3063 := ⟨rfl, rfl⟩

/-- Job 39:11 (Pym 28, 1343). -/
def v2_175 : VerseOf .Hebrew := [
    [.He, .Tav, .Bet, .Tet, .Het],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.Kaf, .Het, .Vav],
    [.Vav, .Tav, .Ayin, .Zayin, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Gimel, .Yod, .Ayin, .KafFinal]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 28 ∧ verseTotal .Hebrew v2_175 = 1343 := ⟨rfl, rfl⟩

/-- Job 39:12 (Pym 27, 1589). -/
def v2_176 : VerseOf .Hebrew := [
    [.He, .Tav, .Alef, .Mem, .Yod, .NunFinal],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Vav, .Bet],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Gimel, .Resh, .Nun, .KafFinal],
    [.Yod, .Alef, .Samekh, .PeFinal]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 27 ∧ verseTotal .Hebrew v2_176 = 1589 := ⟨rfl, rfl⟩

/-- Job 39:13 (Pym 28, 1202). -/
def v2_177 : VerseOf .Hebrew := [
    [.Kaf, .Nun, .PeFinal],
    [.Resh, .Nun, .Nun, .Yod, .MemFinal],
    [.Nun, .Ayin, .Lamed, .Samekh, .He],
    [.Alef, .MemFinal],
    [.Alef, .Bet, .Resh, .He],
    [.Het, .Samekh, .Yod, .Dalet, .He],
    [.Vav, .Nun, .Tsadi, .He]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 28 ∧ verseTotal .Hebrew v2_177 = 1202 := ⟨rfl, rfl⟩

/-- Job 39:14 (Pym 24, 1881). -/
def v2_178 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Tsadi, .Yod, .He],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Tav, .Het, .Mem, .MemFinal]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 24 ∧ verseTotal .Hebrew v2_178 = 1881 := ⟨rfl, rfl⟩

/-- Job 39:15 (Pym 28, 3068). -/
def v2_179 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Kaf, .Het],
    [.Kaf, .Yod],
    [.Resh, .Gimel, .Lamed],
    [.Tav, .Zayin, .Vav, .Resh, .He],
    [.Vav, .Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Tav, .Dalet, .Vav, .Shin, .He]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 28 ∧ verseTotal .Hebrew v2_179 = 3068 := ⟨rfl, rfl⟩

/-- Job 39:16 (Pym 29, 1158). -/
def v2_180 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Yod, .Het],
    [.Bet, .Nun, .Yod, .He],
    [.Lamed, .Lamed, .Alef],
    [.Lamed, .He],
    [.Lamed, .Resh, .Yod, .Qof],
    [.Yod, .Gimel, .Yod, .Ayin, .He],
    [.Bet, .Lamed, .Yod],
    [.Pe, .Het, .Dalet]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 29 ∧ verseTotal .Hebrew v2_180 = 1158 := ⟨rfl, rfl⟩

/-- Job 39:17 (Pym 26, 734). -/
def v2_181 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Shin, .He],
    [.Alef, .Lamed, .Vav, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Het, .Lamed, .Qof],
    [.Lamed, .He],
    [.Bet, .Bet, .Yod, .Nun, .He]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 26 ∧ verseTotal .Hebrew v2_181 = 734 := ⟨rfl, rfl⟩

/-- Job 39:18 (Pym 27, 2657). -/
def v2_182 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .Tav],
    [.Bet, .Mem, .Resh, .Vav, .MemFinal],
    [.Tav, .Mem, .Resh, .Yod, .Alef],
    [.Tav, .Shin, .Het, .Qof],
    [.Lamed, .Samekh, .Vav, .Samekh],
    [.Vav, .Lamed, .Resh, .Kaf, .Bet, .Vav]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 27 ∧ verseTotal .Hebrew v2_182 = 2657 := ⟨rfl, rfl⟩

/-- Job 39:19 (Pym 28, 2592). -/
def v2_183 : VerseOf .Hebrew := [
    [.He, .Tav, .Tav, .NunFinal],
    [.Lamed, .Samekh, .Vav, .Samekh],
    [.Gimel, .Bet, .Vav, .Resh, .He],
    [.He, .Tav, .Lamed, .Bet, .Yod, .Shin],
    [.Tsadi, .Vav, .Alef, .Resh, .Vav],
    [.Resh, .Ayin, .Mem, .He]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 28 ∧ verseTotal .Hebrew v2_183 = 2592 := ⟨rfl, rfl⟩

/-- Job 39:20 (Pym 24, 1604). -/
def v2_184 : VerseOf .Hebrew := [
    [.He, .Tav, .Resh, .Ayin, .Yod, .Shin, .Nun, .Vav],
    [.Kaf, .Alef, .Resh, .Bet, .He],
    [.He, .Vav, .Dalet],
    [.Nun, .Het, .Resh, .Vav],
    [.Alef, .Yod, .Mem, .He]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 24 ∧ verseTotal .Hebrew v2_184 = 1604 := ⟨rfl, rfl⟩

/-- Job 39:21 (Pym 28, 2454). -/
def v2_185 : VerseOf .Hebrew := [
    [.Yod, .Het, .Pe, .Resh, .Vav],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Vav, .Yod, .Shin, .Yod, .Shin],
    [.Bet, .Kaf, .Het],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Nun, .Shin, .Qof]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 28 ∧ verseTotal .Hebrew v2_185 = 2454 := ⟨rfl, rfl⟩

/-- Job 39:22 (Pym 28, 1740). -/
def v2_186 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Het, .Qof],
    [.Lamed, .Pe, .Het, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 28 ∧ verseTotal .Hebrew v2_186 = 1740 := ⟨rfl, rfl⟩

/-- Job 39:23 (Pym 25, 1758). -/
def v2_187 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Resh, .Nun, .He],
    [.Alef, .Shin, .Pe, .He],
    [.Lamed, .He, .Bet],
    [.Het, .Nun, .Yod, .Tav],
    [.Vav, .Kaf, .Yod, .Dalet, .Vav, .NunFinal]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 25 ∧ verseTotal .Hebrew v2_187 = 1758 := ⟨rfl, rfl⟩

/-- Job 39:24 (Pym 32, 2033). -/
def v2_188 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Ayin, .Shin],
    [.Vav, .Resh, .Gimel, .Zayin],
    [.Yod, .Gimel, .Mem, .Alef],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 32 ∧ verseTotal .Hebrew v2_188 = 2033 := ⟨rfl, rfl⟩

/-- Job 39:25 (Pym 41, 3119). -/
def v2_189 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Yod],
    [.Shin, .Pe, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Het],
    [.Vav, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Yod, .Resh, .Yod, .Het],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Resh, .Ayin, .MemFinal],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Resh, .Vav, .Ayin, .He]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 41 ∧ verseTotal .Hebrew v2_189 = 3119 := ⟨rfl, rfl⟩

/-- Job 39:26 (Pym 26, 2156). -/
def v2_190 : VerseOf .Hebrew := [
    [.He, .Mem, .Bet, .Yod, .Nun, .Tav, .KafFinal],
    [.Yod, .Alef, .Bet, .Resh],
    [.Nun, .TsadiFinal],
    [.Yod, .Pe, .Resh, .Shin],
    [.Kaf, .Nun, .Pe, .Vav],
    [.Lamed, .Tav, .Yod, .Mem, .NunFinal]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 26 ∧ verseTotal .Hebrew v2_190 = 2156 := ⟨rfl, rfl⟩

/-- Job 39:27 (Pym 25, 1283). -/
def v2_191 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .KafFinal],
    [.Yod, .Gimel, .Bet, .Yod, .He],
    [.Nun, .Shin, .Resh],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Qof, .Nun, .Vav]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 25 ∧ verseTotal .Hebrew v2_191 = 1283 := ⟨rfl, rfl⟩

/-- Job 39:28 (Pym 26, 1847). -/
def v2_192 : VerseOf .Hebrew := [
    [.Samekh, .Lamed, .Ayin],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Vav, .Yod, .Tav, .Lamed, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .NunFinal],
    [.Samekh, .Lamed, .Ayin],
    [.Vav, .Mem, .Tsadi, .Vav, .Dalet, .He]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 26 ∧ verseTotal .Hebrew v2_192 = 1847 := ⟨rfl, rfl⟩

/-- Job 39:29 (Pym 25, 1286). -/
def v2_193 : VerseOf .Hebrew := [
    [.Mem, .Shin, .MemFinal],
    [.Het, .Pe, .Resh],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Bet, .Yod, .Tet, .Vav]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 25 ∧ verseTotal .Hebrew v2_193 = 1286 := ⟨rfl, rfl⟩

/-- Job 39:30 (Pym 28, 1510). -/
def v2_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .Resh, .Het, .Vav],
    [.Yod, .Ayin, .Lamed, .Ayin, .Vav],
    [.Dalet, .MemFinal],
    [.Vav, .Bet, .Alef, .Shin, .Resh],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 28 ∧ verseTotal .Hebrew v2_194 = 1510 := ⟨rfl, rfl⟩

/-- Job 40:1 (Pym 19, 839). -/
def v2_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 19 ∧ verseTotal .Hebrew v2_195 = 839 := ⟨rfl, rfl⟩

/-- Job 40:2 (Pym 26, 1218). -/
def v2_196 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet],
    [.Ayin, .MemFinal],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Mem, .Vav, .Kaf, .Yod, .Het],
    [.Alef, .Lamed, .Vav, .He],
    [.Yod, .Ayin, .Nun, .Nun, .He]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 26 ∧ verseTotal .Hebrew v2_196 = 1218 := ⟨rfl, rfl⟩

/-- Job 40:3 (Pym 19, 839). -/
def v2_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 19 ∧ verseTotal .Hebrew v2_197 = 839 := ⟨rfl, rfl⟩

/-- Job 40:4 (Pym 25, 1913). -/
def v2_198 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Qof, .Lamed, .Tav, .Yod],
    [.Mem, .He],
    [.Alef, .Shin, .Yod, .Bet, .KafFinal],
    [.Yod, .Dalet, .Yod],
    [.Shin, .Mem, .Tav, .Yod],
    [.Lamed, .Mem, .Vav],
    [.Pe, .Yod]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 25 ∧ verseTotal .Hebrew v2_198 = 1913 := ⟨rfl, rfl⟩

/-- Job 40:5 (Pym 28, 2138). -/
def v2_199 : VerseOf .Hebrew := [
    [.Alef, .Het, .Tav],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Ayin, .Nun, .He],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 28 ∧ verseTotal .Hebrew v2_199 = 2138 := ⟨rfl, rfl⟩

/-- Job 40:6 (Pym 25, 1264). -/
def v2_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Mem, .Nun],
    [.Samekh, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 25 ∧ verseTotal .Hebrew v2_200 = 1264 := ⟨rfl, rfl⟩

/-- Job 40:7 (Pym 27, 1155). -/
def v2_201 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Resh],
    [.Nun, .Alef],
    [.Kaf, .Gimel, .Bet, .Resh],
    [.Het, .Lamed, .Tsadi, .Yod, .KafFinal],
    [.Alef, .Shin, .Alef, .Lamed, .KafFinal],
    [.Vav, .He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 27 ∧ verseTotal .Hebrew v2_201 = 1155 := ⟨rfl, rfl⟩

/-- Job 40:8 (Pym 26, 3029). -/
def v2_202 : VerseOf .Hebrew := [
    [.He, .Alef, .PeFinal],
    [.Tav, .Pe, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Resh, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Tsadi, .Dalet, .Qof]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 26 ∧ verseTotal .Hebrew v2_202 = 3029 := ⟨rfl, rfl⟩

/-- Job 40:9 (Pym 25, 1356). -/
def v2_203 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Kaf, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Vav, .Bet, .Qof, .Vav, .Lamed],
    [.Kaf, .Mem, .He, .Vav],
    [.Tav, .Resh, .Ayin, .MemFinal]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 25 ∧ verseTotal .Hebrew v2_203 = 1356 := ⟨rfl, rfl⟩

/-- Job 40:10 (Pym 25, 1174). -/
def v2_204 : VerseOf .Hebrew := [
    [.Ayin, .Dalet, .He],
    [.Nun, .Alef],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Vav, .Gimel, .Bet, .He],
    [.Vav, .He, .Vav, .Dalet],
    [.Vav, .He, .Dalet, .Resh],
    [.Tav, .Lamed, .Bet, .Shin]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 25 ∧ verseTotal .Hebrew v2_204 = 1174 := ⟨rfl, rfl⟩

/-- Job 40:11 (Pym 28, 1667). -/
def v2_205 : VerseOf .Hebrew := [
    [.He, .Pe, .TsadiFinal],
    [.Ayin, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Pe, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.Gimel, .Alef, .He],
    [.Vav, .He, .Shin, .Pe, .Yod, .Lamed, .He, .Vav]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 28 ∧ verseTotal .Hebrew v2_205 = 1667 := ⟨rfl, rfl⟩

/-- Job 40:12 (Pym 28, 1934). -/
def v2_206 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.Gimel, .Alef, .He],
    [.He, .Kaf, .Nun, .Yod, .Ayin, .He, .Vav],
    [.Vav, .He, .Dalet, .KafFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .MemFinal]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 28 ∧ verseTotal .Hebrew v2_206 = 1934 := ⟨rfl, rfl⟩

/-- Job 40:13 (Pym 24, 1115). -/
def v2_207 : VerseOf .Hebrew := [
    [.Tet, .Mem, .Nun, .MemFinal],
    [.Bet, .Ayin, .Pe, .Resh],
    [.Yod, .Het, .Dalet],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Het, .Bet, .Shin],
    [.Bet, .Tet, .Mem, .Vav, .NunFinal]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 24 ∧ verseTotal .Hebrew v2_207 = 1115 := ⟨rfl, rfl⟩

/-- Job 40:14 (Pym 23, 1127). -/
def v2_208 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Shin, .Ayin],
    [.Lamed, .KafFinal],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 23 ∧ verseTotal .Hebrew v2_208 = 1127 := ⟨rfl, rfl⟩

/-- Job 40:15 (Pym 33, 2676). -/
def v2_209 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Kaf, .Bet, .Qof, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 33 ∧ verseTotal .Hebrew v2_209 = 2676 := ⟨rfl, rfl⟩

/-- Job 40:16 (Pym 28, 1505). -/
def v2_210 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Kaf, .Het, .Vav],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Nun, .Vav],
    [.Bet, .Shin, .Resh, .Yod, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .Vav]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 28 ∧ verseTotal .Hebrew v2_210 = 1505 := ⟨rfl, rfl⟩

/-- Job 40:17 (Pym 27, 1171). -/
def v2_211 : VerseOf .Hebrew := [
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.Zayin, .Nun, .Bet, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Resh, .Zayin],
    [.Gimel, .Yod, .Dalet, .Yod],
    [.Pe, .Het, .Dalet, .Vav],
    [.Yod, .Shin, .Resh, .Gimel, .Vav]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 27 ∧ verseTotal .Hebrew v2_211 = 1171 := ⟨rfl, rfl⟩

/-- Job 40:18 (Pym 29, 1393). -/
def v2_212 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Mem, .Yod, .Vav],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.Nun, .Het, .Vav, .Shin, .He],
    [.Gimel, .Resh, .Mem, .Yod, .Vav],
    [.Kaf, .Mem, .Tet, .Yod, .Lamed],
    [.Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 29 ∧ verseTotal .Hebrew v2_212 = 1393 := ⟨rfl, rfl⟩

/-- Job 40:19 (Pym 25, 2098). -/
def v2_213 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.He, .Ayin, .Shin, .Vav],
    [.Yod, .Gimel, .Shin],
    [.Het, .Resh, .Bet, .Vav]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 25 ∧ verseTotal .Hebrew v2_213 = 2098 := ⟨rfl, rfl⟩

/-- Job 40:20 (Pym 32, 2228). -/
def v2_214 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Vav, .Lamed],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Yod, .Shin, .Het, .Qof, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 32 ∧ verseTotal .Hebrew v2_214 = 2228 := ⟨rfl, rfl⟩

/-- Job 40:21 (Pym 23, 2231). -/
def v2_215 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Tsadi, .Alef, .Lamed, .Yod, .MemFinal],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Qof, .Nun, .He],
    [.Vav, .Bet, .Tsadi, .He]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 23 ∧ verseTotal .Hebrew v2_215 = 2231 := ⟨rfl, rfl⟩

/-- Job 40:22 (Pym 27, 887). -/
def v2_216 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Kaf, .He, .Vav],
    [.Tsadi, .Alef, .Lamed, .Yod, .MemFinal],
    [.Tsadi, .Lamed, .Lamed, .Vav],
    [.Yod, .Samekh, .Bet, .Vav, .He, .Vav],
    [.Ayin, .Resh, .Bet, .Yod],
    [.Nun, .Het, .Lamed]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 27 ∧ verseTotal .Hebrew v2_216 = 887 := ⟨rfl, rfl⟩

/-- Job 40:23 (Pym 36, 1418). -/
def v2_217 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Ayin, .Shin, .Qof],
    [.Nun, .He, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Het, .Pe, .Vav, .Zayin],
    [.Yod, .Bet, .Tet, .Het],
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Yod, .Het],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Yod, .He, .Vav]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 36 ∧ verseTotal .Hebrew v2_217 = 1418 := ⟨rfl, rfl⟩

/-- Job 40:24 (Pym 24, 1063). -/
def v2_218 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Qof, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Vav, .Qof, .Shin, .Yod, .MemFinal],
    [.Yod, .Nun, .Qof, .Bet],
    [.Alef, .PeFinal]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 24 ∧ verseTotal .Hebrew v2_218 = 1063 := ⟨rfl, rfl⟩

/-- Job 40:25 (Pym 27, 2605). -/
def v2_219 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Shin, .KafFinal],
    [.Lamed, .Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .Het, .Kaf, .He],
    [.Vav, .Bet, .Het, .Bet, .Lamed],
    [.Tav, .Shin, .Qof, .Yod, .Ayin],
    [.Lamed, .Shin, .Nun, .Vav]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 27 ∧ verseTotal .Hebrew v2_219 = 2605 := ⟨rfl, rfl⟩

/-- Job 40:26 (Pym 27, 1536). -/
def v2_220 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Yod, .MemFinal],
    [.Alef, .Gimel, .Mem, .Vav, .NunFinal],
    [.Bet, .Alef, .Pe, .Vav],
    [.Vav, .Bet, .Het, .Vav, .Het],
    [.Tav, .Qof, .Vav, .Bet],
    [.Lamed, .Het, .Yod, .Vav]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 27 ∧ verseTotal .Hebrew v2_220 = 1536 := ⟨rfl, rfl⟩

/-- Job 40:27 (Pym 30, 1791). -/
def v2_221 : VerseOf .Hebrew := [
    [.He, .Yod, .Resh, .Bet, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Resh, .Kaf, .Vav, .Tav]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 30 ∧ verseTotal .Hebrew v2_221 = 1791 := ⟨rfl, rfl⟩

/-- Job 40:28 (Pym 25, 2193). -/
def v2_222 : VerseOf .Hebrew := [
    [.He, .Yod, .Kaf, .Resh, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Tav, .Qof, .Het, .Nun, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 25 ∧ verseTotal .Hebrew v2_222 = 2193 := ⟨rfl, rfl⟩

/-- Job 40:29 (Pym 27, 3065). -/
def v2_223 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Het, .Qof],
    [.Bet, .Vav],
    [.Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Vav, .Tav, .Qof, .Shin, .Resh, .Nun, .Vav],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 27 ∧ verseTotal .Hebrew v2_223 = 3065 := ⟨rfl, rfl⟩

/-- Job 40:30 (Pym 28, 1039). -/
def v2_224 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Bet, .Resh, .Yod, .MemFinal],
    [.Yod, .Het, .Tsadi, .Vav, .He, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Kaf, .Nun, .Ayin, .Nun, .Yod, .MemFinal]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 28 ∧ verseTotal .Hebrew v2_224 = 1039 := ⟨rfl, rfl⟩

/-- Job 40:31 (Pym 28, 2298). -/
def v2_225 : VerseOf .Hebrew := [
    [.He, .Tav, .Mem, .Lamed, .Alef],
    [.Bet, .Shin, .Kaf, .Vav, .Tav],
    [.Ayin, .Vav, .Resh, .Vav],
    [.Vav, .Bet, .Tsadi, .Lamed, .Tsadi, .Lamed],
    [.Dalet, .Gimel, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 28 ∧ verseTotal .Hebrew v2_225 = 2298 := ⟨rfl, rfl⟩

/-- Job 40:32 (Pym 24, 1513). -/
def v2_226 : VerseOf .Hebrew := [
    [.Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Pe, .KafFinal],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Samekh, .PeFinal]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 24 ∧ verseTotal .Hebrew v2_226 = 1513 := ⟨rfl, rfl⟩

/-- Job 41:1 (Pym 25, 1368). -/
def v2_227 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Tav, .Het, .Lamed, .Tav, .Vav],
    [.Nun, .Kaf, .Zayin, .Bet, .He],
    [.He, .Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Resh, .Alef, .Yod, .Vav],
    [.Yod, .Tet, .Lamed]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 25 ∧ verseTotal .Hebrew v2_227 = 1368 := ⟨rfl, rfl⟩

/-- Job 41:2 (Pym 29, 1381). -/
def v2_228 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Zayin, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Vav, .Resh, .Nun, .Vav],
    [.Vav, .Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 29 ∧ verseTotal .Hebrew v2_228 = 1381 := ⟨rfl, rfl⟩

/-- Job 41:3 (Pym 29, 1951). -/
def v2_229 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Qof, .Dalet, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Lamed, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 29 ∧ verseTotal .Hebrew v2_229 = 1951 := ⟨rfl, rfl⟩

/-- Job 41:4 (Pym 29, 1771). -/
def v2_230 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Het, .Resh, .Yod, .Shin],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Gimel, .Bet, .Vav, .Resh, .Vav, .Tav],
    [.Vav, .Het, .Yod, .NunFinal],
    [.Ayin, .Resh, .Kaf, .Vav]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 29 ∧ verseTotal .Hebrew v2_230 = 1771 := ⟨rfl, rfl⟩

/-- Job 41:5 (Pym 27, 1089). -/
def v2_231 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Gimel, .Lamed, .He],
    [.Pe, .Nun, .Yod],
    [.Lamed, .Bet, .Vav, .Shin, .Vav],
    [.Bet, .Kaf, .Pe, .Lamed],
    [.Resh, .Samekh, .Nun, .Vav],
    [.Mem, .Yod],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 27 ∧ verseTotal .Hebrew v2_231 = 1089 := ⟨rfl, rfl⟩

/-- Job 41:6 (Pym 27, 2030). -/
def v2_232 : VerseOf .Hebrew := [
    [.Dalet, .Lamed, .Tav, .Yod],
    [.Pe, .Nun, .Yod, .Vav],
    [.Mem, .Yod],
    [.Pe, .Tav, .Het],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Shin, .Nun, .Yod, .Vav],
    [.Alef, .Yod, .Mem, .He]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 27 ∧ verseTotal .Hebrew v2_232 = 2030 := ⟨rfl, rfl⟩

/-- Job 41:7 (Pym 24, 1372). -/
def v2_233 : VerseOf .Hebrew := [
    [.Gimel, .Alef, .Vav, .He],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.Mem, .Gimel, .Nun, .Yod, .MemFinal],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Tsadi, .Resh]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 24 ∧ verseTotal .Hebrew v2_233 = 1372 := ⟨rfl, rfl⟩

/-- Job 41:8 (Pym 27, 734). -/
def v2_234 : VerseOf .Hebrew := [
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef, .Het, .Dalet],
    [.Yod, .Gimel, .Shin, .Vav],
    [.Vav, .Resh, .Vav, .Het],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 27 ∧ verseTotal .Hebrew v2_234 = 734 := ⟨rfl, rfl⟩

/-- Job 41:9 (Pym 29, 1672). -/
def v2_235 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .He, .Vav],
    [.Yod, .Dalet, .Bet, .Qof, .Vav],
    [.Yod, .Tav, .Lamed, .Kaf, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Pe, .Resh, .Dalet, .Vav]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 29 ∧ verseTotal .Hebrew v2_235 = 1672 := ⟨rfl, rfl⟩

/-- Job 41:10 (Pym 28, 2437). -/
def v2_236 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .Yod, .Shin, .Tav, .Yod, .Vav],
    [.Tav, .He, .Lamed],
    [.Alef, .Vav, .Resh],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Ayin, .Pe, .Ayin, .Pe, .Yod],
    [.Shin, .Het, .Resh]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 28 ∧ verseTotal .Hebrew v2_236 = 2437 := ⟨rfl, rfl⟩

/-- Job 41:11 (Pym 29, 1231). -/
def v2_237 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Yod, .Vav],
    [.Lamed, .Pe, .Yod, .Dalet, .Yod, .MemFinal],
    [.Yod, .He, .Lamed, .Kaf, .Vav],
    [.Kaf, .Yod, .Dalet, .Vav, .Dalet, .Yod],
    [.Alef, .Shin],
    [.Yod, .Tav, .Mem, .Lamed, .Tet, .Vav]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 29 ∧ verseTotal .Hebrew v2_237 = 1231 := ⟨rfl, rfl⟩

/-- Job 41:12 (Pym 26, 1123). -/
def v2_238 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Het, .Yod, .Resh, .Yod, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .Shin, .NunFinal],
    [.Kaf, .Dalet, .Vav, .Dalet],
    [.Nun, .Pe, .Vav, .Het],
    [.Vav, .Alef, .Gimel, .Mem, .NunFinal]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 26 ∧ verseTotal .Hebrew v2_238 = 1123 := ⟨rfl, rfl⟩

/-- Job 41:13 (Pym 24, 1251). -/
def v2_239 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Vav],
    [.Gimel, .Het, .Lamed, .Yod, .MemFinal],
    [.Tav, .Lamed, .He, .Tet],
    [.Vav, .Lamed, .He, .Bet],
    [.Mem, .Pe, .Yod, .Vav],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 24 ∧ verseTotal .Hebrew v2_239 = 1251 := ⟨rfl, rfl⟩

/-- Job 41:14 (Pym 26, 1176). -/
def v2_240 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Vav, .Alef, .Resh, .Vav],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Ayin, .Zayin],
    [.Vav, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Tav, .Dalet, .Vav, .TsadiFinal],
    [.Dalet, .Alef, .Bet, .He]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 26 ∧ verseTotal .Hebrew v2_240 = 1176 := ⟨rfl, rfl⟩

/-- Job 41:15 (Pym 26, 1199). -/
def v2_241 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Lamed, .Yod],
    [.Bet, .Shin, .Resh, .Vav],
    [.Dalet, .Bet, .Qof, .Vav],
    [.Yod, .Tsadi, .Vav, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Lamed],
    [.Yod, .Mem, .Vav, .Tet]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 26 ∧ verseTotal .Hebrew v2_241 = 1199 := ⟨rfl, rfl⟩

/-- Job 41:16 (Pym 27, 1931). -/
def v2_242 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Vav],
    [.Yod, .Tsadi, .Vav, .Qof],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Vav, .Qof],
    [.Kaf, .Pe, .Lamed, .Het],
    [.Tav, .Het, .Tav, .Yod, .Tav]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 27 ∧ verseTotal .Hebrew v2_242 = 1931 := ⟨rfl, rfl⟩

/-- Job 41:17 (Pym 25, 2078). -/
def v2_243 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Tav, .Vav],
    [.Yod, .Gimel, .Vav, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .MemFinal],
    [.Mem, .Shin, .Bet, .Resh, .Yod, .MemFinal],
    [.Yod, .Tav, .Het, .Tet, .Alef, .Vav]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 25 ∧ verseTotal .Hebrew v2_243 = 2078 := ⟨rfl, rfl⟩

/-- Job 41:18 (Pym 28, 2321). -/
def v2_244 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Yod, .Gimel, .He, .Vav],
    [.Het, .Resh, .Bet],
    [.Bet, .Lamed, .Yod],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Het, .Nun, .Yod, .Tav],
    [.Mem, .Samekh, .Ayin],
    [.Vav, .Shin, .Resh, .Yod, .He]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 28 ∧ verseTotal .Hebrew v2_244 = 2321 := ⟨rfl, rfl⟩

/-- Job 41:19 (Pym 25, 1958). -/
def v2_245 : VerseOf .Hebrew := [
    [.Yod, .Het, .Shin, .Bet],
    [.Lamed, .Tav, .Bet, .NunFinal],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .Ayin, .TsadiFinal],
    [.Resh, .Qof, .Bet, .Vav, .NunFinal],
    [.Nun, .Het, .Vav, .Shin, .He]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 25 ∧ verseTotal .Hebrew v2_245 = 1958 := ⟨rfl, rfl⟩

/-- Job 41:20 (Pym 31, 2059). -/
def v2_246 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Resh, .Yod, .Het, .Nun, .Vav],
    [.Bet, .NunFinal],
    [.Qof, .Shin, .Tav],
    [.Lamed, .Qof, .Shin],
    [.Nun, .He, .Pe, .Kaf, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Bet, .Nun, .Yod],
    [.Qof, .Lamed, .Ayin]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 31 ∧ verseTotal .Hebrew v2_246 = 2059 := ⟨rfl, rfl⟩

/-- Job 41:21 (Pym 26, 2714). -/
def v2_247 : VerseOf .Hebrew := [
    [.Kaf, .Qof, .Shin],
    [.Nun, .Het, .Shin, .Bet, .Vav],
    [.Tav, .Vav, .Tav, .Het],
    [.Vav, .Yod, .Shin, .Het, .Qof],
    [.Lamed, .Resh, .Ayin, .Shin],
    [.Kaf, .Yod, .Dalet, .Vav, .NunFinal]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 26 ∧ verseTotal .Hebrew v2_247 = 2714 := ⟨rfl, rfl⟩

/-- Job 41:22 (Pym 27, 2100). -/
def v2_248 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Het, .Dalet, .Vav, .Dalet, .Yod],
    [.Het, .Resh, .Shin],
    [.Yod, .Resh, .Pe, .Dalet],
    [.Het, .Resh, .Vav, .TsadiFinal],
    [.Ayin, .Lamed, .Yod],
    [.Tet, .Yod, .Tet]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 27 ∧ verseTotal .Hebrew v2_248 = 2100 := ⟨rfl, rfl⟩

/-- Job 41:23 (Pym 26, 1872). -/
def v2_249 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Tav, .Yod, .Het],
    [.Kaf, .Samekh, .Yod, .Resh],
    [.Mem, .Tsadi, .Vav, .Lamed, .He],
    [.Yod, .MemFinal],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Kaf, .Mem, .Resh, .Qof, .Het, .He]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 26 ∧ verseTotal .Hebrew v2_249 = 1872 := ⟨rfl, rfl⟩

/-- Job 41:24 (Pym 26, 2026). -/
def v2_250 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Nun, .Tav, .Yod, .Bet],
    [.Yod, .Het, .Shin, .Bet],
    [.Tav, .He, .Vav, .MemFinal],
    [.Lamed, .Shin, .Yod, .Bet, .He]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 26 ∧ verseTotal .Hebrew v2_250 = 2026 := ⟨rfl, rfl⟩

/-- Job 41:25 (Pym 22, 1748). -/
def v2_251 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Mem, .Shin, .Lamed, .Vav],
    [.He, .Ayin, .Shin, .Vav],
    [.Lamed, .Bet, .Lamed, .Yod],
    [.Het, .Tav]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 22 ∧ verseTotal .Hebrew v2_251 = 1748 := ⟨rfl, rfl⟩

/-- Job 41:26 (Pym 27, 1389). -/
def v2_252 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .He],
    [.Yod, .Resh, .Alef, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Shin, .Het, .TsadiFinal]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 27 ∧ verseTotal .Hebrew v2_252 = 1389 := ⟨rfl, rfl⟩

/-- Job 42:1 (Pym 19, 839). -/
def v2_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 19 ∧ verseTotal .Hebrew v2_253 = 839 := ⟨rfl, rfl⟩

/-- Job 42:2 (Pym 26, 1551). -/
def v2_254 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Tsadi, .Resh],
    [.Mem, .Mem, .KafFinal],
    [.Mem, .Zayin, .Mem, .He]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 26 ∧ verseTotal .Hebrew v2_254 = 1551 := ⟨rfl, rfl⟩

/-- Job 42:3 (Pym 49, 2374). -/
def v2_255 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .He],
    [.Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .NunFinal],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Dalet, .Ayin]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 49 ∧ verseTotal .Hebrew v2_255 = 2374 := ⟨rfl, rfl⟩

/-- Job 42:4 (Pym 27, 1268). -/
def v2_256 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Alef, .Lamed, .KafFinal],
    [.Vav, .He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 27 ∧ verseTotal .Hebrew v2_256 = 1268 := ⟨rfl, rfl⟩

/-- Job 42:5 (Pym 25, 2580). -/
def v2_257 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Zayin, .NunFinal],
    [.Shin, .Mem, .Ayin, .Tav, .Yod, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Resh, .Alef, .Tav, .KafFinal]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 25 ∧ verseTotal .Hebrew v2_257 = 2580 := ⟨rfl, rfl⟩

/-- Job 42:6 (Pym 23, 1523). -/
def v2_258 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Alef, .Samekh],
    [.Vav, .Nun, .Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Vav, .Alef, .Pe, .Resh]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 23 ∧ verseTotal .Hebrew v2_258 = 1523 := ⟨rfl, rfl⟩

/-- Job 42:7 (Pym 97, 4180). -/
def v2_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.He, .Tav, .Yod, .Mem, .Nun, .Yod],
    [.Het, .Resh, .He],
    [.Alef, .Pe, .Yod],
    [.Bet, .KafFinal],
    [.Vav, .Bet, .Shin, .Nun, .Yod],
    [.Resh, .Ayin, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Kaf, .Vav, .Nun, .He],
    [.Kaf, .Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Yod, .Vav, .Bet]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 97 ∧ verseTotal .Hebrew v2_259 = 4180 := ⟨rfl, rfl⟩

/-- Job 42:8 (Pym 131, 6731). -/
def v2_260 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Ayin, .Vav, .Lamed, .He],
    [.Bet, .Ayin, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Yod, .Vav, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Alef],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Nun, .Bet, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Kaf, .Vav, .Nun, .He],
    [.Kaf, .Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Yod, .Vav, .Bet]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 131 ∧ verseTotal .Hebrew v2_260 = 6731 := ⟨rfl, rfl⟩

/-- Job 42:9 (Pym 73, 4169). -/
def v2_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.He, .Tav, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Bet, .Lamed, .Dalet, .Dalet],
    [.He, .Shin, .Vav, .Het, .Yod],
    [.Tsadi, .Pe, .Resh],
    [.He, .Nun, .Ayin, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Alef, .Yod, .Vav, .Bet]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 73 ∧ verseTotal .Hebrew v2_261 = 4169 := ⟨rfl, rfl⟩

/-- Job 42:10 (Pym 56, 3984). -/
def v2_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Shin, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Yod, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Bet, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Bet, .Ayin, .Dalet],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Yod, .Vav, .Bet],
    [.Lamed, .Mem, .Shin, .Nun, .He]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 56 ∧ verseTotal .Hebrew v2_262 = 3984 := ⟨rfl, rfl⟩

/-- Job 42:11 (Pym 124, 5514). -/
def v2_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Dalet, .Ayin, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Nun, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Nun, .Het, .Mem, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Qof, .Shin, .Yod, .Tet, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Nun, .Zayin, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 124 ∧ verseTotal .Hebrew v2_263 = 5514 := ⟨rfl, rfl⟩

/-- Job 42:12 (Pym 79, 6230). -/
def v2_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Tsadi, .Mem, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Alef, .Tav, .Vav, .Nun, .Vav, .Tav]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 79 ∧ verseTotal .Hebrew v2_264 = 6230 := ⟨rfl, rfl⟩

/-- Job 42:13 (Pym 24, 1696). -/
def v2_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Shin, .Bet, .Ayin, .Nun, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Shin],
    [.Bet, .Nun, .Vav, .Tav]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 24 ∧ verseTotal .Hebrew v2_265 = 1696 := ⟨rfl, rfl⟩

/-- Job 42:14 (Pym 46, 4424). -/
def v2_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Tav],
    [.Yod, .Mem, .Yod, .Mem, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Qof, .Tsadi, .Yod, .Ayin, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.Qof, .Resh, .NunFinal],
    [.He, .Pe, .Vav, .KafFinal]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 46 ∧ verseTotal .Hebrew v2_266 = 4424 := ⟨rfl, rfl⟩

/-- Job 42:15 (Pym 56, 3143). -/
def v2_267 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Pe, .Vav, .Tav],
    [.Kaf, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 56 ∧ verseTotal .Hebrew v2_267 = 3143 := ⟨rfl, rfl⟩

/-- Job 42:16 (Pym 57, 3521). -/
def v2_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Alef, .Yod, .Vav, .Bet],
    [.Alef, .Het, .Resh, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Alef, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Dalet, .Resh, .Vav, .Tav]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 57 ∧ verseTotal .Hebrew v2_268 = 3521 := ⟨rfl, rfl⟩

/-- Job 42:17 (Pym 19, 1110). -/
def v2_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 19 ∧ verseTotal .Hebrew v2_269 = 1110 := ⟨rfl, rfl⟩
