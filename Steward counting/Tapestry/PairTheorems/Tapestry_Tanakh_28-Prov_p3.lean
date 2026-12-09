/-!
# The Tapestry — Tanakh 28-Prov, part 3 of 3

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


/-- Proverbs 28:5 (Pym 34, 1781). -/
def v2_0 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Resh, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Mem, .Bet, .Qof, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 34 ∧ verseTotal .Hebrew v2_0 = 1781 := ⟨rfl, rfl⟩

/-- Proverbs 28:6 (Pym 30, 2408). -/
def v2_1 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Resh, .Shin],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Bet, .Tav, .Mem, .Vav],
    [.Mem, .Ayin, .Qof, .Shin],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Shin, .Yod, .Resh]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 30 ∧ verseTotal .Hebrew v2_1 = 2408 := ⟨rfl, rfl⟩

/-- Proverbs 28:7 (Pym 33, 1644). -/
def v2_2 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Tsadi, .Resh],
    [.Tav, .Vav, .Resh, .He],
    [.Bet, .NunFinal],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Vav, .Resh, .Ayin, .He],
    [.Zayin, .Vav, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Yod, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 33 ∧ verseTotal .Hebrew v2_2 = 1644 := ⟨rfl, rfl⟩

/-- Proverbs 28:8 (Pym 34, 2192). -/
def v2_3 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Bet, .He],
    [.He, .Vav, .Nun, .Vav],
    [.Bet, .Nun, .Shin, .KafFinal],
    [.Vav, .Bet, .Tav, .Resh, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .Vav, .Nun, .NunFinal],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Qof, .Bet, .Tsadi, .Nun, .Vav]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 34 ∧ verseTotal .Hebrew v2_3 = 2192 := ⟨rfl, rfl⟩

/-- Proverbs 28:9 (Pym 28, 2877). -/
def v2_4 : VerseOf .Hebrew := [
    [.Mem, .Samekh, .Yod, .Resh],
    [.Alef, .Zayin, .Nun, .Vav],
    [.Mem, .Shin, .Mem, .Ayin],
    [.Tav, .Vav, .Resh, .He],
    [.Gimel, .MemFinal],
    [.Tav, .Pe, .Lamed, .Tav, .Vav],
    [.Tav, .Vav, .Ayin, .Bet, .He]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 28 ∧ verseTotal .Hebrew v2_4 = 2877 := ⟨rfl, rfl⟩

/-- Proverbs 28:10 (Pym 43, 2931). -/
def v2_5 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Gimel, .He],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Resh, .Ayin],
    [.Bet, .Shin, .Het, .Vav, .Tav, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Vav, .Tav, .Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Nun, .Het, .Lamed, .Vav],
    [.Tet, .Vav, .Bet]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 43 ∧ verseTotal .Hebrew v2_5 = 2931 := ⟨rfl, rfl⟩

/-- Proverbs 28:11 (Pym 29, 1623). -/
def v2_6 : VerseOf .Hebrew := [
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Vav, .Dalet, .Lamed],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Yod, .Het, .Qof, .Resh, .Nun, .Vav]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 29 ∧ verseTotal .Hebrew v2_6 = 1623 := ⟨rfl, rfl⟩

/-- Proverbs 28:12 (Pym 35, 2951). -/
def v2_7 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Lamed, .TsadiFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Resh, .Bet, .He],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Vav, .Bet, .Qof, .Vav, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Het, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 35 ∧ verseTotal .Hebrew v2_7 = 2951 := ⟨rfl, rfl⟩

/-- Proverbs 28:13 (Pym 29, 1174). -/
def v2_8 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Samekh, .He],
    [.Pe, .Shin, .Ayin, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Lamed, .Yod, .Het],
    [.Vav, .Mem, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Zayin, .Bet],
    [.Yod, .Resh, .Het, .MemFinal]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 29 ∧ verseTotal .Hebrew v2_8 = 1174 := ⟨rfl, rfl⟩

/-- Proverbs 28:14 (Pym 31, 2034). -/
def v2_9 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Pe, .Het, .Dalet],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Qof, .Shin, .He],
    [.Lamed, .Bet, .Vav],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Bet, .Resh, .Ayin, .He]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 31 ∧ verseTotal .Hebrew v2_9 = 2034 := ⟨rfl, rfl⟩

/-- Proverbs 28:15 (Pym 25, 2008). -/
def v2_10 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Yod],
    [.Nun, .He, .MemFinal],
    [.Vav, .Dalet, .Bet],
    [.Shin, .Vav, .Qof, .Qof],
    [.Mem, .Shin, .Lamed],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Dalet, .Lamed]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 25 ∧ verseTotal .Hebrew v2_10 = 2008 := ⟨rfl, rfl⟩

/-- Proverbs 28:16 (Pym 38, 3187). -/
def v2_11 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Het, .Samekh, .Resh],
    [.Tav, .Bet, .Vav, .Nun, .Vav, .Tav],
    [.Vav, .Resh, .Bet],
    [.Mem, .Ayin, .Shin, .Qof, .Vav, .Tav],
    [.Shin, .Nun, .Alef, .Yod],
    [.Bet, .Tsadi, .Ayin],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 38 ∧ verseTotal .Hebrew v2_11 = 3187 := ⟨rfl, rfl⟩

/-- Proverbs 28:17 (Pym 30, 1914). -/
def v2_12 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Shin, .Qof],
    [.Bet, .Dalet, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Resh],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Alef, .Lamed],
    [.Yod, .Tav, .Mem, .Kaf, .Vav],
    [.Bet, .Vav]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 30 ∧ verseTotal .Hebrew v2_12 = 1914 := ⟨rfl, rfl⟩

/-- Proverbs 28:18 (Pym 30, 2274). -/
def v2_13 : VerseOf .Hebrew := [
    [.He, .Vav, .Lamed, .KafFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .Vav, .Shin, .Ayin],
    [.Vav, .Nun, .Ayin, .Qof, .Shin],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Bet, .Alef, .Het, .Tav]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 30 ∧ verseTotal .Hebrew v2_13 = 2274 := ⟨rfl, rfl⟩

/-- Proverbs 28:19 (Pym 31, 2559). -/
def v2_14 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Mem, .Tav, .Vav],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Resh, .Dalet, .PeFinal],
    [.Resh, .Qof, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Resh, .Yod, .Shin]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 31 ∧ verseTotal .Hebrew v2_14 = 2559 := ⟨rfl, rfl⟩

/-- Proverbs 28:20 (Pym 31, 2552). -/
def v2_15 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Mem, .Vav, .Nun, .Vav, .Tav],
    [.Resh, .Bet],
    [.Bet, .Resh, .Kaf, .Vav, .Tav],
    [.Vav, .Alef, .TsadiFinal],
    [.Lamed, .He, .Ayin, .Shin, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 31 ∧ verseTotal .Hebrew v2_15 = 2552 := ⟨rfl, rfl⟩

/-- Proverbs 28:21 (Pym 27, 1782). -/
def v2_16 : VerseOf .Hebrew := [
    [.He, .Kaf, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .Pe, .Shin, .Ayin],
    [.Gimel, .Bet, .Resh]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 27 ∧ verseTotal .Hebrew v2_16 = 1782 := ⟨rfl, rfl⟩

/-- Proverbs 28:22 (Pym 32, 1377). -/
def v2_17 : VerseOf .Hebrew := [
    [.Nun, .Bet, .He, .Lamed],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Ayin],
    [.Ayin, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Het, .Samekh, .Resh],
    [.Yod, .Bet, .Alef, .Nun, .Vav]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 32 ∧ verseTotal .Hebrew v2_17 = 1377 := ⟨rfl, rfl⟩

/-- Proverbs 28:23 (Pym 28, 1161). -/
def v2_18 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Kaf, .Yod, .Het],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Het, .NunFinal],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Mem, .Mem, .Het, .Lamed, .Yod, .Qof],
    [.Lamed, .Shin, .Vav, .NunFinal]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 28 ∧ verseTotal .Hebrew v2_18 = 1161 := ⟨rfl, rfl⟩

/-- Proverbs 28:24 (Pym 37, 2197). -/
def v2_19 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Zayin, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Pe, .Shin, .Ayin],
    [.Het, .Bet, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Mem, .Shin, .Het, .Yod, .Tav]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 37 ∧ verseTotal .Hebrew v2_19 = 2197 := ⟨rfl, rfl⟩

/-- Proverbs 28:25 (Pym 29, 1479). -/
def v2_20 : VerseOf .Hebrew := [
    [.Resh, .Het, .Bet],
    [.Nun, .Pe, .Shin],
    [.Yod, .Gimel, .Resh, .He],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Vav, .Bet, .Vav, .Tet, .Het],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Shin, .NunFinal]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 29 ∧ verseTotal .Hebrew v2_20 = 1479 := ⟨rfl, rfl⟩

/-- Proverbs 28:26 (Pym 32, 440). -/
def v2_21 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Tet, .Het],
    [.Bet, .Lamed, .Bet, .Vav],
    [.He, .Vav, .Alef],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .He, .Vav, .Lamed, .KafFinal],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Mem, .Lamed, .Tet]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 32 ∧ verseTotal .Hebrew v2_21 = 440 := ⟨rfl, rfl⟩

/-- Proverbs 28:27 (Pym 33, 2602). -/
def v2_22 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Tav, .NunFinal],
    [.Lamed, .Resh, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Samekh, .Vav, .Resh],
    [.Vav, .Mem, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Resh, .Bet],
    [.Mem, .Alef, .Resh, .Vav, .Tav]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 33 ∧ verseTotal .Hebrew v2_22 = 2602 := ⟨rfl, rfl⟩

/-- Proverbs 28:28 (Pym 32, 2010). -/
def v2_23 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Vav, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Samekh, .Tav, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Alef, .Bet, .Dalet, .MemFinal],
    [.Yod, .Resh, .Bet, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 32 ∧ verseTotal .Hebrew v2_23 = 2010 := ⟨rfl, rfl⟩

/-- Proverbs 29:1 (Pym 31, 3396). -/
def v2_24 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Tav, .Vav, .Kaf, .Het, .Vav, .Tav],
    [.Mem, .Qof, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.Pe, .Tav, .Ayin],
    [.Yod, .Shin, .Bet, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Pe, .Alef]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 31 ∧ verseTotal .Hebrew v2_24 = 3396 := ⟨rfl, rfl⟩

/-- Proverbs 29:2 (Pym 32, 2464). -/
def v2_25 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Bet, .Mem, .Shin, .Lamed],
    [.Resh, .Shin, .Ayin],
    [.Yod, .Alef, .Nun, .Het],
    [.Ayin, .MemFinal]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 32 ∧ verseTotal .Hebrew v2_25 = 2464 := ⟨rfl, rfl⟩

/-- Proverbs 29:3 (Pym 34, 1597). -/
def v2_26 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .He, .Bet],
    [.Het, .Kaf, .Mem, .He],
    [.Yod, .Shin, .Mem, .Het],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Resh, .Ayin, .He],
    [.Zayin, .Vav, .Nun, .Vav, .Tav],
    [.Yod, .Alef, .Bet, .Dalet],
    [.He, .Vav, .NunFinal]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 34 ∧ verseTotal .Hebrew v2_26 = 1597 := ⟨rfl, rfl⟩

/-- Proverbs 29:4 (Pym 32, 2645). -/
def v2_27 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Yod, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tav, .Resh, .Vav, .Mem, .Vav, .Tav],
    [.Yod, .He, .Resh, .Samekh, .Nun, .He]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 32 ∧ verseTotal .Hebrew v2_27 = 2645 := ⟨rfl, rfl⟩

/-- Proverbs 29:5 (Pym 28, 2566). -/
def v2_28 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Resh],
    [.Mem, .Het, .Lamed, .Yod, .Qof],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Resh, .Shin, .Tav],
    [.Pe, .Vav, .Resh, .Shin],
    [.Ayin, .Lamed],
    [.Pe, .Ayin, .Mem, .Yod, .Vav]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 28 ∧ verseTotal .Hebrew v2_28 = 2566 := ⟨rfl, rfl⟩

/-- Proverbs 29:6 (Pym 26, 2309). -/
def v2_29 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Shin, .Ayin],
    [.Alef, .Yod, .Shin],
    [.Resh, .Ayin],
    [.Mem, .Vav, .Qof, .Shin],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Resh, .Vav, .NunFinal],
    [.Vav, .Shin, .Mem, .Het]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 26 ∧ verseTotal .Hebrew v2_29 = 2309 := ⟨rfl, rfl⟩

/-- Proverbs 29:7 (Pym 26, 1583). -/
def v2_30 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Dalet, .Yod, .NunFinal],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 26 ∧ verseTotal .Hebrew v2_30 = 1583 := ⟨rfl, rfl⟩

/-- Proverbs 29:8 (Pym 30, 1499). -/
def v2_31 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Lamed, .Tsadi, .Vav, .NunFinal],
    [.Yod, .Pe, .Yod, .Het, .Vav],
    [.Qof, .Resh, .Yod, .He],
    [.Vav, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .PeFinal]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 30 ∧ verseTotal .Hebrew v2_31 = 1499 := ⟨rfl, rfl⟩

/-- Proverbs 29:9 (Pym 34, 2732). -/
def v2_32 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Nun, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Vav, .Resh, .Gimel, .Zayin],
    [.Vav, .Shin, .Het, .Qof],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Nun, .Het, .Tav]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 34 ∧ verseTotal .Hebrew v2_32 = 2732 := ⟨rfl, rfl⟩

/-- Proverbs 29:10 (Pym 30, 2682). -/
def v2_33 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Nun, .Alef, .Vav],
    [.Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Bet, .Qof, .Shin, .Vav],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 30 ∧ verseTotal .Hebrew v2_33 = 2682 := ⟨rfl, rfl⟩

/-- Proverbs 29:11 (Pym 30, 1173). -/
def v2_34 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Resh, .Vav, .Het, .Vav],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Het, .Kaf, .MemFinal],
    [.Bet, .Alef, .Het, .Vav, .Resh],
    [.Yod, .Shin, .Bet, .Het, .Nun, .He]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 30 ∧ verseTotal .Hebrew v2_34 = 1173 := ⟨rfl, rfl⟩

/-- Proverbs 29:12 (Pym 29, 3354). -/
def v2_35 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Lamed],
    [.Mem, .Qof, .Shin, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Qof, .Resh],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 29 ∧ verseTotal .Hebrew v2_35 = 3354 := ⟨rfl, rfl⟩

/-- Proverbs 29:13 (Pym 33, 2568). -/
def v2_36 : VerseOf .Hebrew := [
    [.Resh, .Shin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tav, .Kaf, .Kaf, .Yod, .MemFinal],
    [.Nun, .Pe, .Gimel, .Shin, .Vav],
    [.Mem, .Alef, .Yod, .Resh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 33 ∧ verseTotal .Hebrew v2_36 = 2568 := ⟨rfl, rfl⟩

/-- Proverbs 29:14 (Pym 26, 1289). -/
def v2_37 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Vav, .Pe, .Tet],
    [.Bet, .Alef, .Mem, .Tav],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Lamed, .Ayin, .Dalet],
    [.Yod, .Kaf, .Vav, .NunFinal]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 26 ∧ verseTotal .Hebrew v2_37 = 1289 := ⟨rfl, rfl⟩

/-- Proverbs 29:15 (Pym 31, 2787). -/
def v2_38 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tet],
    [.Vav, .Tav, .Vav, .Kaf, .Het, .Tav],
    [.Yod, .Tav, .NunFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Nun, .Ayin, .Resh],
    [.Mem, .Shin, .Lamed, .Het],
    [.Mem, .Bet, .Yod, .Shin],
    [.Alef, .Mem, .Vav]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 31 ∧ verseTotal .Hebrew v2_38 = 2787 := ⟨rfl, rfl⟩

/-- Proverbs 29:16 (Pym 34, 2966). -/
def v2_39 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Resh, .Bet, .He],
    [.Pe, .Shin, .Ayin],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Mem, .Pe, .Lamed, .Tav, .MemFinal],
    [.Yod, .Resh, .Alef, .Vav]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 34 ∧ verseTotal .Hebrew v2_39 = 2966 := ⟨rfl, rfl⟩

/-- Proverbs 29:17 (Pym 27, 1606). -/
def v2_40 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Resh],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .Yod, .Nun, .Yod, .Het, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Ayin, .Dalet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 27 ∧ verseTotal .Hebrew v2_40 = 1606 := ⟨rfl, rfl⟩

/-- Proverbs 29:18 (Pym 27, 2273). -/
def v2_41 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Yod, .Pe, .Resh, .Ayin],
    [.Ayin, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh],
    [.Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh, .He, .Vav]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 27 ∧ verseTotal .Hebrew v2_41 = 2273 := ⟨rfl, rfl⟩

/-- Proverbs 29:19 (Pym 29, 975). -/
def v2_42 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Ayin, .Nun, .He]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 29 ∧ verseTotal .Hebrew v2_42 = 975 := ⟨rfl, rfl⟩

/-- Proverbs 29:20 (Pym 28, 1848). -/
def v2_43 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .TsadiFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Tav, .Qof, .Vav, .He],
    [.Lamed, .Kaf, .Samekh, .Yod, .Lamed],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 28 ∧ verseTotal .Hebrew v2_43 = 1848 := ⟨rfl, rfl⟩

/-- Proverbs 29:21 (Pym 27, 1519). -/
def v2_44 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Qof],
    [.Mem, .Nun, .Ayin, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Nun, .Vav, .NunFinal]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 27 ∧ verseTotal .Hebrew v2_44 = 1519 := ⟨rfl, rfl⟩

/-- Proverbs 29:22 (Pym 25, 1523). -/
def v2_45 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .PeFinal],
    [.Yod, .Gimel, .Resh, .He],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.Het, .Mem, .He],
    [.Resh, .Bet],
    [.Pe, .Shin, .Ayin]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 25 ∧ verseTotal .Hebrew v2_45 = 1523 := ⟨rfl, rfl⟩

/-- Proverbs 29:23 (Pym 29, 2463). -/
def v2_46 : VerseOf .Hebrew := [
    [.Gimel, .Alef, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Shin, .Pe, .Yod, .Lamed, .Nun, .Vav],
    [.Vav, .Shin, .Pe, .Lamed],
    [.Resh, .Vav, .Het],
    [.Yod, .Tav, .Mem, .KafFinal],
    [.Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 29 ∧ verseTotal .Hebrew v2_46 = 2463 := ⟨rfl, rfl⟩

/-- Proverbs 29:24 (Pym 31, 1622). -/
def v2_47 : VerseOf .Hebrew := [
    [.Het, .Vav, .Lamed, .Qof],
    [.Ayin, .MemFinal],
    [.Gimel, .Nun, .Bet],
    [.Shin, .Vav, .Nun, .Alef],
    [.Nun, .Pe, .Shin, .Vav],
    [.Alef, .Lamed, .He],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Yod, .Dalet]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 31 ∧ verseTotal .Hebrew v2_47 = 1622 := ⟨rfl, rfl⟩

/-- Proverbs 29:25 (Pym 28, 1937). -/
def v2_48 : VerseOf .Hebrew := [
    [.Het, .Resh, .Dalet, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Vav, .Qof, .Shin],
    [.Vav, .Bet, .Vav, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Gimel, .Bet]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 28 ∧ verseTotal .Hebrew v2_48 = 1937 := ⟨rfl, rfl⟩

/-- Proverbs 29:26 (Pym 30, 2072). -/
def v2_49 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Vav, .Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Yod, .Shin]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 30 ∧ verseTotal .Hebrew v2_49 = 2072 := ⟨rfl, rfl⟩

/-- Proverbs 29:27 (Pym 32, 3737). -/
def v2_50 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Vav, .Lamed],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Yod, .Shin, .Resh],
    [.Dalet, .Resh, .KafFinal]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 32 ∧ verseTotal .Hebrew v2_50 = 3737 := ⟨rfl, rfl⟩

/-- Proverbs 30:1 (Pym 42, 2261). -/
def v2_51 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Gimel, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Yod, .Qof, .He],
    [.He, .Mem, .Shin, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.He, .Gimel, .Bet, .Resh],
    [.Lamed, .Alef, .Yod, .Tav, .Yod, .Alef, .Lamed],
    [.Lamed, .Alef, .Yod, .Tav, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Kaf, .Lamed]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 42 ∧ verseTotal .Hebrew v2_51 = 2261 := ⟨rfl, rfl⟩

/-- Proverbs 30:2 (Pym 25, 1318). -/
def v2_52 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Yod, .Nun, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 25 ∧ verseTotal .Hebrew v2_52 = 1318 := ⟨rfl, rfl⟩

/-- Proverbs 30:3 (Pym 24, 1603). -/
def v2_53 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Mem, .Dalet, .Tav, .Yod],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Dalet, .Ayin]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 24 ∧ verseTotal .Hebrew v2_53 = 1603 := ⟨rfl, rfl⟩

/-- Proverbs 30:4 (Pym 73, 4374). -/
def v2_54 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Ayin, .Lamed, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Resh, .Vav, .Het],
    [.Bet, .Het, .Pe, .Nun, .Yod, .Vav],
    [.Mem, .Yod],
    [.Tsadi, .Resh, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Lamed, .He],
    [.Mem, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .He],
    [.Shin, .Mem, .Vav],
    [.Vav, .Mem, .He],
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Dalet, .Ayin]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 73 ∧ verseTotal .Hebrew v2_54 = 4374 := ⟨rfl, rfl⟩

/-- Proverbs 30:5 (Pym 28, 1375). -/
def v2_55 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Vav, .He],
    [.Tsadi, .Resh, .Vav, .Pe, .He],
    [.Mem, .Gimel, .NunFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Het, .Samekh, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 28 ∧ verseTotal .Hebrew v2_55 = 1375 := ⟨rfl, rfl⟩

/-- Proverbs 30:6 (Pym 28, 1590). -/
def v2_56 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Vav, .Kaf, .Yod, .Het],
    [.Bet, .KafFinal],
    [.Vav, .Nun, .Kaf, .Zayin, .Bet, .Tav]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 28 ∧ verseTotal .Hebrew v2_56 = 1590 := ⟨rfl, rfl⟩

/-- Proverbs 30:7 (Pym 31, 3381). -/
def v2_57 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Nun, .Ayin],
    [.Mem, .Mem, .Nun, .Yod],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 31 ∧ verseTotal .Hebrew v2_57 = 3381 := ⟨rfl, rfl⟩

/-- Proverbs 30:8 (Pym 45, 3559). -/
def v2_58 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Alef],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Kaf, .Zayin, .Bet],
    [.He, .Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Yod],
    [.Resh, .Alef, .Shin],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.He, .Tet, .Resh, .Yod, .Pe, .Nun, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Het, .Qof, .Yod]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 45 ∧ verseTotal .Hebrew v2_58 = 3559 := ⟨rfl, rfl⟩

/-- Proverbs 30:9 (Pym 49, 4676). -/
def v2_59 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Alef, .Shin, .Bet, .Ayin],
    [.Vav, .Kaf, .Het, .Shin, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Mem, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .NunFinal],
    [.Alef, .Vav, .Resh, .Shin],
    [.Vav, .Gimel, .Nun, .Bet, .Tav, .Yod],
    [.Vav, .Tav, .Pe, .Shin, .Tav, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 49 ∧ verseTotal .Hebrew v2_59 = 4676 := ⟨rfl, rfl⟩

/-- Proverbs 30:10 (Pym 27, 2046). -/
def v2_60 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Shin, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Qof, .Lamed, .Lamed, .KafFinal],
    [.Vav, .Alef, .Shin, .Mem, .Tav]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 27 ∧ verseTotal .Hebrew v2_60 = 2046 := ⟨rfl, rfl⟩

/-- Proverbs 30:11 (Pym 23, 1116). -/
def v2_61 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Resh],
    [.Alef, .Bet, .Yod, .Vav],
    [.Yod, .Qof, .Lamed, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Resh, .KafFinal]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 23 ∧ verseTotal .Hebrew v2_61 = 1116 := ⟨rfl, rfl⟩

/-- Proverbs 30:12 (Pym 24, 1450). -/
def v2_62 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Resh],
    [.Tet, .He, .Vav, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Mem, .Tsadi, .Alef, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Het, .TsadiFinal]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 24 ∧ verseTotal .Hebrew v2_62 = 1450 := ⟨rfl, rfl⟩

/-- Proverbs 30:13 (Pym 25, 1336). -/
def v2_63 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Resh],
    [.Mem, .He],
    [.Resh, .Mem, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Ayin, .Pe, .Ayin, .Pe, .Yod, .Vav],
    [.Yod, .Nun, .Shin, .Alef, .Vav]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 25 ∧ verseTotal .Hebrew v2_63 = 1336 := ⟨rfl, rfl⟩

/-- Proverbs 30:14 (Pym 51, 3453). -/
def v2_64 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Resh],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Shin, .Nun, .Yod, .Vav],
    [.Vav, .Mem, .Alef, .Kaf, .Lamed, .Vav, .Tav],
    [.Mem, .Tav, .Lamed, .Ayin, .Tav, .Yod, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet, .MemFinal]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 51 ∧ verseTotal .Hebrew v2_64 = 3453 := ⟨rfl, rfl⟩

/-- Proverbs 30:15 (Pym 45, 3589). -/
def v2_65 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Lamed, .Vav, .Qof, .He],
    [.Shin, .Tav, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Bet],
    [.He, .Bet],
    [.Shin, .Lamed, .Vav, .Shin],
    [.He, .Nun, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Vav, .NunFinal]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 45 ∧ verseTotal .Hebrew v2_65 = 3589 := ⟨rfl, rfl⟩

/-- Proverbs 30:16 (Pym 35, 2385). -/
def v2_66 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Ayin, .Tsadi, .Resh],
    [.Resh, .Het, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Shin, .Bet, .Ayin, .He],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Resh, .He],
    [.He, .Vav, .NunFinal]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 35 ∧ verseTotal .Hebrew v2_66 = 2385 := ⟨rfl, rfl⟩

/-- Proverbs 30:17 (Pym 47, 3054). -/
def v2_67 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .NunFinal],
    [.Tav, .Lamed, .Ayin, .Gimel],
    [.Lamed, .Alef, .Bet],
    [.Vav, .Tav, .Bet, .Vav, .Zayin],
    [.Lamed, .Yod, .Qof, .He, .Tav],
    [.Alef, .MemFinal],
    [.Yod, .Qof, .Resh, .Vav, .He],
    [.Ayin, .Resh, .Bet, .Yod],
    [.Nun, .Het, .Lamed],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Shin, .Resh]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 47 ∧ verseTotal .Hebrew v2_67 = 3054 := ⟨rfl, rfl⟩

/-- Proverbs 30:18 (Pym 29, 1836). -/
def v2_68 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .He],
    [.He, .Mem, .He],
    [.Nun, .Pe, .Lamed, .Alef, .Vav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod, .MemFinal]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 29 ∧ verseTotal .Hebrew v2_68 = 1836 := ⟨rfl, rfl⟩

/-- Proverbs 30:19 (Pym 48, 3115). -/
def v2_69 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.He, .Nun, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Nun, .Het, .Shin],
    [.Ayin, .Lamed, .Yod],
    [.Tsadi, .Vav, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Nun, .Yod, .He],
    [.Bet, .Lamed, .Bet],
    [.Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Gimel, .Bet, .Resh],
    [.Bet, .Ayin, .Lamed, .Mem, .He]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 48 ∧ verseTotal .Hebrew v2_69 = 3115 := ⟨rfl, rfl⟩

/-- Proverbs 30:20 (Pym 40, 2711). -/
def v2_70 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .He],
    [.Mem, .Nun, .Alef, .Pe, .Tav],
    [.Alef, .Kaf, .Lamed, .He],
    [.Vav, .Mem, .Het, .Tav, .He],
    [.Pe, .Yod, .He],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Lamed, .Alef],
    [.Pe, .Ayin, .Lamed, .Tav, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 40 ∧ verseTotal .Hebrew v2_70 = 2711 := ⟨rfl, rfl⟩

/-- Proverbs 30:21 (Pym 31, 4225). -/
def v2_71 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Resh, .Gimel, .Zayin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Het, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Shin, .Alef, .Tav]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 31 ∧ verseTotal .Hebrew v2_71 = 4225 := ⟨rfl, rfl⟩

/-- Proverbs 30:22 (Pym 26, 1598). -/
def v2_72 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Lamed, .Vav, .KafFinal],
    [.Vav, .Nun, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 26 ∧ verseTotal .Hebrew v2_72 = 1598 := ⟨rfl, rfl⟩

/-- Proverbs 30:23 (Pym 30, 3651). -/
def v2_73 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Vav, .Alef, .He],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Ayin, .Lamed],
    [.Vav, .Shin, .Pe, .Het, .He],
    [.Kaf, .Yod],
    [.Tav, .Yod, .Resh, .Shin],
    [.Gimel, .Bet, .Resh, .Tav, .He]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 30 ∧ verseTotal .Hebrew v2_73 = 3651 := ⟨rfl, rfl⟩

/-- Proverbs 30:24 (Pym 29, 1115). -/
def v2_74 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.He, .MemFinal],
    [.Qof, .Tet, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Mem, .He],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Mem, .Het, .Kaf, .Mem, .Yod, .MemFinal]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 29 ∧ verseTotal .Hebrew v2_74 = 1115 := ⟨rfl, rfl⟩

/-- Proverbs 30:25 (Pym 26, 815). -/
def v2_75 : VerseOf .Hebrew := [
    [.He, .Nun, .Mem, .Lamed, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Zayin],
    [.Vav, .Yod, .Kaf, .Yod, .Nun, .Vav],
    [.Bet, .Qof, .Yod, .TsadiFinal],
    [.Lamed, .Het, .Mem, .MemFinal]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 26 ∧ verseTotal .Hebrew v2_75 = 815 := ⟨rfl, rfl⟩

/-- Proverbs 30:26 (Pym 27, 1813). -/
def v2_76 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Nun, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Bet, .Samekh, .Lamed, .Ayin],
    [.Bet, .Yod, .Tav, .MemFinal]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 27 ∧ verseTotal .Hebrew v2_76 = 1813 := ⟨rfl, rfl⟩

/-- Proverbs 30:27 (Pym 21, 740). -/
def v2_77 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Alef, .Resh, .Bet, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Het, .Tsadi, .TsadiFinal],
    [.Kaf, .Lamed, .Vav]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 21 ∧ verseTotal .Hebrew v2_77 = 740 := ⟨rfl, rfl⟩

/-- Proverbs 30:28 (Pym 27, 2225). -/
def v2_78 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Mem, .Yod, .Tav],
    [.Bet, .Yod, .Dalet, .Yod, .MemFinal],
    [.Tav, .Tav, .Pe, .Shin],
    [.Vav, .He, .Yod, .Alef],
    [.Bet, .He, .Yod, .Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 27 ∧ verseTotal .Hebrew v2_78 = 2225 := ⟨rfl, rfl⟩

/-- Proverbs 30:29 (Pym 30, 1735). -/
def v2_79 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .He],
    [.He, .Mem, .He],
    [.Mem, .Yod, .Tet, .Yod, .Bet, .Yod],
    [.Tsadi, .Ayin, .Dalet],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Mem, .Yod, .Tet, .Bet, .Yod],
    [.Lamed, .Kaf, .Tav]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 30 ∧ verseTotal .Hebrew v2_79 = 1735 := ⟨rfl, rfl⟩

/-- Proverbs 30:30 (Pym 25, 1190). -/
def v2_80 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Shin],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 25 ∧ verseTotal .Hebrew v2_80 = 1190 := ⟨rfl, rfl⟩

/-- Proverbs 30:31 (Pym 27, 2070). -/
def v2_81 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Zayin, .Yod, .Resh],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Tav, .Yod, .Shin],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Qof, .Vav, .MemFinal],
    [.Ayin, .Mem, .Vav]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 27 ∧ verseTotal .Hebrew v2_81 = 2070 := ⟨rfl, rfl⟩

/-- Proverbs 30:32 (Pym 24, 1910). -/
def v2_82 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Nun, .Bet, .Lamed, .Tav],
    [.Bet, .He, .Tav, .Nun, .Shin, .Alef],
    [.Vav, .Alef, .MemFinal],
    [.Zayin, .Mem, .Vav, .Tav],
    [.Yod, .Dalet],
    [.Lamed, .Pe, .He]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 24 ∧ verseTotal .Hebrew v2_82 = 1910 := ⟨rfl, rfl⟩

/-- Proverbs 30:33 (Pym 46, 1375). -/
def v2_83 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod, .TsadiFinal],
    [.Het, .Lamed, .Bet],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Het, .Mem, .Alef, .He],
    [.Vav, .Mem, .Yod, .TsadiFinal],
    [.Alef, .PeFinal],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Dalet, .MemFinal],
    [.Vav, .Mem, .Yod, .TsadiFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Resh, .Yod, .Bet]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 46 ∧ verseTotal .Hebrew v2_83 = 1375 := ⟨rfl, rfl⟩

/-- Proverbs 31:1 (Pym 26, 1978). -/
def v2_84 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Shin, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Samekh, .Resh, .Tav, .Vav],
    [.Alef, .Mem, .Vav]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 26 ∧ verseTotal .Hebrew v2_84 = 1978 := ⟨rfl, rfl⟩

/-- Proverbs 31:2 (Pym 23, 1098). -/
def v2_85 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Bet, .Resh, .Yod],
    [.Vav, .Mem, .He],
    [.Bet, .Resh],
    [.Bet, .Tet, .Nun, .Yod],
    [.Vav, .Mem, .He],
    [.Bet, .Resh],
    [.Nun, .Dalet, .Resh, .Yod]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 23 ∧ verseTotal .Hebrew v2_85 = 1098 := ⟨rfl, rfl⟩

/-- Proverbs 31:3 (Pym 30, 2273). -/
def v2_86 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Yod, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Lamed, .Mem, .Het, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 30 ∧ verseTotal .Hebrew v2_86 = 2273 := ⟨rfl, rfl⟩

/-- Proverbs 31:4 (Pym 40, 2161). -/
def v2_87 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Shin, .Tav, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Lamed, .Resh, .Vav, .Zayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Kaf, .Resh]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 40 ∧ verseTotal .Hebrew v2_87 = 2161 := ⟨rfl, rfl⟩

/-- Proverbs 31:5 (Pym 31, 2114). -/
def v2_88 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Shin, .Tav, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Het],
    [.Mem, .Het, .Qof, .Qof],
    [.Vav, .Yod, .Shin, .Nun, .He],
    [.Dalet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .Yod]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 31 ∧ verseTotal .Hebrew v2_88 = 2114 := ⟨rfl, rfl⟩

/-- Proverbs 31:6 (Pym 22, 1805). -/
def v2_89 : VerseOf .Hebrew := [
    [.Tav, .Nun, .Vav],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Alef, .Vav, .Bet, .Dalet],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Lamed, .Mem, .Resh, .Yod],
    [.Nun, .Pe, .Shin]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 22 ∧ verseTotal .Hebrew v2_89 = 1805 := ⟨rfl, rfl⟩

/-- Proverbs 31:7 (Pym 27, 2075). -/
def v2_90 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Tav, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Het],
    [.Resh, .Yod, .Shin, .Vav],
    [.Vav, .Ayin, .Mem, .Lamed, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 27 ∧ verseTotal .Hebrew v2_90 = 2075 := ⟨rfl, rfl⟩

/-- Proverbs 31:8 (Pym 24, 1030). -/
def v2_91 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het],
    [.Pe, .Yod, .KafFinal],
    [.Lamed, .Alef, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Het, .Lamed, .Vav, .PeFinal]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 24 ∧ verseTotal .Hebrew v2_91 = 1030 := ⟨rfl, rfl⟩

/-- Proverbs 31:9 (Pym 25, 1456). -/
def v2_92 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het],
    [.Pe, .Yod, .KafFinal],
    [.Shin, .Pe, .Tet],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 25 ∧ verseTotal .Hebrew v2_92 = 1456 := ⟨rfl, rfl⟩

/-- Proverbs 31:10 (Pym 27, 1799). -/
def v2_93 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav],
    [.Het, .Yod, .Lamed],
    [.Mem, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Vav, .Resh, .Het, .Qof],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .Resh, .He]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 27 ∧ verseTotal .Hebrew v2_93 = 1799 := ⟨rfl, rfl⟩

/-- Proverbs 31:11 (Pym 21, 840). -/
def v2_94 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Het],
    [.Bet, .He],
    [.Lamed, .Bet],
    [.Bet, .Ayin, .Lamed, .He],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Het, .Samekh, .Resh]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 21 ∧ verseTotal .Hebrew v2_94 = 840 := ⟨rfl, rfl⟩

/-- Proverbs 31:12 (Pym 23, 951). -/
def v2_95 : VerseOf .Hebrew := [
    [.Gimel, .Mem, .Lamed, .Tav, .He, .Vav],
    [.Tet, .Vav, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Ayin],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .He]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 23 ∧ verseTotal .Hebrew v2_95 = 951 := ⟨rfl, rfl⟩

/-- Proverbs 31:13 (Pym 25, 2746). -/
def v2_96 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .He],
    [.Tsadi, .Mem, .Resh],
    [.Vav, .Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Bet, .Het, .Pe, .TsadiFinal],
    [.Kaf, .Pe, .Yod, .He]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 25 ∧ verseTotal .Hebrew v2_96 = 2746 := ⟨rfl, rfl⟩

/-- Proverbs 31:14 (Pym 27, 2065). -/
def v2_97 : VerseOf .Hebrew := [
    [.He, .Yod, .Tav, .He],
    [.Kaf, .Alef, .Nun, .Yod, .Vav, .Tav],
    [.Samekh, .Vav, .Het, .Resh],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Tav, .Bet, .Yod, .Alef],
    [.Lamed, .Het, .Mem, .He]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 27 ∧ verseTotal .Hebrew v2_97 = 2065 := ⟨rfl, rfl⟩

/-- Proverbs 31:15 (Pym 34, 3174). -/
def v2_98 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Tet, .Resh, .PeFinal],
    [.Lamed, .Bet, .Yod, .Tav, .He],
    [.Vav, .Het, .Qof],
    [.Lamed, .Nun, .Ayin, .Resh, .Tav, .Yod, .He]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 34 ∧ verseTotal .Hebrew v2_98 = 3174 := ⟨rfl, rfl⟩

/-- Proverbs 31:16 (Pym 27, 1760). -/
def v2_99 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Mem, .He],
    [.Shin, .Dalet, .He],
    [.Vav, .Tav, .Qof, .Het, .He, .Vav],
    [.Mem, .Pe, .Resh, .Yod],
    [.Kaf, .Pe, .Yod, .He],
    [.Nun, .Tet, .Ayin],
    [.Kaf, .Resh, .MemFinal]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 27 ∧ verseTotal .Hebrew v2_99 = 1760 := ⟨rfl, rfl⟩

/-- Proverbs 31:17 (Pym 25, 2041). -/
def v2_100 : VerseOf .Hebrew := [
    [.Het, .Gimel, .Resh, .He],
    [.Bet, .Ayin, .Vav, .Zayin],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Vav, .Tav, .Alef, .Mem, .TsadiFinal],
    [.Zayin, .Resh, .Ayin, .Vav, .Tav, .Yod, .He]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 25 ∧ verseTotal .Hebrew v2_100 = 2041 := ⟨rfl, rfl⟩

/-- Proverbs 31:18 (Pym 26, 839). -/
def v2_101 : VerseOf .Hebrew := [
    [.Tet, .Ayin, .Mem, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Samekh, .Het, .Resh, .He],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Bet, .He],
    [.Bet, .Lamed, .Yod, .Lamed],
    [.Nun, .Resh, .He]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 26 ∧ verseTotal .Hebrew v2_101 = 839 := ⟨rfl, rfl⟩

/-- Proverbs 31:19 (Pym 26, 1627). -/
def v2_102 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .He],
    [.Shin, .Lamed, .Het, .He],
    [.Bet, .Kaf, .Yod, .Shin, .Vav, .Resh],
    [.Vav, .Kaf, .Pe, .Yod, .He],
    [.Tav, .Mem, .Kaf, .Vav],
    [.Pe, .Lamed, .KafFinal]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 26 ∧ verseTotal .Hebrew v2_102 = 1627 := ⟨rfl, rfl⟩

/-- Proverbs 31:20 (Pym 26, 1327). -/
def v2_103 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .He],
    [.Pe, .Resh, .Shin, .He],
    [.Lamed, .Ayin, .Nun, .Yod],
    [.Vav, .Yod, .Dalet, .Yod, .He],
    [.Shin, .Lamed, .Het, .He],
    [.Lamed, .Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 26 ∧ verseTotal .Hebrew v2_103 = 1327 := ⟨rfl, rfl⟩

/-- Proverbs 31:21 (Pym 30, 2691). -/
def v2_104 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef],
    [.Lamed, .Bet, .Yod, .Tav, .He],
    [.Mem, .Shin, .Lamed, .Gimel],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .He],
    [.Lamed, .Bet, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 30 ∧ verseTotal .Hebrew v2_104 = 2691 := ⟨rfl, rfl⟩

/-- Proverbs 31:22 (Pym 25, 2349). -/
def v2_105 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Shin, .Tav, .He],
    [.Lamed, .He],
    [.Shin, .Shin],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Lamed, .Bet, .Vav, .Shin, .He]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 25 ∧ verseTotal .Hebrew v2_105 = 2349 := ⟨rfl, rfl⟩

/-- Proverbs 31:23 (Pym 28, 2137). -/
def v2_106 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Lamed, .He],
    [.Bet, .Shin, .Bet, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 28 ∧ verseTotal .Hebrew v2_106 = 2137 := ⟨rfl, rfl⟩

/-- Proverbs 31:24 (Pym 28, 2523). -/
def v2_107 : VerseOf .Hebrew := [
    [.Samekh, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Shin, .Tav, .He],
    [.Vav, .Tav, .Mem, .Kaf, .Resh],
    [.Vav, .Het, .Gimel, .Vav, .Resh],
    [.Nun, .Tav, .Nun, .He],
    [.Lamed, .Kaf, .Nun, .Ayin, .Nun, .Yod]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 28 ∧ verseTotal .Hebrew v2_107 = 2523 := ⟨rfl, rfl⟩

/-- Proverbs 31:25 (Pym 25, 1800). -/
def v2_108 : VerseOf .Hebrew := [
    [.Ayin, .Zayin],
    [.Vav, .He, .Dalet, .Resh],
    [.Lamed, .Bet, .Vav, .Shin, .He],
    [.Vav, .Tav, .Shin, .Het, .Qof],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Resh, .Vav, .NunFinal]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 25 ∧ verseTotal .Hebrew v2_108 = 1800 := ⟨rfl, rfl⟩

/-- Proverbs 31:26 (Pym 27, 2238). -/
def v2_109 : VerseOf .Hebrew := [
    [.Pe, .Yod, .He],
    [.Pe, .Tav, .Het, .He],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Vav, .Tav, .Vav, .Resh, .Tav],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .Lamed],
    [.Lamed, .Shin, .Vav, .Nun, .He]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 27 ∧ verseTotal .Hebrew v2_109 = 2238 := ⟨rfl, rfl⟩

/-- Proverbs 31:27 (Pym 30, 2241). -/
def v2_110 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Pe, .Yod, .He],
    [.He, .Lamed, .Yod, .Kaf, .Vav, .Tav],
    [.Bet, .Yod, .Tav, .He],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Ayin, .Tsadi, .Lamed, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 30 ∧ verseTotal .Hebrew v2_110 = 2241 := ⟨rfl, rfl⟩

/-- Proverbs 31:28 (Pym 24, 934). -/
def v2_111 : VerseOf .Hebrew := [
    [.Qof, .Mem, .Vav],
    [.Bet, .Nun, .Yod, .He],
    [.Vav, .Yod, .Alef, .Shin, .Resh, .Vav, .He],
    [.Bet, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .He, .Lamed, .Lamed, .He]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 24 ∧ verseTotal .Hebrew v2_111 = 934 := ⟨rfl, rfl⟩

/-- Proverbs 31:29 (Pym 27, 2612). -/
def v2_112 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Vav, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Het, .Yod, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed, .Nun, .He]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 27 ∧ verseTotal .Hebrew v2_112 = 2612 := ⟨rfl, rfl⟩

/-- Proverbs 31:30 (Pym 33, 2635). -/
def v2_113 : VerseOf .Hebrew := [
    [.Shin, .Qof, .Resh],
    [.He, .Het, .NunFinal],
    [.Vav, .He, .Bet, .Lamed],
    [.He, .Yod, .Pe, .Yod],
    [.Alef, .Shin, .He],
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.Tav, .Tav, .He, .Lamed, .Lamed]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 33 ∧ verseTotal .Hebrew v2_113 = 2635 := ⟨rfl, rfl⟩

/-- Proverbs 31:31 (Pym 31, 1989). -/
def v2_114 : VerseOf .Hebrew := [
    [.Tav, .Nun, .Vav],
    [.Lamed, .He],
    [.Mem, .Pe, .Resh, .Yod],
    [.Yod, .Dalet, .Yod, .He],
    [.Vav, .Yod, .He, .Lamed, .Lamed, .Vav, .He],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 31 ∧ verseTotal .Hebrew v2_114 = 1989 := ⟨rfl, rfl⟩
