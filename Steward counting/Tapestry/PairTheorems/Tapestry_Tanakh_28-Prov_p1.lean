/-!
# The Tapestry — Tanakh 28-Prov, part 1 of 3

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


/-- Proverbs 1:1 (Pym 21, 1452). -/
def v0_0 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Lamed, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 21 ∧ verseTotal .Hebrew v0_0 = 1452 := ⟨rfl, rfl⟩

/-- Proverbs 1:2 (Pym 26, 1304). -/
def v0_1 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Mem, .Vav, .Samekh, .Resh],
    [.Lamed, .He, .Bet, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 26 ∧ verseTotal .Hebrew v0_1 = 1304 := ⟨rfl, rfl⟩

/-- Proverbs 1:3 (Pym 27, 2434). -/
def v0_2 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Het, .Tav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.He, .Shin, .Kaf, .Lamed],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 27 ∧ verseTotal .Hebrew v0_2 = 2434 := ⟨rfl, rfl⟩

/-- Proverbs 1:4 (Pym 25, 2628). -/
def v0_3 : VerseOf .Hebrew := [
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Pe, .Tav, .Alef, .Yod, .MemFinal],
    [.Ayin, .Resh, .Mem, .He],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Mem, .Zayin, .Mem, .He]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 25 ∧ verseTotal .Hebrew v0_3 = 2628 := ⟨rfl, rfl⟩

/-- Proverbs 1:5 (Pym 30, 1913). -/
def v0_4 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Ayin],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Qof, .Het],
    [.Vav, .Nun, .Bet, .Vav, .NunFinal],
    [.Tav, .Het, .Bet, .Lamed, .Vav, .Tav],
    [.Yod, .Qof, .Nun, .He]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 30 ∧ verseTotal .Hebrew v0_4 = 1913 := ⟨rfl, rfl⟩

/-- Proverbs 1:6 (Pym 29, 1450). -/
def v0_5 : VerseOf .Hebrew := [
    [.Lamed, .He, .Bet, .Yod, .NunFinal],
    [.Mem, .Shin, .Lamed],
    [.Vav, .Mem, .Lamed, .Yod, .Tsadi, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Yod, .Dalet, .Tav, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 29 ∧ verseTotal .Hebrew v0_5 = 1450 := ⟨rfl, rfl⟩

/-- Proverbs 1:7 (Pym 34, 2519). -/
def v0_6 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Dalet, .Ayin, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Vav, .Yod, .Lamed, .Yod, .MemFinal],
    [.Bet, .Zayin, .Vav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 34 ∧ verseTotal .Hebrew v0_6 = 2519 := ⟨rfl, rfl⟩

/-- Proverbs 1:8 (Pym 27, 2624). -/
def v0_7 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Bet, .Nun, .Yod],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tet, .Shin],
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Mem, .KafFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 27 ∧ verseTotal .Hebrew v0_7 = 2624 := ⟨rfl, rfl⟩

/-- Proverbs 1:9 (Pym 29, 2272). -/
def v0_8 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Yod, .Tav],
    [.Het, .NunFinal],
    [.He, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin, .KafFinal],
    [.Vav, .Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Resh, .Gimel, .Resh, .Tav, .Yod, .KafFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 29 ∧ verseTotal .Hebrew v0_8 = 2272 := ⟨rfl, rfl⟩

/-- Proverbs 1:10 (Pym 20, 1121). -/
def v0_9 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Pe, .Tav, .Vav, .KafFinal],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Alef]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 20 ∧ verseTotal .Hebrew v0_9 = 1121 := ⟨rfl, rfl⟩

/-- Proverbs 1:11 (Pym 34, 1705). -/
def v0_10 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Nun, .Alef, .Resh, .Bet, .He],
    [.Lamed, .Dalet, .MemFinal],
    [.Nun, .Tsadi, .Pe, .Nun, .He],
    [.Lamed, .Nun, .Qof, .Yod],
    [.Het, .Nun, .MemFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 34 ∧ verseTotal .Hebrew v0_10 = 1705 := ⟨rfl, rfl⟩

/-- Proverbs 1:12 (Pym 30, 1621). -/
def v0_11 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Kaf, .Shin, .Alef, .Vav, .Lamed],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 30 ∧ verseTotal .Hebrew v0_11 = 1621 := ⟨rfl, rfl⟩

/-- Proverbs 1:13 (Pym 24, 1551). -/
def v0_12 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Vav, .NunFinal],
    [.Yod, .Qof, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Nun, .Mem, .Lamed, .Alef],
    [.Bet, .Tav, .Yod, .Nun, .Vav],
    [.Shin, .Lamed, .Lamed]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 24 ∧ verseTotal .Hebrew v0_12 = 1551 := ⟨rfl, rfl⟩

/-- Proverbs 1:14 (Pym 30, 1532). -/
def v0_13 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Resh, .Lamed, .KafFinal],
    [.Tav, .Pe, .Yod, .Lamed],
    [.Bet, .Tav, .Vav, .Kaf, .Nun, .Vav],
    [.Kaf, .Yod, .Samekh],
    [.Alef, .Het, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 30 ∧ verseTotal .Hebrew v0_13 = 1532 := ⟨rfl, rfl⟩

/-- Proverbs 1:15 (Pym 29, 2565). -/
def v0_14 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Nun, .Ayin],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Mem, .Nun, .Tav, .Yod, .Bet, .Tav, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 29 ∧ verseTotal .Hebrew v0_14 = 2565 := ⟨rfl, rfl⟩

/-- Proverbs 1:16 (Pym 28, 1671). -/
def v0_15 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Ayin],
    [.Yod, .Resh, .Vav, .Tsadi, .Vav],
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 28 ∧ verseTotal .Hebrew v0_15 = 1671 := ⟨rfl, rfl⟩

/-- Proverbs 1:17 (Pym 26, 1729). -/
def v0_16 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Mem, .Zayin, .Resh, .He],
    [.He, .Resh, .Shin, .Tav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed],
    [.Kaf, .Nun, .PeFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 26 ∧ verseTotal .Hebrew v0_16 = 1729 := ⟨rfl, rfl⟩

/-- Proverbs 1:18 (Pym 23, 1520). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Lamed, .Dalet, .Mem, .MemFinal],
    [.Yod, .Alef, .Resh, .Bet, .Vav],
    [.Yod, .Tsadi, .Pe, .Nun, .Vav],
    [.Lamed, .Nun, .Pe, .Shin, .Tav, .MemFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 23 ∧ verseTotal .Hebrew v0_17 = 1520 := ⟨rfl, rfl⟩

/-- Proverbs 1:19 (Pym 28, 2126). -/
def v0_18 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Tsadi, .Ayin],
    [.Bet, .Tsadi, .Ayin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Qof, .Het]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 28 ∧ verseTotal .Hebrew v0_18 = 2126 := ⟨rfl, rfl⟩

/-- Proverbs 1:20 (Pym 26, 2844). -/
def v0_19 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Mem, .Vav, .Tav],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Tav, .Resh, .Nun, .He],
    [.Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Tav, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .He]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 26 ∧ verseTotal .Hebrew v0_19 = 2844 := ⟨rfl, rfl⟩

/-- Proverbs 1:21 (Pym 36, 3964). -/
def v0_20 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Mem, .Yod, .Vav, .Tav],
    [.Tav, .Qof, .Resh, .Alef],
    [.Bet, .Pe, .Tav, .Het, .Yod],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Tav, .Alef, .Mem, .Resh]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 36 ∧ verseTotal .Hebrew v0_20 = 3964 := ⟨rfl, rfl⟩

/-- Proverbs 1:22 (Pym 48, 3460). -/
def v0_21 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Pe, .Tav, .Yod, .MemFinal],
    [.Tav, .Alef, .He, .Bet, .Vav],
    [.Pe, .Tav, .Yod],
    [.Vav, .Lamed, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Vav, .NunFinal],
    [.Het, .Mem, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Shin, .Nun, .Alef, .Vav],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 48 ∧ verseTotal .Hebrew v0_21 = 3460 := ⟨rfl, rfl⟩

/-- Proverbs 1:23 (Pym 41, 2823). -/
def v0_22 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Tav, .Vav, .Kaf, .Het, .Tav, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Bet, .Yod, .Ayin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Resh, .Vav, .Het, .Yod],
    [.Alef, .Vav, .Dalet, .Yod, .Ayin, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 41 ∧ verseTotal .Hebrew v0_22 = 2823 := ⟨rfl, rfl⟩

/-- Proverbs 1:24 (Pym 31, 2366). -/
def v0_23 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Tav, .Mem, .Alef, .Nun, .Vav],
    [.Nun, .Tet, .Yod, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Shin, .Yod, .Bet]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 31 ∧ verseTotal .Hebrew v0_23 = 2366 := ⟨rfl, rfl⟩

/-- Proverbs 1:25 (Pym 26, 2716). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Resh, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Tav, .Yod],
    [.Vav, .Tav, .Vav, .Kaf, .Het, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Tav, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 26 ∧ verseTotal .Hebrew v0_24 = 2716 := ⟨rfl, rfl⟩

/-- Proverbs 1:26 (Pym 27, 851). -/
def v0_25 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Bet, .Alef, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Shin, .Het, .Qof],
    [.Alef, .Lamed, .Ayin, .Gimel],
    [.Bet, .Bet, .Alef],
    [.Pe, .Het, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 27 ∧ verseTotal .Hebrew v0_25 = 851 := ⟨rfl, rfl⟩

/-- Proverbs 1:27 (Pym 44, 1834). -/
def v0_26 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Alef],
    [.Kaf, .Shin, .Alef, .Vav, .He],
    [.Pe, .Het, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Pe, .He],
    [.Yod, .Alef, .Tav, .He],
    [.Bet, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Vav, .Tsadi, .Vav, .Qof, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 44 ∧ verseTotal .Hebrew v0_26 = 1834 := ⟨rfl, rfl⟩

/-- Proverbs 1:28 (Pym 33, 1508). -/
def v0_27 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Qof, .Resh, .Alef, .Nun, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Ayin, .Nun, .He],
    [.Yod, .Shin, .Het, .Resh, .Nun, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .Nun, .Nun, .Yod]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 33 ∧ verseTotal .Hebrew v0_27 = 1508 := ⟨rfl, rfl⟩

/-- Proverbs 1:29 (Pym 27, 2559). -/
def v0_28 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Nun, .Alef, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh, .Vav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 27 ∧ verseTotal .Hebrew v0_28 = 2559 := ⟨rfl, rfl⟩

/-- Proverbs 1:30 (Pym 22, 1681). -/
def v0_29 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.Lamed, .Ayin, .Tsadi, .Tav, .Yod],
    [.Nun, .Alef, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 22 ∧ verseTotal .Hebrew v0_29 = 1681 := ⟨rfl, rfl⟩

/-- Proverbs 1:31 (Pym 28, 1756). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Pe, .Resh, .Yod],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Mem, .Mem, .Ayin, .Tsadi, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 28 ∧ verseTotal .Hebrew v0_30 = 1756 := ⟨rfl, rfl⟩

/-- Proverbs 1:32 (Pym 32, 3315). -/
def v0_31 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Shin, .Vav, .Bet, .Tav],
    [.Pe, .Tav, .Yod, .MemFinal],
    [.Tav, .He, .Resh, .Gimel, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Tav, .Alef, .Bet, .Dalet, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 32 ∧ verseTotal .Hebrew v0_31 = 3315 := ⟨rfl, rfl⟩

/-- Proverbs 1:33 (Pym 25, 1669). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Bet, .Tet, .Het],
    [.Vav, .Shin, .Alef, .Nun, .NunFinal],
    [.Mem, .Pe, .Het, .Dalet],
    [.Resh, .Ayin, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 25 ∧ verseTotal .Hebrew v0_32 = 1669 := ⟨rfl, rfl⟩

/-- Proverbs 2:1 (Pym 25, 2455). -/
def v0_33 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Qof, .Het],
    [.Alef, .Mem, .Resh, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Tav, .Tsadi, .Pe, .NunFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 25 ∧ verseTotal .Hebrew v0_33 = 2455 := ⟨rfl, rfl⟩

/-- Proverbs 2:2 (Pym 27, 1587). -/
def v0_34 : VerseOf .Hebrew := [
    [.Lamed, .He, .Qof, .Shin, .Yod, .Bet],
    [.Lamed, .Het, .Kaf, .Mem, .He],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Tav, .Tet, .He],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 27 ∧ verseTotal .Hebrew v0_34 = 1587 := ⟨rfl, rfl⟩

/-- Proverbs 2:3 (Pym 26, 2368). -/
def v0_35 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Bet, .Yod, .Nun, .He],
    [.Tav, .Qof, .Resh, .Alef],
    [.Lamed, .Tav, .Bet, .Vav, .Nun, .He],
    [.Tav, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .KafFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 26 ∧ verseTotal .Hebrew v0_35 = 2368 := ⟨rfl, rfl⟩

/-- Proverbs 2:4 (Pym 27, 2142). -/
def v0_36 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Bet, .Qof, .Shin, .Nun, .He],
    [.Kaf, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Mem, .Tet, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Pe, .Shin, .Nun, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 27 ∧ verseTotal .Hebrew v0_36 = 2142 := ⟨rfl, rfl⟩

/-- Proverbs 2:5 (Pym 27, 2204). -/
def v0_37 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Bet, .Yod, .NunFinal],
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Mem, .Tsadi, .Alef]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 27 ∧ verseTotal .Hebrew v0_37 = 2204 := ⟨rfl, rfl⟩

/-- Proverbs 2:6 (Pym 26, 1668). -/
def v0_38 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tav, .NunFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .Pe, .Yod, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 26 ∧ verseTotal .Hebrew v0_38 = 1668 := ⟨rfl, rfl⟩

/-- Proverbs 2:7 (Pym 25, 2165). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Pe, .NunFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Tav, .Vav, .Shin, .Yod, .He],
    [.Mem, .Gimel, .NunFinal],
    [.Lamed, .He, .Lamed, .Kaf, .Yod],
    [.Tav, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 25 ∧ verseTotal .Hebrew v0_39 = 2165 := ⟨rfl, rfl⟩

/-- Proverbs 2:8 (Pym 26, 2282). -/
def v0_40 : VerseOf .Hebrew := [
    [.Lamed, .Nun, .Tsadi, .Resh],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Het, .Samekh, .Yod, .Dalet, .Vav],
    [.Yod, .Shin, .Mem, .Resh]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 26 ∧ verseTotal .Hebrew v0_40 = 2282 := ⟨rfl, rfl⟩

/-- Proverbs 2:9 (Pym 30, 1915). -/
def v0_41 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Bet, .Yod, .NunFinal],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Gimel, .Lamed],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 30 ∧ verseTotal .Hebrew v0_41 = 1915 := ⟨rfl, rfl⟩

/-- Proverbs 2:10 (Pym 27, 1696). -/
def v0_42 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Het, .Kaf, .Mem, .He],
    [.Bet, .Lamed, .Bet, .KafFinal],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Lamed, .Nun, .Pe, .Shin, .KafFinal],
    [.Yod, .Nun, .Ayin, .MemFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 27 ∧ verseTotal .Hebrew v0_42 = 1696 := ⟨rfl, rfl⟩

/-- Proverbs 2:11 (Pym 23, 2390). -/
def v0_43 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .He],
    [.Tav, .Shin, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Tav, .Nun, .Tsadi, .Resh, .Kaf, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 23 ∧ verseTotal .Hebrew v0_43 = 2390 := ⟨rfl, rfl⟩

/-- Proverbs 2:12 (Pym 26, 2227). -/
def v0_44 : VerseOf .Hebrew := [
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Resh, .Ayin],
    [.Mem, .Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 26 ∧ verseTotal .Hebrew v0_44 = 2227 := ⟨rfl, rfl⟩

/-- Proverbs 2:13 (Pym 26, 2303). -/
def v0_45 : VerseOf .Hebrew := [
    [.He, .Ayin, .Zayin, .Bet, .Yod, .MemFinal],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Yod, .Shin, .Resh],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Het, .Shin, .KafFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 26 ∧ verseTotal .Hebrew v0_45 = 2303 := ⟨rfl, rfl⟩

/-- Proverbs 2:14 (Pym 27, 2721). -/
def v0_46 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Het, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Ayin],
    [.Yod, .Gimel, .Yod, .Lamed, .Vav],
    [.Bet, .Tav, .He, .Pe, .Kaf, .Vav, .Tav],
    [.Resh, .Ayin]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 27 ∧ verseTotal .Hebrew v0_46 = 2721 := ⟨rfl, rfl⟩

/-- Proverbs 2:15 (Pym 30, 2425). -/
def v0_47 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Het, .Tav, .Yod, .He, .MemFinal],
    [.Ayin, .Qof, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Lamed, .Vav, .Zayin, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Gimel, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 30 ∧ verseTotal .Hebrew v0_47 = 2425 := ⟨rfl, rfl⟩

/-- Proverbs 2:16 (Pym 30, 1482). -/
def v0_48 : VerseOf .Hebrew := [
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Mem, .Alef, .Shin, .He],
    [.Zayin, .Resh, .He],
    [.Mem, .Nun, .Kaf, .Resh, .Yod, .He],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.He, .Het, .Lamed, .Yod, .Qof, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 30 ∧ verseTotal .Hebrew v0_48 = 1482 := ⟨rfl, rfl⟩

/-- Proverbs 2:17 (Pym 31, 2345). -/
def v0_49 : VerseOf .Hebrew := [
    [.He, .Ayin, .Zayin, .Bet, .Tav],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He],
    [.Shin, .Kaf, .Het, .He]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 31 ∧ verseTotal .Hebrew v0_49 = 2345 := ⟨rfl, rfl⟩

/-- Proverbs 2:18 (Pym 29, 2163). -/
def v0_50 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Het, .He],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Tav],
    [.Bet, .Yod, .Tav, .He],
    [.Vav, .Alef, .Lamed],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Mem, .Ayin, .Gimel, .Lamed, .Tav, .Yod, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 29 ∧ verseTotal .Hebrew v0_50 = 2163 := ⟨rfl, rfl⟩

/-- Proverbs 2:19 (Pym 31, 1522). -/
def v0_51 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Bet, .Alef, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Gimel, .Vav],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 31 ∧ verseTotal .Hebrew v0_51 = 1522 := ⟨rfl, rfl⟩

/-- Proverbs 2:20 (Pym 32, 2748). -/
def v0_52 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Het, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Tav, .Shin, .Mem, .Resh]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 32 ∧ verseTotal .Hebrew v0_52 = 2748 := ⟨rfl, rfl⟩

/-- Proverbs 2:21 (Pym 29, 2442). -/
def v0_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Vav, .Tav, .Resh, .Vav],
    [.Bet, .He]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 29 ∧ verseTotal .Hebrew v0_53 = 2442 := ⟨rfl, rfl⟩

/-- Proverbs 2:22 (Pym 30, 1883). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Vav, .Bet, .Vav, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Yod, .Samekh, .Het, .Vav],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 30 ∧ verseTotal .Hebrew v0_54 = 1883 := ⟨rfl, rfl⟩

/-- Proverbs 3:1 (Pym 26, 2741). -/
def v0_55 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .Het],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Yod, .Tsadi, .Resh],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 26 ∧ verseTotal .Hebrew v0_55 = 2741 := ⟨rfl, rfl⟩

/-- Proverbs 3:2 (Pym 31, 1785). -/
def v0_56 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Vav, .Tav],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 31 ∧ verseTotal .Hebrew v0_56 = 1785 := ⟨rfl, rfl⟩

/-- Proverbs 3:3 (Pym 40, 2899). -/
def v0_57 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Qof, .Shin, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Resh, .Gimel, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Kaf, .Tav, .Bet, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Vav, .Het],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 40 ∧ verseTotal .Hebrew v0_57 = 2899 := ⟨rfl, rfl⟩

/-- Proverbs 3:4 (Pym 27, 847). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Vav, .Shin, .Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 27 ∧ verseTotal .Hebrew v0_58 = 847 := ⟨rfl, rfl⟩

/-- Proverbs 3:5 (Pym 29, 1550). -/
def v0_59 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Het],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Nun, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Ayin, .NunFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 29 ∧ verseTotal .Hebrew v0_59 = 1550 := ⟨rfl, rfl⟩

/-- Proverbs 3:6 (Pym 26, 1568). -/
def v0_60 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Dalet, .Ayin, .He, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Yod, .Shin, .Resh],
    [.Alef, .Resh, .Het, .Tav, .Yod, .KafFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 26 ∧ verseTotal .Hebrew v0_60 = 1568 := ⟨rfl, rfl⟩

/-- Proverbs 3:7 (Pym 30, 1896). -/
def v0_61 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Samekh, .Vav, .Resh],
    [.Mem, .Resh, .Ayin]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 30 ∧ verseTotal .Hebrew v0_61 = 1896 := ⟨rfl, rfl⟩

/-- Proverbs 3:8 (Pym 25, 2740). -/
def v0_62 : VerseOf .Hebrew := [
    [.Resh, .Pe, .Alef, .Vav, .Tav],
    [.Tav, .He, .Yod],
    [.Lamed, .Shin, .Resh, .KafFinal],
    [.Vav, .Shin, .Qof, .Vav, .Yod],
    [.Lamed, .Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 25 ∧ verseTotal .Hebrew v0_62 = 2740 := ⟨rfl, rfl⟩

/-- Proverbs 3:9 (Pym 29, 2410). -/
def v0_63 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He, .Vav, .Nun, .KafFinal],
    [.Vav, .Mem, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .KafFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 29 ∧ verseTotal .Hebrew v0_63 = 2410 := ⟨rfl, rfl⟩

/-- Proverbs 3:10 (Pym 30, 2046). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Samekh, .Mem, .Yod, .KafFinal],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Yod, .Qof, .Bet, .Yod, .KafFinal],
    [.Yod, .Pe, .Resh, .Tsadi, .Vav]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 30 ∧ verseTotal .Hebrew v0_64 = 2046 := ⟨rfl, rfl⟩

/-- Proverbs 3:11 (Pym 30, 2395). -/
def v0_65 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Samekh, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Alef, .Samekh],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Qof, .TsadiFinal],
    [.Bet, .Tav, .Vav, .Kaf, .Het, .Tav, .Vav]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 30 ∧ verseTotal .Hebrew v0_65 = 2395 := ⟨rfl, rfl⟩

/-- Proverbs 3:12 (Pym 32, 1817). -/
def v0_66 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .He, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Vav, .Kaf, .Yod, .Het],
    [.Vav, .Kaf, .Alef, .Bet],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Tsadi, .He]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 32 ∧ verseTotal .Hebrew v0_66 = 1817 := ⟨rfl, rfl⟩

/-- Proverbs 3:13 (Pym 27, 1474). -/
def v0_67 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Tsadi, .Alef],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Yod, .Pe, .Yod, .Qof],
    [.Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 27 ∧ verseTotal .Hebrew v0_67 = 1474 := ⟨rfl, rfl⟩

/-- Proverbs 3:14 (Pym 28, 1952). -/
def v0_68 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Samekh, .Het, .Resh, .He],
    [.Mem, .Samekh, .Het, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Mem, .Het, .Resh, .Vav, .TsadiFinal],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 28 ∧ verseTotal .Hebrew v0_68 = 1952 := ⟨rfl, rfl⟩

/-- Proverbs 3:15 (Pym 29, 1185). -/
def v0_69 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Resh, .He],
    [.He, .Yod, .Alef],
    [.Mem, .Pe, .Nun, .Yod, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Vav],
    [.Bet, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 29 ∧ verseTotal .Hebrew v0_69 = 1185 := ⟨rfl, rfl⟩

/-- Proverbs 3:16 (Pym 28, 1430). -/
def v0_70 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .He],
    [.Bet, .Shin, .Mem, .Alef, .Vav, .Lamed, .He],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 28 ∧ verseTotal .Hebrew v0_70 = 1430 := ⟨rfl, rfl⟩

/-- Proverbs 3:17 (Pym 27, 1948). -/
def v0_71 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Yod, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Nun, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav, .Yod, .He],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 27 ∧ verseTotal .Hebrew v0_71 = 1948 := ⟨rfl, rfl⟩

/-- Proverbs 3:18 (Pym 29, 1518). -/
def v0_72 : VerseOf .Hebrew := [
    [.Ayin, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Lamed, .Mem, .Het, .Zayin, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .He],
    [.Vav, .Tav, .Mem, .Kaf, .Yod, .He],
    [.Mem, .Alef, .Shin, .Resh]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 29 ∧ verseTotal .Hebrew v0_72 = 1518 := ⟨rfl, rfl⟩

/-- Proverbs 3:19 (Pym 29, 1447). -/
def v0_73 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Yod, .Samekh, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Vav, .Nun, .NunFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 29 ∧ verseTotal .Hebrew v0_73 = 1447 := ⟨rfl, rfl⟩

/-- Proverbs 3:20 (Pym 29, 2436). -/
def v0_74 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Ayin, .Tav, .Vav],
    [.Tav, .He, .Vav, .Mem, .Vav, .Tav],
    [.Nun, .Bet, .Qof, .Ayin, .Vav],
    [.Vav, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Yod, .Resh, .Ayin, .Pe, .Vav],
    [.Tet, .Lamed]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 29 ∧ verseTotal .Hebrew v0_74 = 2436 := ⟨rfl, rfl⟩

/-- Proverbs 3:21 (Pym 27, 1499). -/
def v0_75 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Lamed, .Zayin, .Vav],
    [.Mem, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Nun, .Tsadi, .Resh],
    [.Tav, .Shin, .Yod, .He],
    [.Vav, .Mem, .Zayin, .Mem, .He]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 27 ∧ verseTotal .Hebrew v0_75 = 1499 := ⟨rfl, rfl⟩

/-- Proverbs 3:22 (Pym 25, 1515). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Het, .NunFinal],
    [.Lamed, .Gimel, .Resh, .Gimel, .Resh, .Tav, .Yod, .KafFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 25 ∧ verseTotal .Hebrew v0_76 = 1515 := ⟨rfl, rfl⟩

/-- Proverbs 3:23 (Pym 24, 1530). -/
def v0_77 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Resh, .Gimel, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Vav, .PeFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 24 ∧ verseTotal .Hebrew v0_77 = 1530 := ⟨rfl, rfl⟩

/-- Proverbs 3:24 (Pym 26, 3067). -/
def v0_78 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Het, .Dalet],
    [.Vav, .Shin, .Kaf, .Bet, .Tav],
    [.Vav, .Ayin, .Resh, .Bet, .He],
    [.Shin, .Nun, .Tav, .KafFinal]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 26 ∧ verseTotal .Hebrew v0_78 = 3067 := ⟨rfl, rfl⟩

/-- Proverbs 3:25 (Pym 29, 3095). -/
def v0_79 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Pe, .Het, .Dalet],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Vav, .Mem, .Shin, .Alef, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 29 ∧ verseTotal .Hebrew v0_79 = 3095 := ⟨rfl, rfl⟩

/-- Proverbs 3:26 (Pym 27, 1111). -/
def v0_80 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Kaf, .Samekh, .Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .Resh],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Dalet]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 27 ∧ verseTotal .Hebrew v0_80 = 1111 := ⟨rfl, rfl⟩

/-- Proverbs 3:27 (Pym 32, 2100). -/
def v0_81 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Mem, .Nun, .Ayin],
    [.Tet, .Vav, .Bet],
    [.Mem, .Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Alef, .Lamed],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 32 ∧ verseTotal .Hebrew v0_81 = 2100 := ⟨rfl, rfl⟩

/-- Proverbs 3:28 (Pym 30, 2808). -/
def v0_82 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Resh, .Ayin, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Shin, .Vav, .Bet],
    [.Vav, .Mem, .Het, .Resh],
    [.Alef, .Tav, .NunFinal],
    [.Vav, .Yod, .Shin],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 30 ∧ verseTotal .Hebrew v0_82 = 2808 := ⟨rfl, rfl⟩

/-- Proverbs 3:29 (Pym 29, 2410). -/
def v0_83 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Het, .Resh, .Shin],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Vav, .Shin, .Bet],
    [.Lamed, .Bet, .Tet, .Het],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 29 ∧ verseTotal .Hebrew v0_83 = 2410 := ⟨rfl, rfl⟩

/-- Proverbs 3:30 (Pym 25, 1332). -/
def v0_84 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Resh, .Vav, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Nun, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Gimel, .Mem, .Lamed, .KafFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 25 ∧ verseTotal .Hebrew v0_84 = 1332 := ⟨rfl, rfl⟩

/-- Proverbs 3:31 (Pym 28, 1942). -/
def v0_85 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Qof, .Nun, .Alef],
    [.Bet, .Alef, .Yod, .Shin],
    [.Het, .Mem, .Samekh],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Het, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 28 ∧ verseTotal .Hebrew v0_85 = 1942 := ⟨rfl, rfl⟩

/-- Proverbs 3:32 (Pym 27, 2070). -/
def v0_86 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Lamed, .Vav, .Zayin],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Samekh, .Vav, .Dalet, .Vav]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 27 ∧ verseTotal .Hebrew v0_86 = 2070 := ⟨rfl, rfl⟩

/-- Proverbs 3:33 (Pym 29, 2204). -/
def v0_87 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Nun, .Vav, .He],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Bet, .Resh, .KafFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 29 ∧ verseTotal .Hebrew v0_87 = 2204 := ⟨rfl, rfl⟩

/-- Proverbs 3:34 (Pym 26, 1127). -/
def v0_88 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Lamed, .Tsadi, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .Yod, .TsadiFinal],
    [.Vav, .Lamed, .Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Het, .NunFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 26 ∧ verseTotal .Hebrew v0_88 = 1127 := ⟨rfl, rfl⟩

/-- Proverbs 3:35 (Pym 29, 906). -/
def v0_89 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Nun, .Het, .Lamed, .Vav],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Qof, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 29 ∧ verseTotal .Hebrew v0_89 = 906 := ⟨rfl, rfl⟩

/-- Proverbs 4:1 (Pym 29, 1827). -/
def v0_90 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Bet],
    [.Vav, .He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 29 ∧ verseTotal .Hebrew v0_90 = 1827 := ⟨rfl, rfl⟩

/-- Proverbs 4:2 (Pym 27, 2667). -/
def v0_91 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het],
    [.Tet, .Vav, .Bet],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet, .Vav]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 27 ∧ verseTotal .Hebrew v0_91 = 2667 := ⟨rfl, rfl⟩

/-- Proverbs 4:3 (Pym 27, 1039). -/
def v0_92 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Yod],
    [.Resh, .KafFinal],
    [.Vav, .Yod, .Het, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Mem, .Yod]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 27 ∧ verseTotal .Hebrew v0_92 = 1039 := ⟨rfl, rfl⟩

/-- Proverbs 4:4 (Pym 35, 2426). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Yod, .Tav, .Mem, .KafFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Bet, .KafFinal],
    [.Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Het, .Yod, .He]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 35 ∧ verseTotal .Hebrew v0_93 = 2426 := ⟨rfl, rfl⟩

/-- Proverbs 4:5 (Pym 32, 2036). -/
def v0_94 : VerseOf .Hebrew := [
    [.Qof, .Nun, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Qof, .Nun, .He],
    [.Bet, .Yod, .Nun, .He],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .Het],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tet],
    [.Mem, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 32 ∧ verseTotal .Hebrew v0_94 = 2036 := ⟨rfl, rfl⟩

/-- Proverbs 4:6 (Pym 22, 2210). -/
def v0_95 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet, .He],
    [.Vav, .Tav, .Shin, .Mem, .Resh, .KafFinal],
    [.Alef, .He, .Bet, .He],
    [.Vav, .Tav, .Tsadi, .Resh, .KafFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 22 ∧ verseTotal .Hebrew v0_95 = 2210 := ⟨rfl, rfl⟩

/-- Proverbs 4:7 (Pym 32, 1722). -/
def v0_96 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Qof, .Nun, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Qof, .Nun, .Yod, .Nun, .KafFinal],
    [.Qof, .Nun, .He],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 32 ∧ verseTotal .Hebrew v0_96 = 1722 := ⟨rfl, rfl⟩

/-- Proverbs 4:8 (Pym 25, 1938). -/
def v0_97 : VerseOf .Hebrew := [
    [.Samekh, .Lamed, .Samekh, .Lamed, .He],
    [.Vav, .Tav, .Resh, .Vav, .Mem, .Mem, .KafFinal],
    [.Tav, .Kaf, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Het, .Bet, .Qof, .Nun, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 25 ∧ verseTotal .Hebrew v0_97 = 1938 := ⟨rfl, rfl⟩

/-- Proverbs 4:9 (Pym 28, 4178). -/
def v0_98 : VerseOf .Hebrew := [
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Resh, .Alef, .Shin, .KafFinal],
    [.Lamed, .Vav, .Yod, .Tav],
    [.Het, .NunFinal],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Tav, .Mem, .Gimel, .Nun, .KafFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 28 ∧ verseTotal .Hebrew v0_98 = 4178 := ⟨rfl, rfl⟩

/-- Proverbs 4:10 (Pym 28, 1935). -/
def v0_99 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Bet, .Nun, .Yod],
    [.Vav, .Qof, .Het],
    [.Alef, .Mem, .Resh, .Yod],
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .Nun, .Vav, .Tav],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 28 ∧ verseTotal .Hebrew v0_99 = 1935 := ⟨rfl, rfl⟩

/-- Proverbs 4:11 (Pym 29, 2258). -/
def v0_100 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Het, .Kaf, .Mem, .He],
    [.He, .Resh, .Tav, .Yod, .KafFinal],
    [.He, .Dalet, .Resh, .Kaf, .Tav, .Yod, .KafFinal],
    [.Bet, .Mem, .Ayin, .Gimel, .Lamed, .Yod],
    [.Yod, .Shin, .Resh]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 29 ∧ verseTotal .Hebrew v0_100 = 2258 := ⟨rfl, rfl⟩

/-- Proverbs 4:12 (Pym 27, 2511). -/
def v0_101 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Resh],
    [.Tsadi, .Ayin, .Dalet, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Resh, .Vav, .TsadiFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Shin, .Lamed]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 27 ∧ verseTotal .Hebrew v0_101 = 2511 := ⟨rfl, rfl⟩

/-- Proverbs 4:13 (Pym 27, 1578). -/
def v0_102 : VerseOf .Hebrew := [
    [.He, .Het, .Zayin, .Qof],
    [.Bet, .Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Resh, .PeFinal],
    [.Nun, .Tsadi, .Resh, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.Het, .Yod, .Yod, .KafFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 27 ∧ verseTotal .Hebrew v0_102 = 1578 := ⟨rfl, rfl⟩

/-- Proverbs 4:14 (Pym 29, 2749). -/
def v0_103 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh, .Het],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Alef, .Shin, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 29 ∧ verseTotal .Hebrew v0_103 = 2749 := ⟨rfl, rfl⟩

/-- Proverbs 4:15 (Pym 26, 1826). -/
def v0_104 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Ayin, .He, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Bet, .Vav],
    [.Shin, .Tet, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Bet, .Vav, .Resh]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 26 ∧ verseTotal .Hebrew v0_104 = 1826 := ⟨rfl, rfl⟩

/-- Proverbs 4:16 (Pym 36, 2120). -/
def v0_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Nun, .Gimel, .Zayin, .Lamed, .He],
    [.Shin, .Nun, .Tav, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Shin, .Vav, .Lamed, .Vav]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 36 ∧ verseTotal .Hebrew v0_105 = 2120 := ⟨rfl, rfl⟩

/-- Proverbs 4:17 (Pym 25, 1712). -/
def v0_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Het, .Mem, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Het, .Mem, .Samekh, .Yod, .MemFinal],
    [.Yod, .Shin, .Tav, .Vav]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 25 ∧ verseTotal .Hebrew v0_106 = 1712 := ⟨rfl, rfl⟩

/-- Proverbs 4:18 (Pym 35, 1289). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Het],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Kaf, .Alef, .Vav, .Resh],
    [.Nun, .Gimel, .He],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Alef, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 35 ∧ verseTotal .Hebrew v0_107 = 1289 := ⟨rfl, rfl⟩

/-- Proverbs 4:19 (Pym 27, 1514). -/
def v0_108 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Alef, .Pe, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Bet, .Mem, .He],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 27 ∧ verseTotal .Hebrew v0_108 = 1514 := ⟨rfl, rfl⟩

/-- Proverbs 4:20 (Pym 25, 1103). -/
def v0_109 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh, .Yod],
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Lamed, .Alef, .Mem, .Resh, .Yod],
    [.He, .Tet],
    [.Alef, .Zayin, .Nun, .KafFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 25 ∧ verseTotal .Hebrew v0_109 = 1103 := ⟨rfl, rfl⟩

/-- Proverbs 4:21 (Pym 25, 1356). -/
def v0_110 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Lamed, .Yod, .Zayin, .Vav],
    [.Mem, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Shin, .Mem, .Resh, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Lamed, .Bet, .Bet, .KafFinal]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 25 ∧ verseTotal .Hebrew v0_110 = 1356 := ⟨rfl, rfl⟩

/-- Proverbs 4:22 (Pym 27, 1274). -/
def v0_111 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Yod, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Mem, .Tsadi, .Alef, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Resh, .Pe, .Alef]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 27 ∧ verseTotal .Hebrew v0_111 = 1274 := ⟨rfl, rfl⟩

/-- Proverbs 4:23 (Pym 29, 2199). -/
def v0_112 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Shin, .Mem, .Resh],
    [.Nun, .Tsadi, .Resh],
    [.Lamed, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Tav, .Vav, .Tsadi, .Alef, .Vav, .Tav],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 29 ∧ verseTotal .Hebrew v0_112 = 2199 := ⟨rfl, rfl⟩

/-- Proverbs 4:24 (Pym 30, 3018). -/
def v0_113 : VerseOf .Hebrew := [
    [.He, .Samekh, .Resh],
    [.Mem, .Mem, .KafFinal],
    [.Ayin, .Qof, .Shin, .Vav, .Tav],
    [.Pe, .He],
    [.Vav, .Lamed, .Zayin, .Vav, .Tav],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.He, .Resh, .Het, .Qof],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 30 ∧ verseTotal .Hebrew v0_113 = 3018 := ⟨rfl, rfl⟩

/-- Proverbs 4:25 (Pym 30, 1244). -/
def v0_114 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Nun, .Kaf, .Het],
    [.Yod, .Bet, .Yod, .Tet, .Vav],
    [.Vav, .Ayin, .Pe, .Ayin, .Pe, .Yod, .KafFinal],
    [.Yod, .Yod, .Shin, .Resh, .Vav],
    [.Nun, .Gimel, .Dalet, .KafFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 30 ∧ verseTotal .Hebrew v0_114 = 1244 := ⟨rfl, rfl⟩

/-- Proverbs 4:26 (Pym 23, 962). -/
def v0_115 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Samekh],
    [.Mem, .Ayin, .Gimel, .Lamed],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Yod, .Kaf, .Nun, .Vav]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 23 ∧ verseTotal .Hebrew v0_115 = 962 := ⟨rfl, rfl⟩

/-- Proverbs 4:27 (Pym 24, 1761). -/
def v0_116 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tet],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.He, .Samekh, .Resh],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Mem, .Resh, .Ayin]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 24 ∧ verseTotal .Hebrew v0_116 = 1761 := ⟨rfl, rfl⟩

/-- Proverbs 5:1 (Pym 28, 1982). -/
def v0_117 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Het, .Kaf, .Mem, .Tav, .Yod],
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Lamed, .Tav, .Bet, .Vav, .Nun, .Tav, .Yod],
    [.He, .Tet],
    [.Alef, .Zayin, .Nun, .KafFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 28 ∧ verseTotal .Hebrew v0_117 = 1982 := ⟨rfl, rfl⟩

/-- Proverbs 5:2 (Pym 23, 2709). -/
def v0_118 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Yod, .Nun, .Tsadi, .Resh, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 23 ∧ verseTotal .Hebrew v0_118 = 2709 := ⟨rfl, rfl⟩

/-- Proverbs 5:3 (Pym 28, 2713). -/
def v0_119 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Pe, .Tav],
    [.Tav, .Tet, .Pe, .Nun, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Zayin, .Resh, .He],
    [.Vav, .Het, .Lamed, .Qof],
    [.Mem, .Shin, .Mem, .NunFinal],
    [.Het, .Kaf, .He]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 28 ∧ verseTotal .Hebrew v0_119 = 2713 := ⟨rfl, rfl⟩

/-- Proverbs 5:4 (Pym 26, 1793). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Mem, .Resh, .He],
    [.Kaf, .Lamed, .Ayin, .Nun, .He],
    [.Het, .Dalet, .He],
    [.Kaf, .Het, .Resh, .Bet],
    [.Pe, .Yod, .Vav, .Tav]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 26 ∧ verseTotal .Hebrew v0_120 = 1793 := ⟨rfl, rfl⟩

/-- Proverbs 5:5 (Pym 27, 2306). -/
def v0_121 : VerseOf .Hebrew := [
    [.Resh, .Gimel, .Lamed, .Yod, .He],
    [.Yod, .Resh, .Dalet, .Vav, .Tav],
    [.Mem, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Tsadi, .Ayin, .Dalet, .Yod, .He],
    [.Yod, .Tav, .Mem, .Kaf, .Vav]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 27 ∧ verseTotal .Hebrew v0_121 = 2306 := ⟨rfl, rfl⟩

/-- Proverbs 5:6 (Pym 28, 2166). -/
def v0_122 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Het],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Pe, .Lamed, .Samekh],
    [.Nun, .Ayin, .Vav],
    [.Mem, .Ayin, .Gimel, .Lamed, .Tav, .Yod, .He],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 28 ∧ verseTotal .Hebrew v0_122 = 2166 := ⟨rfl, rfl⟩

/-- Proverbs 5:7 (Pym 29, 2129). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Samekh, .Vav, .Resh, .Vav],
    [.Mem, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 29 ∧ verseTotal .Hebrew v0_123 = 2129 := ⟨rfl, rfl⟩

/-- Proverbs 5:8 (Pym 29, 2387). -/
def v0_124 : VerseOf .Hebrew := [
    [.He, .Resh, .Het, .Qof],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 29 ∧ verseTotal .Hebrew v0_124 = 2387 := ⟨rfl, rfl⟩

/-- Proverbs 5:9 (Pym 27, 2358). -/
def v0_125 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Dalet, .KafFinal],
    [.Vav, .Shin, .Nun, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Kaf, .Zayin, .Resh, .Yod]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 27 ∧ verseTotal .Hebrew v0_125 = 2358 := ⟨rfl, rfl⟩

/-- Proverbs 5:10 (Pym 28, 1715). -/
def v0_126 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Het, .KafFinal],
    [.Vav, .Ayin, .Tsadi, .Bet, .Yod, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Nun, .Kaf, .Resh, .Yod]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 28 ∧ verseTotal .Hebrew v0_126 = 1715 := ⟨rfl, rfl⟩

/-- Proverbs 5:11 (Pym 26, 2649). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Nun, .He, .Mem, .Tav],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav, .KafFinal],
    [.Bet, .Kaf, .Lamed, .Vav, .Tav],
    [.Bet, .Shin, .Resh, .KafFinal],
    [.Vav, .Shin, .Alef, .Resh, .KafFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 26 ∧ verseTotal .Hebrew v0_127 = 2649 := ⟨rfl, rfl⟩

/-- Proverbs 5:12 (Pym 29, 2768). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Yod, .KafFinal],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Tav, .Vav, .Kaf, .Het, .Tav],
    [.Nun, .Alef, .TsadiFinal],
    [.Lamed, .Bet, .Yod]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 29 ∧ verseTotal .Hebrew v0_128 = 2768 := ⟨rfl, rfl⟩

/-- Proverbs 5:13 (Pym 34, 1944). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Mem, .Vav, .Resh, .Yod],
    [.Vav, .Lamed, .Mem, .Lamed, .Mem, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.He, .Tet, .Yod, .Tav, .Yod],
    [.Alef, .Zayin, .Nun, .Yod]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 34 ∧ verseTotal .Hebrew v0_129 = 1944 := ⟨rfl, rfl⟩

/-- Proverbs 5:14 (Pym 25, 1544). -/
def v0_130 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Ayin, .Tet],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Resh, .Ayin],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Qof, .He, .Lamed],
    [.Vav, .Ayin, .Dalet, .He]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 25 ∧ verseTotal .Hebrew v0_130 = 1544 := ⟨rfl, rfl⟩

/-- Proverbs 5:15 (Pym 25, 1895). -/
def v0_131 : VerseOf .Hebrew := [
    [.Shin, .Tav, .He],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Bet, .Vav, .Resh, .KafFinal],
    [.Vav, .Nun, .Zayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Alef, .Resh, .KafFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 25 ∧ verseTotal .Hebrew v0_131 = 1895 := ⟨rfl, rfl⟩

/-- Proverbs 5:16 (Pym 29, 1732). -/
def v0_132 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Vav, .Tsadi, .Vav],
    [.Mem, .Ayin, .Yod, .Nun, .Tav, .Yod, .KafFinal],
    [.Het, .Vav, .Tsadi, .He],
    [.Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Pe, .Lamed, .Gimel, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 29 ∧ verseTotal .Hebrew v0_132 = 1732 := ⟨rfl, rfl⟩

/-- Proverbs 5:17 (Pym 22, 912). -/
def v0_133 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Zayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 22 ∧ verseTotal .Hebrew v0_133 = 912 := ⟨rfl, rfl⟩

/-- Proverbs 5:18 (Pym 25, 2060). -/
def v0_134 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Mem, .Qof, .Vav, .Resh, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Vav, .Shin, .Mem, .Het],
    [.Mem, .Alef, .Shin, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .KafFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 25 ∧ verseTotal .Hebrew v0_134 = 2060 := ⟨rfl, rfl⟩

/-- Proverbs 5:19 (Pym 43, 3431). -/
def v0_135 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Lamed, .Tav],
    [.Alef, .He, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Tav],
    [.Het, .NunFinal],
    [.Dalet, .Dalet, .Yod, .He],
    [.Yod, .Resh, .Vav, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Bet, .Alef, .He, .Bet, .Tav, .He],
    [.Tav, .Shin, .Gimel, .He],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 43 ∧ verseTotal .Hebrew v0_135 = 3431 := ⟨rfl, rfl⟩

/-- Proverbs 5:20 (Pym 27, 1974). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Shin, .Gimel, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Zayin, .Resh, .He],
    [.Vav, .Tav, .Het, .Bet, .Qof],
    [.Het, .Qof],
    [.Nun, .Kaf, .Resh, .Yod, .He]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 27 ∧ verseTotal .Hebrew v0_136 = 1974 := ⟨rfl, rfl⟩

/-- Proverbs 5:21 (Pym 34, 1644). -/
def v0_137 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Het],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Gimel, .Lamed, .Tav, .Yod, .Vav],
    [.Mem, .Pe, .Lamed, .Samekh]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 34 ∧ verseTotal .Hebrew v0_137 = 1644 := ⟨rfl, rfl⟩

/-- Proverbs 5:22 (Pym 35, 2602). -/
def v0_138 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Vav, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Yod, .Lamed, .Kaf, .Dalet, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Shin, .Ayin],
    [.Vav, .Bet, .Het, .Bet, .Lamed, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Yod, .Tav, .Mem, .KafFinal]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 35 ∧ verseTotal .Hebrew v0_138 = 2602 := ⟨rfl, rfl⟩

/-- Proverbs 5:23 (Pym 28, 1808). -/
def v0_139 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Bet, .Resh, .Bet],
    [.Alef, .Vav, .Lamed, .Tav, .Vav],
    [.Yod, .Shin, .Gimel, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 28 ∧ verseTotal .Hebrew v0_139 = 1808 := ⟨rfl, rfl⟩

/-- Proverbs 6:1 (Pym 24, 2432). -/
def v0_140 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Resh, .Bet, .Tav],
    [.Lamed, .Resh, .Ayin, .KafFinal],
    [.Tav, .Qof, .Ayin, .Tav],
    [.Lamed, .Zayin, .Resh],
    [.Kaf, .Pe, .Yod, .KafFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 24 ∧ verseTotal .Hebrew v0_140 = 2432 := ⟨rfl, rfl⟩

/-- Proverbs 6:2 (Pym 26, 2086). -/
def v0_141 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Qof, .Shin, .Tav],
    [.Bet, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod, .KafFinal],
    [.Nun, .Lamed, .Kaf, .Dalet, .Tav],
    [.Bet, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 26 ∧ verseTotal .Hebrew v0_141 = 2086 := ⟨rfl, rfl⟩

/-- Proverbs 6:3 (Pym 44, 3247). -/
def v0_142 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Pe, .Vav, .Alef],
    [.Bet, .Nun, .Yod],
    [.Vav, .He, .Nun, .Tsadi, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Tav],
    [.Bet, .Kaf, .PeFinal],
    [.Resh, .Ayin, .KafFinal],
    [.Lamed, .KafFinal],
    [.He, .Tav, .Resh, .Pe, .Samekh],
    [.Vav, .Resh, .He, .Bet],
    [.Resh, .Ayin, .Yod, .KafFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 44 ∧ verseTotal .Hebrew v0_142 = 3247 := ⟨rfl, rfl⟩

/-- Proverbs 6:4 (Pym 27, 2293). -/
def v0_143 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Shin, .Nun, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Tav, .Nun, .Vav, .Mem, .He],
    [.Lamed, .Ayin, .Pe, .Ayin, .Pe, .Yod, .KafFinal]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 27 ∧ verseTotal .Hebrew v0_143 = 2293 := ⟨rfl, rfl⟩

/-- Proverbs 6:5 (Pym 24, 1223). -/
def v0_144 : VerseOf .Hebrew := [
    [.He, .Nun, .Tsadi, .Lamed],
    [.Kaf, .Tsadi, .Bet, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Vav, .Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Mem, .Yod, .Dalet],
    [.Yod, .Qof, .Vav, .Shin]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 24 ∧ verseTotal .Hebrew v0_144 = 1223 := ⟨rfl, rfl⟩

/-- Proverbs 6:6 (Pym 23, 915). -/
def v0_145 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Mem, .Lamed, .He],
    [.Ayin, .Tsadi, .Lamed],
    [.Resh, .Alef, .He],
    [.Dalet, .Resh, .Kaf, .Yod, .He],
    [.Vav, .Het, .Kaf, .MemFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 23 ∧ verseTotal .Hebrew v0_145 = 915 := ⟨rfl, rfl⟩

/-- Proverbs 6:7 (Pym 19, 1732). -/
def v0_146 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Qof, .Tsadi, .Yod, .NunFinal],
    [.Shin, .Tet, .Resh],
    [.Vav, .Mem, .Shin, .Lamed]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 19 ∧ verseTotal .Hebrew v0_146 = 1732 := ⟨rfl, rfl⟩

/-- Proverbs 6:8 (Pym 26, 1472). -/
def v0_147 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Yod, .NunFinal],
    [.Bet, .Qof, .Yod, .TsadiFinal],
    [.Lamed, .Het, .Mem, .He],
    [.Alef, .Gimel, .Resh, .He],
    [.Bet, .Qof, .Tsadi, .Yod, .Resh],
    [.Mem, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 26 ∧ verseTotal .Hebrew v0_147 = 1472 := ⟨rfl, rfl⟩

/-- Proverbs 6:9 (Pym 24, 3242). -/
def v0_148 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Ayin, .Tsadi, .Lamed],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Mem, .Tav, .Yod],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Mem, .Shin, .Nun, .Tav, .KafFinal]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 24 ∧ verseTotal .Hebrew v0_148 = 3242 := ⟨rfl, rfl⟩

/-- Proverbs 6:10 (Pym 30, 2541). -/
def v0_149 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Tet],
    [.Shin, .Nun, .Vav, .Tav],
    [.Mem, .Ayin, .Tet],
    [.Tav, .Nun, .Vav, .Mem, .Vav, .Tav],
    [.Mem, .Ayin, .Tet],
    [.Het, .Bet, .Qof],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Bet]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 30 ∧ verseTotal .Hebrew v0_149 = 2541 := ⟨rfl, rfl⟩

/-- Proverbs 6:11 (Pym 25, 1403). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Kaf, .Mem, .He, .Lamed, .KafFinal],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Vav, .Mem, .Het, .Samekh, .Resh, .KafFinal],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Mem, .Gimel, .NunFinal]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 25 ∧ verseTotal .Hebrew v0_150 = 1403 := ⟨rfl, rfl⟩

/-- Proverbs 6:12 (Pym 25, 1577). -/
def v0_151 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav, .NunFinal],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Qof, .Shin, .Vav, .Tav],
    [.Pe, .He]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 25 ∧ verseTotal .Hebrew v0_151 = 1577 := ⟨rfl, rfl⟩

/-- Proverbs 6:13 (Pym 27, 1695). -/
def v0_152 : VerseOf .Hebrew := [
    [.Qof, .Resh, .TsadiFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Vav],
    [.Mem, .Lamed, .Lamed],
    [.Bet, .Resh, .Gimel, .Lamed, .Vav],
    [.Mem, .Resh, .He],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Tav, .Yod, .Vav]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 27 ∧ verseTotal .Hebrew v0_152 = 1695 := ⟨rfl, rfl⟩

/-- Proverbs 6:14 (Pym 29, 2743). -/
def v0_153 : VerseOf .Hebrew := [
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Het, .Resh, .Shin],
    [.Resh, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Mem, .Dalet, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Lamed, .Het]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 29 ∧ verseTotal .Hebrew v0_153 = 2743 := ⟨rfl, rfl⟩

/-- Proverbs 6:15 (Pym 31, 2181). -/
def v0_154 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Yod, .Dalet, .Vav],
    [.Pe, .Tav, .Ayin],
    [.Yod, .Shin, .Bet, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Pe, .Alef]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 31 ∧ verseTotal .Hebrew v0_154 = 2181 := ⟨rfl, rfl⟩

/-- Proverbs 6:16 (Pym 26, 2735). -/
def v0_155 : VerseOf .Hebrew := [
    [.Shin, .Shin],
    [.He, .Nun, .He],
    [.Shin, .Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 26 ∧ verseTotal .Hebrew v0_155 = 2735 := ⟨rfl, rfl⟩

/-- Proverbs 6:17 (Pym 31, 2892). -/
def v0_156 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Resh, .Mem, .Vav, .Tav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Shin, .Qof, .Resh],
    [.Vav, .Yod, .Dalet, .Yod, .MemFinal],
    [.Shin, .Pe, .Kaf, .Vav, .Tav],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 31 ∧ verseTotal .Hebrew v0_156 = 2892 := ⟨rfl, rfl⟩

/-- Proverbs 6:18 (Pym 33, 2958). -/
def v0_157 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Het, .Resh, .Shin],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Mem, .Mem, .He, .Resh, .Vav, .Tav],
    [.Lamed, .Resh, .Vav, .TsadiFinal],
    [.Lamed, .Resh, .Ayin, .He]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 33 ∧ verseTotal .Hebrew v0_157 = 2958 := ⟨rfl, rfl⟩

/-- Proverbs 6:19 (Pym 31, 1510). -/
def v0_158 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Yod, .Het],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Resh],
    [.Vav, .Mem, .Shin, .Lamed, .Het],
    [.Mem, .Dalet, .Nun, .Yod, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Het, .Yod, .MemFinal]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 31 ∧ verseTotal .Hebrew v0_158 = 1510 := ⟨rfl, rfl⟩

/-- Proverbs 6:20 (Pym 27, 2784). -/
def v0_159 : VerseOf .Hebrew := [
    [.Nun, .Tsadi, .Resh],
    [.Bet, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tet, .Shin],
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Mem, .KafFinal]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 27 ∧ verseTotal .Hebrew v0_159 = 2784 := ⟨rfl, rfl⟩

/-- Proverbs 6:21 (Pym 25, 2336). -/
def v0_160 : VerseOf .Hebrew := [
    [.Qof, .Shin, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Ayin, .Nun, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Resh, .Gimel, .Resh, .Tav, .KafFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 25 ∧ verseTotal .Hebrew v0_160 = 2336 := ⟨rfl, rfl⟩

/-- Proverbs 6:22 (Pym 42, 4151). -/
def v0_161 : VerseOf .Hebrew := [
    [.Bet, .He, .Tav, .He, .Lamed, .Kaf, .KafFinal],
    [.Tav, .Nun, .Het, .He],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Shin, .Kaf, .Bet, .KafFinal],
    [.Tav, .Shin, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Qof, .Yod, .Tsadi, .Vav, .Tav],
    [.He, .Yod, .Alef],
    [.Tav, .Shin, .Yod, .Het, .KafFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 42 ∧ verseTotal .Hebrew v0_161 = 4151 := ⟨rfl, rfl⟩

/-- Proverbs 6:23 (Pym 34, 2689). -/
def v0_162 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Resh],
    [.Mem, .Tsadi, .Vav, .He],
    [.Vav, .Tav, .Vav, .Resh, .He],
    [.Alef, .Vav, .Resh],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Tav, .Vav, .Kaf, .Het, .Vav, .Tav],
    [.Mem, .Vav, .Samekh, .Resh]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 34 ∧ verseTotal .Hebrew v0_162 = 2689 := ⟨rfl, rfl⟩

/-- Proverbs 6:24 (Pym 25, 2850). -/
def v0_163 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Resh, .KafFinal],
    [.Mem, .Alef, .Shin, .Tav],
    [.Resh, .Ayin],
    [.Mem, .Het, .Lamed, .Qof, .Tav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Nun, .Kaf, .Resh, .Yod, .He]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 25 ∧ verseTotal .Hebrew v0_163 = 2850 := ⟨rfl, rfl⟩

/-- Proverbs 6:25 (Pym 29, 1526). -/
def v0_164 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Het, .Mem, .Dalet],
    [.Yod, .Pe, .Yod, .He],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Qof, .Het, .KafFinal],
    [.Bet, .Ayin, .Pe, .Ayin, .Pe, .Yod, .He]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 29 ∧ verseTotal .Hebrew v0_164 = 1526 := ⟨rfl, rfl⟩

/-- Proverbs 6:26 (Pym 38, 3135). -/
def v0_165 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.Ayin, .Dalet],
    [.Kaf, .Kaf, .Resh],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Shin, .Tav],
    [.Alef, .Yod, .Shin],
    [.Nun, .Pe, .Shin],
    [.Yod, .Qof, .Resh, .He],
    [.Tav, .Tsadi, .Vav, .Dalet]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 38 ∧ verseTotal .Hebrew v0_165 = 3135 := ⟨rfl, rfl⟩

/-- Proverbs 6:27 (Pym 29, 2263). -/
def v0_166 : VerseOf .Hebrew := [
    [.He, .Yod, .Het, .Tav, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin],
    [.Bet, .Het, .Yod, .Qof, .Vav],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Resh, .Pe, .Nun, .He]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 29 ∧ verseTotal .Hebrew v0_166 = 2263 := ⟨rfl, rfl⟩

/-- Proverbs 6:28 (Pym 31, 1390). -/
def v0_167 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .He, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Het, .Lamed, .Yod, .MemFinal],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Vav, .Yod, .Nun, .He]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 31 ∧ verseTotal .Hebrew v0_167 = 1390 := ⟨rfl, rfl⟩

/-- Proverbs 6:29 (Pym 28, 1472). -/
def v0_168 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.He, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .He]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 28 ∧ verseTotal .Hebrew v0_168 = 1472 := ⟨rfl, rfl⟩

/-- Proverbs 6:30 (Pym 32, 1097). -/
def v0_169 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Zayin, .Vav],
    [.Lamed, .Gimel, .Nun, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Nun, .Vav, .Bet],
    [.Lamed, .Mem, .Lamed, .Alef],
    [.Nun, .Pe, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Ayin, .Bet]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 32 ∧ verseTotal .Hebrew v0_169 = 1097 := ⟨rfl, rfl⟩

/-- Proverbs 6:31 (Pym 29, 2779). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Mem, .Tsadi, .Alef],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.Yod, .Tav, .NunFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 29 ∧ verseTotal .Hebrew v0_170 = 2779 := ⟨rfl, rfl⟩

/-- Proverbs 6:32 (Pym 28, 2378). -/
def v0_171 : VerseOf .Hebrew := [
    [.Nun, .Alef, .PeFinal],
    [.Alef, .Shin, .He],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet],
    [.Mem, .Shin, .Het, .Yod, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Ayin, .Shin, .Nun, .He]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 28 ∧ verseTotal .Hebrew v0_171 = 2378 := ⟨rfl, rfl⟩

/-- Proverbs 6:33 (Pym 24, 1640). -/
def v0_172 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Ayin],
    [.Vav, .Qof, .Lamed, .Vav, .NunFinal],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Vav, .Het, .Resh, .Pe, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Het, .He]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 24 ∧ verseTotal .Hebrew v0_172 = 1640 := ⟨rfl, rfl⟩

/-- Proverbs 6:34 (Pym 27, 1218). -/
def v0_173 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Nun, .Alef, .He],
    [.Het, .Mem, .Tav],
    [.Gimel, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Mem, .Vav, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Nun, .Qof, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 27 ∧ verseTotal .Hebrew v0_173 = 1218 := ⟨rfl, rfl⟩

/-- Proverbs 6:35 (Pym 29, 1836). -/
def v0_174 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Kaf, .Pe, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Bet, .He],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Bet, .He],
    [.Shin, .Het, .Dalet]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 29 ∧ verseTotal .Hebrew v0_174 = 1836 := ⟨rfl, rfl⟩

/-- Proverbs 7:1 (Pym 23, 2446). -/
def v0_175 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Resh],
    [.Alef, .Mem, .Resh, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Tav, .Tsadi, .Pe, .NunFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 23 ∧ verseTotal .Hebrew v0_175 = 2446 := ⟨rfl, rfl⟩

/-- Proverbs 7:2 (Pym 29, 2684). -/
def v0_176 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Het, .Yod, .He],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .Yod],
    [.Kaf, .Alef, .Yod, .Shin, .Vav, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 29 ∧ verseTotal .Hebrew v0_176 = 2684 := ⟨rfl, rfl⟩

/-- Proverbs 7:3 (Pym 25, 1991). -/
def v0_177 : VerseOf .Hebrew := [
    [.Qof, .Shin, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Tsadi, .Bet, .Ayin, .Tav, .Yod, .KafFinal],
    [.Kaf, .Tav, .Bet, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Vav, .Het],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 25 ∧ verseTotal .Hebrew v0_177 = 1991 := ⟨rfl, rfl⟩

/-- Proverbs 7:4 (Pym 27, 2082). -/
def v0_178 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Lamed, .Het, .Kaf, .Mem, .He],
    [.Alef, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Vav, .Mem, .Dalet, .Ayin],
    [.Lamed, .Bet, .Yod, .Nun, .He],
    [.Tav, .Qof, .Resh, .Alef]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 27 ∧ verseTotal .Hebrew v0_178 = 2082 := ⟨rfl, rfl⟩

/-- Proverbs 7:5 (Pym 29, 1887). -/
def v0_179 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Resh, .KafFinal],
    [.Mem, .Alef, .Shin, .He],
    [.Zayin, .Resh, .He],
    [.Mem, .Nun, .Kaf, .Resh, .Yod, .He],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.He, .Het, .Lamed, .Yod, .Qof, .He]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 29 ∧ verseTotal .Hebrew v0_179 = 1887 := ⟨rfl, rfl⟩

/-- Proverbs 7:6 (Pym 25, 1927). -/
def v0_180 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Het, .Lamed, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav, .Yod],
    [.Bet, .Ayin, .Dalet],
    [.Alef, .Shin, .Nun, .Bet, .Yod],
    [.Nun, .Shin, .Qof, .Pe, .Tav, .Yod]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 25 ∧ verseTotal .Hebrew v0_180 = 1927 := ⟨rfl, rfl⟩

/-- Proverbs 7:7 (Pym 28, 1533). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Bet, .Pe, .Tav, .Alef, .Yod, .MemFinal],
    [.Alef, .Bet, .Yod, .Nun, .He],
    [.Bet, .Bet, .Nun, .Yod, .MemFinal],
    [.Nun, .Ayin, .Resh],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 28 ∧ verseTotal .Hebrew v0_181 = 1533 := ⟨rfl, rfl⟩

/-- Proverbs 7:8 (Pym 25, 1757). -/
def v0_182 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh],
    [.Bet, .Shin, .Vav, .Qof],
    [.Alef, .Tsadi, .Lamed],
    [.Pe, .Nun, .He],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav, .He],
    [.Yod, .Tsadi, .Ayin, .Dalet]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 25 ∧ verseTotal .Hebrew v0_182 = 1757 := ⟨rfl, rfl⟩

/-- Proverbs 7:9 (Pym 26, 1328). -/
def v0_183 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Shin, .PeFinal],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Alef, .Yod, .Shin, .Vav, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Pe, .Lamed, .He]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 26 ∧ verseTotal .Hebrew v0_183 = 1328 := ⟨rfl, rfl⟩

/-- Proverbs 7:10 (Pym 27, 2665). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Shin, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Shin, .Yod, .Tav],
    [.Zayin, .Vav, .Nun, .He],
    [.Vav, .Nun, .Tsadi, .Resh, .Tav],
    [.Lamed, .Bet]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 27 ∧ verseTotal .Hebrew v0_184 = 2665 := ⟨rfl, rfl⟩

/-- Proverbs 7:11 (Pym 29, 2026). -/
def v0_185 : VerseOf .Hebrew := [
    [.He, .Mem, .Yod, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Samekh, .Resh, .Resh, .Tav],
    [.Bet, .Bet, .Yod, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .He]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 29 ∧ verseTotal .Hebrew v0_185 = 2026 := ⟨rfl, rfl⟩

/-- Proverbs 7:12 (Pym 29, 2019). -/
def v0_186 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .MemFinal],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Pe, .Ayin, .MemFinal],
    [.Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Tsadi, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .He],
    [.Tav, .Alef, .Resh, .Bet]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 29 ∧ verseTotal .Hebrew v0_186 = 2019 := ⟨rfl, rfl⟩

/-- Proverbs 7:13 (Pym 31, 1561). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof, .He],
    [.Bet, .Vav],
    [.Vav, .Nun, .Shin, .Qof, .He],
    [.Lamed, .Vav],
    [.He, .Ayin, .Zayin, .He],
    [.Pe, .Nun, .Yod, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 31 ∧ verseTotal .Hebrew v0_187 = 1561 := ⟨rfl, rfl⟩

/-- Proverbs 7:14 (Pym 25, 1662). -/
def v0_188 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Nun, .Dalet, .Resh, .Yod]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 25 ∧ verseTotal .Hebrew v0_188 = 1662 := ⟨rfl, rfl⟩

/-- Proverbs 7:15 (Pym 29, 2288). -/
def v0_189 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .KafFinal],
    [.Lamed, .Shin, .Het, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Tsadi, .Alef, .KafFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 29 ∧ verseTotal .Hebrew v0_189 = 2288 := ⟨rfl, rfl⟩

/-- Proverbs 7:16 (Pym 29, 2363). -/
def v0_190 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Bet, .Dalet, .Yod, .MemFinal],
    [.Resh, .Bet, .Dalet, .Tav, .Yod],
    [.Ayin, .Resh, .Shin, .Yod],
    [.Het, .Tet, .Bet, .Vav, .Tav],
    [.Alef, .Tet, .Vav, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 29 ∧ verseTotal .Hebrew v0_190 = 2363 := ⟨rfl, rfl⟩

/-- Proverbs 7:17 (Pym 22, 1490). -/
def v0_191 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Tav, .Yod],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Mem, .Resh],
    [.Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Vav, .Qof, .Nun, .Mem, .Vav, .NunFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 22 ∧ verseTotal .Hebrew v0_191 = 1490 := ⟨rfl, rfl⟩

/-- Proverbs 7:18 (Pym 29, 1430). -/
def v0_192 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .He],
    [.Nun, .Resh, .Vav, .He],
    [.Dalet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Nun, .Tav, .Ayin, .Lamed, .Samekh, .He],
    [.Bet, .Alef, .He, .Bet, .Yod, .MemFinal]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 29 ∧ verseTotal .Hebrew v0_192 = 1430 := ⟨rfl, rfl⟩

/-- Proverbs 7:19 (Pym 26, 1462). -/
def v0_193 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 26 ∧ verseTotal .Hebrew v0_193 = 1462 := ⟨rfl, rfl⟩

/-- Proverbs 7:20 (Pym 30, 1424). -/
def v0_194 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Vav, .Resh],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Qof, .Het],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Samekh, .Alef],
    [.Yod, .Bet, .Alef],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 30 ∧ verseTotal .Hebrew v0_194 = 1424 := ⟨rfl, rfl⟩

/-- Proverbs 7:21 (Pym 26, 2180). -/
def v0_195 : VerseOf .Hebrew := [
    [.He, .Tet, .Tav, .Vav],
    [.Bet, .Resh, .Bet],
    [.Lamed, .Qof, .Het, .He],
    [.Bet, .Het, .Lamed, .Qof],
    [.Shin, .Pe, .Tav, .Yod, .He],
    [.Tav, .Dalet, .Yod, .Het, .Nun, .Vav]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 26 ∧ verseTotal .Hebrew v0_195 = 2180 := ⟨rfl, rfl⟩

/-- Proverbs 7:22 (Pym 41, 1961). -/
def v0_196 : VerseOf .Hebrew := [
    [.He, .Vav, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Kaf, .Shin, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Tet, .Bet, .Het],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Kaf, .Ayin, .Kaf, .Samekh],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Vav, .Yod, .Lamed]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 41 ∧ verseTotal .Hebrew v0_196 = 1961 := ⟨rfl, rfl⟩

/-- Proverbs 7:23 (Pym 40, 1693). -/
def v0_197 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Yod, .Pe, .Lamed, .Het],
    [.Het, .TsadiFinal],
    [.Kaf, .Bet, .Dalet, .Vav],
    [.Kaf, .Mem, .He, .Resh],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Het],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 40 ∧ verseTotal .Hebrew v0_197 = 1693 := ⟨rfl, rfl⟩

/-- Proverbs 7:24 (Pym 28, 1839). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 28 ∧ verseTotal .Hebrew v0_198 = 1839 := ⟨rfl, rfl⟩

/-- Proverbs 7:25 (Pym 29, 2458). -/
def v0_199 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Shin, .Tet],
    [.Alef, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .He],
    [.Lamed, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Ayin],
    [.Bet, .Nun, .Tav, .Yod, .Bet, .Vav, .Tav, .Yod, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 29 ∧ verseTotal .Hebrew v0_199 = 2458 := ⟨rfl, rfl⟩

/-- Proverbs 7:26 (Pym 29, 1059). -/
def v0_200 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.He, .Pe, .Yod, .Lamed, .He],
    [.Vav, .Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Resh, .Gimel, .Yod, .He]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 29 ∧ verseTotal .Hebrew v0_200 = 1059 := ⟨rfl, rfl⟩

/-- Proverbs 7:27 (Pym 26, 2307). -/
def v0_201 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Yod, .Tav, .He],
    [.Yod, .Resh, .Dalet, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Het, .Dalet, .Resh, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 26 ∧ verseTotal .Hebrew v0_201 = 2307 := ⟨rfl, rfl⟩

/-- Proverbs 8:1 (Pym 24, 2270). -/
def v0_202 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Het, .Kaf, .Mem, .He],
    [.Tav, .Qof, .Resh, .Alef],
    [.Vav, .Tav, .Bet, .Vav, .Nun, .He],
    [.Tav, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .He]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 24 ∧ verseTotal .Hebrew v0_202 = 2270 := ⟨rfl, rfl⟩

/-- Proverbs 8:2 (Pym 29, 2600). -/
def v0_203 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Alef, .Shin],
    [.Mem, .Resh, .Vav, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav],
    [.Nun, .Tsadi, .Bet, .He]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 29 ∧ verseTotal .Hebrew v0_203 = 2600 := ⟨rfl, rfl⟩

/-- Proverbs 8:3 (Pym 27, 2726). -/
def v0_204 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Qof, .Resh, .Tav],
    [.Mem, .Bet, .Vav, .Alef],
    [.Pe, .Tav, .Het, .Yod, .MemFinal],
    [.Tav, .Resh, .Nun, .He]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 27 ∧ verseTotal .Hebrew v0_204 = 2726 := ⟨rfl, rfl⟩

/-- Proverbs 8:4 (Pym 27, 1054). -/
def v0_205 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Qof, .Resh, .Alef],
    [.Vav, .Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 27 ∧ verseTotal .Hebrew v0_205 = 1054 := ⟨rfl, rfl⟩

/-- Proverbs 8:5 (Pym 28, 1200). -/
def v0_206 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Nun, .Vav],
    [.Pe, .Tav, .Alef, .Yod, .MemFinal],
    [.Ayin, .Resh, .Mem, .He],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Nun, .Vav],
    [.Lamed, .Bet]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 28 ∧ verseTotal .Hebrew v0_206 = 1200 := ⟨rfl, rfl⟩

/-- Proverbs 8:6 (Pym 31, 2694). -/
def v0_207 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Yod, .Dalet, .Yod, .MemFinal],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Vav, .Mem, .Pe, .Tav, .Het],
    [.Shin, .Pe, .Tav, .Yod],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 31 ∧ verseTotal .Hebrew v0_207 = 2694 := ⟨rfl, rfl⟩

/-- Proverbs 8:7 (Pym 25, 2776). -/
def v0_208 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Tav],
    [.Yod, .He, .Gimel, .He],
    [.Het, .Kaf, .Yod],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Shin, .Pe, .Tav, .Yod],
    [.Resh, .Shin, .Ayin]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 25 ∧ verseTotal .Hebrew v0_208 = 2776 := ⟨rfl, rfl⟩

/-- Proverbs 8:8 (Pym 26, 1731). -/
def v0_209 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Kaf, .Lamed],
    [.Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Nun, .Pe, .Tav, .Lamed],
    [.Vav, .Ayin, .Qof, .Shin]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 26 ∧ verseTotal .Hebrew v0_209 = 1731 := ⟨rfl, rfl⟩

/-- Proverbs 8:9 (Pym 27, 1561). -/
def v0_210 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.Nun, .Kaf, .Het, .Yod, .MemFinal],
    [.Lamed, .Mem, .Bet, .Yod, .NunFinal],
    [.Vav, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tsadi, .Alef, .Yod],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 27 ∧ verseTotal .Hebrew v0_210 = 1561 := ⟨rfl, rfl⟩

/-- Proverbs 8:10 (Pym 27, 1711). -/
def v0_211 : VerseOf .Hebrew := [
    [.Qof, .Het, .Vav],
    [.Mem, .Vav, .Samekh, .Resh, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Mem, .Het, .Resh, .Vav, .TsadiFinal],
    [.Nun, .Bet, .Het, .Resh]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 27 ∧ verseTotal .Hebrew v0_211 = 1711 := ⟨rfl, rfl⟩

/-- Proverbs 8:11 (Pym 33, 1049). -/
def v0_212 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Vav],
    [.Bet, .He]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 33 ∧ verseTotal .Hebrew v0_212 = 1049 := ⟨rfl, rfl⟩

/-- Proverbs 8:12 (Pym 29, 2334). -/
def v0_213 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Het, .Kaf, .Mem, .He],
    [.Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Ayin, .Resh, .Mem, .He],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Alef, .Mem, .Tsadi, .Alef]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 29 ∧ verseTotal .Hebrew v0_213 = 2334 := ⟨rfl, rfl⟩

/-- Proverbs 8:13 (Pym 42, 4001). -/
def v0_214 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Nun, .Alef, .Tav],
    [.Resh, .Ayin],
    [.Gimel, .Alef, .He],
    [.Vav, .Gimel, .Alef, .Vav, .NunFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Resh, .Ayin],
    [.Vav, .Pe, .Yod],
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav],
    [.Shin, .Nun, .Alef, .Tav, .Yod]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 42 ∧ verseTotal .Hebrew v0_214 = 4001 := ⟨rfl, rfl⟩

/-- Proverbs 8:14 (Pym 25, 1316). -/
def v0_215 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Tav, .Vav, .Shin, .Yod, .He],
    [.Alef, .Nun, .Yod],
    [.Bet, .Yod, .Nun, .He],
    [.Lamed, .Yod],
    [.Gimel, .Bet, .Vav, .Resh, .He]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 25 ∧ verseTotal .Hebrew v0_215 = 1316 := ⟨rfl, rfl⟩

/-- Proverbs 8:15 (Pym 27, 995). -/
def v0_216 : VerseOf .Hebrew := [
    [.Bet, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Yod, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Resh, .Vav, .Zayin, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Qof, .Qof, .Vav],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 27 ∧ verseTotal .Hebrew v0_216 = 995 := ⟨rfl, rfl⟩

/-- Proverbs 8:16 (Pym 26, 1843). -/
def v0_217 : VerseOf .Hebrew := [
    [.Bet, .Yod],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh, .Vav],
    [.Vav, .Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Pe, .Tet, .Yod],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 26 ∧ verseTotal .Hebrew v0_217 = 1843 := ⟨rfl, rfl⟩

/-- Proverbs 8:17 (Pym 24, 907). -/
def v0_218 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .He, .Bet, .Yod, .He],
    [.Alef, .He, .Bet],
    [.Vav, .Mem, .Shin, .Het, .Resh, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef, .Nun, .Nun, .Yod]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 24 ∧ verseTotal .Hebrew v0_218 = 907 := ⟨rfl, rfl⟩

/-- Proverbs 8:18 (Pym 22, 1855). -/
def v0_219 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Tav, .Yod],
    [.He, .Vav, .NunFinal],
    [.Ayin, .Tav, .Qof],
    [.Vav, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 22 ∧ verseTotal .Hebrew v0_219 = 1855 := ⟨rfl, rfl⟩

/-- Proverbs 8:19 (Pym 31, 2079). -/
def v0_220 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Pe, .Resh, .Yod, .Yod],
    [.Mem, .Het, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Mem, .Pe, .Zayin],
    [.Vav, .Tav, .Bet, .Vav, .Alef, .Tav, .Yod],
    [.Mem, .Kaf, .Samekh, .PeFinal],
    [.Nun, .Bet, .Het, .Resh]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 31 ∧ verseTotal .Hebrew v0_220 = 2079 := ⟨rfl, rfl⟩

/-- Proverbs 8:20 (Pym 26, 2191). -/
def v0_221 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh, .Het],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Alef, .He, .Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 26 ∧ verseTotal .Hebrew v0_221 = 2191 := ⟨rfl, rfl⟩

/-- Proverbs 8:21 (Pym 24, 1285). -/
def v0_222 : VerseOf .Hebrew := [
    [.Lamed, .He, .Nun, .Het, .Yod, .Lamed],
    [.Alef, .He, .Bet, .Yod],
    [.Yod, .Shin],
    [.Vav, .Alef, .Tsadi, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Mem, .Lamed, .Alef]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 24 ∧ verseTotal .Hebrew v0_222 = 1285 := ⟨rfl, rfl⟩

/-- Proverbs 8:22 (Pym 29, 1805). -/
def v0_223 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Qof, .Nun, .Nun, .Yod],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Pe, .Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Alef, .Zayin]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 29 ∧ verseTotal .Hebrew v0_223 = 1805 := ⟨rfl, rfl⟩

/-- Proverbs 8:23 (Pym 22, 1752). -/
def v0_224 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Nun, .Samekh, .Kaf, .Tav, .Yod],
    [.Mem, .Resh, .Alef, .Shin],
    [.Mem, .Qof, .Dalet, .Mem, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 22 ∧ verseTotal .Hebrew v0_224 = 1752 := ⟨rfl, rfl⟩

/-- Proverbs 8:24 (Pym 33, 2213). -/
def v0_225 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Tav, .He, .Mem, .Vav, .Tav],
    [.Het, .Vav, .Lamed, .Lamed, .Tav, .Yod],
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Mem, .Ayin, .Yod, .Nun, .Vav, .Tav],
    [.Nun, .Kaf, .Bet, .Dalet, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 33 ∧ verseTotal .Hebrew v0_225 = 2213 := ⟨rfl, rfl⟩

/-- Proverbs 8:25 (Pym 28, 1733). -/
def v0_226 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.He, .Tet, .Bet, .Ayin, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Het, .Vav, .Lamed, .Lamed, .Tav, .Yod]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 28 ∧ verseTotal .Hebrew v0_226 = 1733 := ⟨rfl, rfl⟩

/-- Proverbs 8:26 (Pym 28, 2982). -/
def v0_227 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Vav, .Resh, .Alef, .Shin],
    [.Ayin, .Pe, .Resh, .Vav, .Tav],
    [.Tav, .Bet, .Lamed]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 28 ∧ verseTotal .Hebrew v0_227 = 2982 := ⟨rfl, rfl⟩

/-- Proverbs 8:27 (Pym 32, 1714). -/
def v0_228 : VerseOf .Hebrew := [
    [.Bet, .He, .Kaf, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Bet, .Het, .Vav, .Qof, .Vav],
    [.Het, .Vav, .Gimel],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tav, .He, .Vav, .MemFinal]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 32 ∧ verseTotal .Hebrew v0_228 = 1714 := ⟨rfl, rfl⟩

/-- Proverbs 8:28 (Pym 28, 1856). -/
def v0_229 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Mem, .Tsadi, .Vav],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Bet, .Ayin, .Zayin, .Vav, .Zayin],
    [.Ayin, .Yod, .Nun, .Vav, .Tav],
    [.Tav, .He, .Vav, .MemFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 28 ∧ verseTotal .Hebrew v0_229 = 1856 := ⟨rfl, rfl⟩

/-- Proverbs 8:29 (Pym 38, 1592). -/
def v0_230 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Mem, .Vav],
    [.Lamed, .Yod, .MemFinal],
    [.Het, .Qof, .Vav],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Pe, .Yod, .Vav],
    [.Bet, .Het, .Vav, .Qof, .Vav],
    [.Mem, .Vav, .Samekh, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 38 ∧ verseTotal .Hebrew v0_230 = 1592 := ⟨rfl, rfl⟩

/-- Proverbs 8:30 (Pym 45, 2726). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod, .He],
    [.Alef, .Tsadi, .Lamed, .Vav],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Shin, .Ayin, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Shin, .Het, .Qof, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 45 ∧ verseTotal .Hebrew v0_231 = 2726 := ⟨rfl, rfl⟩

/-- Proverbs 8:31 (Pym 27, 2843). -/
def v0_232 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Het, .Qof, .Tav],
    [.Bet, .Tav, .Bet, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .Shin, .Ayin, .Shin, .Ayin, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 27 ∧ verseTotal .Hebrew v0_232 = 2843 := ⟨rfl, rfl⟩

/-- Proverbs 8:32 (Pym 28, 2346). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Resh, .Yod],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .Shin, .Mem, .Resh, .Vav]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 28 ∧ verseTotal .Hebrew v0_233 = 2346 := ⟨rfl, rfl⟩

/-- Proverbs 8:33 (Pym 21, 1595). -/
def v0_234 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Het, .Kaf, .Mem, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Pe, .Resh, .Ayin, .Vav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 21 ∧ verseTotal .Hebrew v0_234 = 1595 := ⟨rfl, rfl⟩

/-- Proverbs 8:34 (Pym 42, 4024). -/
def v0_235 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.Lamed, .Shin, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Dalet, .Lamed, .Tav, .Tav, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.Pe, .Tav, .Het, .Yod]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 42 ∧ verseTotal .Hebrew v0_235 = 4024 := ⟨rfl, rfl⟩

/-- Proverbs 8:35 (Pym 27, 988). -/
def v0_236 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef, .Yod],
    [.Mem, .Tsadi, .Alef, .Yod],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Yod, .He, .Vav, .He]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 27 ∧ verseTotal .Hebrew v0_236 = 988 := ⟨rfl, rfl⟩

/-- Proverbs 8:36 (Pym 26, 1489). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tet, .Alef, .Yod],
    [.Het, .Mem, .Samekh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Alef, .He, .Bet, .Vav],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 26 ∧ verseTotal .Hebrew v0_237 = 1489 := ⟨rfl, rfl⟩

/-- Proverbs 9:1 (Pym 27, 1965). -/
def v0_238 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Tav, .He],
    [.Bet, .Yod, .Tav, .He],
    [.Het, .Tsadi, .Bet, .He],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .He],
    [.Shin, .Bet, .Ayin, .He]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 27 ∧ verseTotal .Hebrew v0_238 = 1965 := ⟨rfl, rfl⟩

/-- Proverbs 9:2 (Pym 27, 1017). -/
def v0_239 : VerseOf .Hebrew := [
    [.Tet, .Bet, .Het, .He],
    [.Tet, .Bet, .Het, .He],
    [.Mem, .Samekh, .Kaf, .He],
    [.Yod, .Yod, .Nun, .He],
    [.Alef, .PeFinal],
    [.Ayin, .Resh, .Kaf, .He],
    [.Shin, .Lamed, .Het, .Nun, .He]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 27 ∧ verseTotal .Hebrew v0_239 = 1017 := ⟨rfl, rfl⟩

/-- Proverbs 9:3 (Pym 26, 2962). -/
def v0_240 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het, .He],
    [.Nun, .Ayin, .Resh, .Tav, .Yod, .He],
    [.Tav, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Gimel, .Pe, .Yod],
    [.Mem, .Resh, .Mem, .Yod],
    [.Qof, .Resh, .Tav]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 26 ∧ verseTotal .Hebrew v0_240 = 2962 := ⟨rfl, rfl⟩

/-- Proverbs 9:4 (Pym 22, 1452). -/
def v0_241 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Pe, .Tav, .Yod],
    [.Yod, .Samekh, .Resh],
    [.He, .Nun, .He],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet],
    [.Alef, .Mem, .Resh, .He],
    [.Lamed, .Vav]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 22 ∧ verseTotal .Hebrew v0_241 = 1452 := ⟨rfl, rfl⟩

/-- Proverbs 9:5 (Pym 25, 1544). -/
def v0_242 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Lamed, .Het, .Mem, .Vav],
    [.Bet, .Lamed, .Het, .Mem, .Yod],
    [.Vav, .Shin, .Tav, .Vav],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Mem, .Samekh, .Kaf, .Tav, .Yod]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 25 ∧ verseTotal .Hebrew v0_242 = 1544 := ⟨rfl, rfl⟩

/-- Proverbs 9:6 (Pym 26, 1452). -/
def v0_243 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Pe, .Tav, .Alef, .Yod, .MemFinal],
    [.Vav, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Shin, .Resh, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 26 ∧ verseTotal .Hebrew v0_243 = 1452 := ⟨rfl, rfl⟩

/-- Proverbs 9:7 (Pym 28, 1532). -/
def v0_244 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Resh],
    [.Lamed, .TsadiFinal],
    [.Lamed, .Qof, .Het],
    [.Lamed, .Vav],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Mem, .Vav, .Kaf, .Yod, .Het],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Mem, .Vav, .Mem, .Vav]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 28 ∧ verseTotal .Hebrew v0_244 = 1532 := ⟨rfl, rfl⟩

/-- Proverbs 9:8 (Pym 29, 1277). -/
def v0_245 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Vav, .Kaf, .Het],
    [.Lamed, .TsadiFinal],
    [.Pe, .NunFinal],
    [.Yod, .Shin, .Nun, .Alef, .KafFinal],
    [.He, .Vav, .Kaf, .Het],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .He, .Bet, .KafFinal]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 29 ∧ verseTotal .Hebrew v0_245 = 1277 := ⟨rfl, rfl⟩

/-- Proverbs 9:9 (Pym 31, 1331). -/
def v0_246 : VerseOf .Hebrew := [
    [.Tav, .NunFinal],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Het, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.He, .Vav, .Dalet, .Ayin],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Qof, .Het]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 31 ∧ verseTotal .Hebrew v0_246 = 1331 := ⟨rfl, rfl⟩

/-- Proverbs 9:10 (Pym 29, 2549). -/
def v0_247 : VerseOf .Hebrew := [
    [.Tav, .Het, .Lamed, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 29 ∧ verseTotal .Hebrew v0_247 = 2549 := ⟨rfl, rfl⟩

/-- Proverbs 9:11 (Pym 29, 1392). -/
def v0_248 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Yod],
    [.Yod, .Resh, .Bet, .Vav],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Vav, .Yod, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .Nun, .Vav, .Tav],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 29 ∧ verseTotal .Hebrew v0_248 = 1392 := ⟨rfl, rfl⟩

/-- Proverbs 9:12 (Pym 23, 2310). -/
def v0_249 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Kaf, .Mem, .Tav],
    [.Het, .Kaf, .Mem, .Tav],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Tsadi, .Tav],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Tav, .Shin, .Alef]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 23 ∧ verseTotal .Hebrew v0_249 = 2310 := ⟨rfl, rfl⟩

/-- Proverbs 9:13 (Pym 27, 2355). -/
def v0_250 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed, .Vav, .Tav],
    [.He, .Mem, .Yod, .He],
    [.Pe, .Tav, .Yod, .Vav, .Tav],
    [.Vav, .Bet, .Lamed],
    [.Yod, .Dalet, .Ayin, .He],
    [.Mem, .He]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 27 ∧ verseTotal .Hebrew v0_250 = 2355 := ⟨rfl, rfl⟩

/-- Proverbs 9:14 (Pym 25, 2429). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .He],
    [.Lamed, .Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Resh, .Mem, .Yod],
    [.Qof, .Resh, .Tav]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 25 ∧ verseTotal .Hebrew v0_251 = 2429 := ⟨rfl, rfl⟩

/-- Proverbs 9:15 (Pym 25, 2127). -/
def v0_252 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .Ayin, .Bet, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 25 ∧ verseTotal .Hebrew v0_252 = 2127 := ⟨rfl, rfl⟩

/-- Proverbs 9:16 (Pym 24, 1464). -/
def v0_253 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Pe, .Tav, .Yod],
    [.Yod, .Samekh, .Resh],
    [.He, .Nun, .He],
    [.Vav, .Het, .Samekh, .Resh],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Lamed, .Vav]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 24 ∧ verseTotal .Hebrew v0_253 = 1464 := ⟨rfl, rfl⟩

/-- Proverbs 9:17 (Pym 27, 1721). -/
def v0_254 : VerseOf .Hebrew := [
    [.Mem, .Yod, .MemFinal],
    [.Gimel, .Nun, .Vav, .Bet, .Yod, .MemFinal],
    [.Yod, .Mem, .Tav, .Qof, .Vav],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Samekh, .Tav, .Resh, .Yod, .MemFinal],
    [.Yod, .Nun, .Ayin, .MemFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 27 ∧ verseTotal .Hebrew v0_254 = 1721 := ⟨rfl, rfl⟩

/-- Proverbs 9:18 (Pym 29, 1697). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Bet, .Ayin, .Mem, .Qof, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Qof, .Resh, .Alef, .Yod, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 29 ∧ verseTotal .Hebrew v0_255 = 1697 := ⟨rfl, rfl⟩

/-- Proverbs 10:1 (Pym 33, 2270). -/
def v0_256 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Lamed, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Alef, .Bet],
    [.Vav, .Bet, .NunFinal],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Tav, .Vav, .Gimel, .Tav],
    [.Alef, .Mem, .Vav]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 33 ∧ verseTotal .Hebrew v0_256 = 2270 := ⟨rfl, rfl⟩

/-- Proverbs 10:2 (Pym 30, 2657). -/
def v0_257 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed, .Vav],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Tav, .Tsadi, .Yod, .Lamed],
    [.Mem, .Mem, .Vav, .Tav]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 30 ∧ verseTotal .Hebrew v0_257 = 2657 := ⟨rfl, rfl⟩

/-- Proverbs 10:3 (Pym 31, 2119). -/
def v0_258 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Pe, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .He, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .He, .Dalet, .PeFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 31 ∧ verseTotal .Hebrew v0_258 = 2119 := ⟨rfl, rfl⟩

/-- Proverbs 10:4 (Pym 26, 2585). -/
def v0_259 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin],
    [.Ayin, .Shin, .He],
    [.Kaf, .PeFinal],
    [.Resh, .Mem, .Yod, .He],
    [.Vav, .Yod, .Dalet],
    [.Het, .Resh, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .Yod, .Resh]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 26 ∧ verseTotal .Hebrew v0_259 = 2585 := ⟨rfl, rfl⟩

/-- Proverbs 10:5 (Pym 29, 1958). -/
def v0_260 : VerseOf .Hebrew := [
    [.Alef, .Gimel, .Resh],
    [.Bet, .Qof, .Yod, .TsadiFinal],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Nun, .Resh, .Dalet, .MemFinal],
    [.Bet, .Qof, .Tsadi, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Bet, .Yod, .Shin]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 29 ∧ verseTotal .Hebrew v0_260 = 1958 := ⟨rfl, rfl⟩

/-- Proverbs 10:6 (Pym 28, 2282). -/
def v0_261 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Vav, .Tav],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Pe, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Kaf, .Samekh, .He],
    [.Het, .Mem, .Samekh]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 28 ∧ verseTotal .Hebrew v0_261 = 2282 := ⟨rfl, rfl⟩

/-- Proverbs 10:7 (Pym 24, 1966). -/
def v0_262 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Bet, .Resh, .Kaf, .He],
    [.Vav, .Shin, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Resh, .Qof, .Bet]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 24 ∧ verseTotal .Hebrew v0_262 = 1966 := ⟨rfl, rfl⟩

/-- Proverbs 10:8 (Pym 26, 1688). -/
def v0_263 : VerseOf .Hebrew := [
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Yod, .Qof, .Het],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Alef, .Vav, .Yod, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Yod, .Lamed, .Bet, .Tet]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 26 ∧ verseTotal .Hebrew v0_263 = 1688 := ⟨rfl, rfl⟩

/-- Proverbs 10:9 (Pym 27, 1428). -/
def v0_264 : VerseOf .Hebrew := [
    [.He, .Vav, .Lamed, .KafFinal],
    [.Bet, .Tav, .MemFinal],
    [.Yod, .Lamed, .KafFinal],
    [.Bet, .Tet, .Het],
    [.Vav, .Mem, .Ayin, .Qof, .Shin],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Yod, .Vav, .Dalet, .Ayin]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 27 ∧ verseTotal .Hebrew v0_264 = 1428 := ⟨rfl, rfl⟩

/-- Proverbs 10:10 (Pym 27, 2476). -/
def v0_265 : VerseOf .Hebrew := [
    [.Qof, .Resh, .TsadiFinal],
    [.Ayin, .Yod, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Tsadi, .Bet, .Tav],
    [.Vav, .Alef, .Vav, .Yod, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Yod, .Lamed, .Bet, .Tet]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 27 ∧ verseTotal .Hebrew v0_265 = 2476 := ⟨rfl, rfl⟩

/-- Proverbs 10:11 (Pym 29, 1627). -/
def v0_266 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Resh],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Pe, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Pe, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Kaf, .Samekh, .He],
    [.Het, .Mem, .Samekh]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 29 ∧ verseTotal .Hebrew v0_266 = 1627 := ⟨rfl, rfl⟩

/-- Proverbs 10:12 (Pym 32, 2530). -/
def v0_267 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .He],
    [.Tav, .Ayin, .Vav, .Resh, .Resh],
    [.Mem, .Dalet, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Kaf, .Samekh, .He],
    [.Alef, .He, .Bet, .He]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 32 ∧ verseTotal .Hebrew v0_267 = 2530 := ⟨rfl, rfl⟩

/-- Proverbs 10:13 (Pym 29, 2160). -/
def v0_268 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Pe, .Tav, .Yod],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Shin, .Bet, .Tet],
    [.Lamed, .Gimel, .Vav],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 29 ∧ verseTotal .Hebrew v0_268 = 2160 := ⟨rfl, rfl⟩

/-- Proverbs 10:14 (Pym 28, 1731). -/
def v0_269 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Pe, .Nun, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Pe, .Yod],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Mem, .Het, .Tav, .He],
    [.Qof, .Resh, .Bet, .He]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 28 ∧ verseTotal .Hebrew v0_269 = 1731 := ⟨rfl, rfl⟩

/-- Proverbs 10:15 (Pym 26, 2916). -/
def v0_270 : VerseOf .Hebrew := [
    [.He, .Vav, .NunFinal],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Qof, .Resh, .Yod, .Tav],
    [.Ayin, .Zayin, .Vav],
    [.Mem, .Het, .Tav, .Tav],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Resh, .Yod, .Shin, .MemFinal]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 26 ∧ verseTotal .Hebrew v0_270 = 2916 := ⟨rfl, rfl⟩

/-- Proverbs 10:16 (Pym 26, 2709). -/
def v0_271 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Het, .Yod, .Yod, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 26 ∧ verseTotal .Hebrew v0_271 = 2709 := ⟨rfl, rfl⟩

/-- Proverbs 10:17 (Pym 30, 2599). -/
def v0_272 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Het],
    [.Lamed, .Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Vav, .Mem, .Resh],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Ayin, .Vav, .Zayin, .Bet],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Mem, .Tav, .Ayin, .He]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 30 ∧ verseTotal .Hebrew v0_272 = 2599 := ⟨rfl, rfl⟩

/-- Proverbs 10:18 (Pym 30, 2157). -/
def v0_273 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Samekh, .He],
    [.Shin, .Nun, .Alef, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Shin, .Qof, .Resh],
    [.Vav, .Mem, .Vav, .Tsadi, .Alef],
    [.Dalet, .Bet, .He],
    [.He, .Vav, .Alef],
    [.Kaf, .Samekh, .Yod, .Lamed]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 30 ∧ verseTotal .Hebrew v0_273 = 2157 := ⟨rfl, rfl⟩

/-- Proverbs 10:19 (Pym 31, 2523). -/
def v0_274 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Dalet, .Lamed],
    [.Pe, .Shin, .Ayin],
    [.Vav, .Het, .Shin, .KafFinal],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 31 ∧ verseTotal .Hebrew v0_274 = 2523 := ⟨rfl, rfl⟩

/-- Proverbs 10:20 (Pym 26, 1801). -/
def v0_275 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .PeFinal],
    [.Nun, .Bet, .Het, .Resh],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Bet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Mem, .Ayin, .Tet]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 26 ∧ verseTotal .Hebrew v0_275 = 1801 := ⟨rfl, rfl⟩

/-- Proverbs 10:21 (Pym 34, 2399). -/
def v0_276 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tav, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Vav, .Yod, .Lamed, .Yod, .MemFinal],
    [.Bet, .Het, .Samekh, .Resh],
    [.Lamed, .Bet],
    [.Yod, .Mem, .Vav, .Tav, .Vav]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 34 ∧ verseTotal .Hebrew v0_276 = 2399 := ⟨rfl, rfl⟩

/-- Proverbs 10:22 (Pym 29, 2114). -/
def v0_277 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Tsadi, .Bet],
    [.Ayin, .Mem, .He]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 29 ∧ verseTotal .Hebrew v0_277 = 2114 := ⟨rfl, rfl⟩

/-- Proverbs 10:23 (Pym 31, 2295). -/
def v0_278 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Het, .Vav, .Qof],
    [.Lamed, .Kaf, .Samekh, .Yod, .Lamed],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Zayin, .Mem, .He],
    [.Vav, .Het, .Kaf, .Mem, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 31 ∧ verseTotal .Hebrew v0_278 = 2295 := ⟨rfl, rfl⟩

/-- Proverbs 10:24 (Pym 31, 3227). -/
def v0_279 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Vav, .Resh, .Tav],
    [.Resh, .Shin, .Ayin],
    [.He, .Yod, .Alef],
    [.Tav, .Bet, .Vav, .Alef, .Nun, .Vav],
    [.Vav, .Tav, .Alef, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 31 ∧ verseTotal .Hebrew v0_279 = 3227 := ⟨rfl, rfl⟩

/-- Proverbs 10:25 (Pym 29, 1522). -/
def v0_280 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .Bet, .Vav, .Resh],
    [.Samekh, .Vav, .Pe, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 29 ∧ verseTotal .Hebrew v0_280 = 1522 := ⟨rfl, rfl⟩

/-- Proverbs 10:26 (Pym 32, 1893). -/
def v0_281 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Mem, .TsadiFinal],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Shin, .NunFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.He, .Ayin, .Tsadi, .Lamed],
    [.Lamed, .Shin, .Lamed, .Het, .Yod, .Vav]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 32 ∧ verseTotal .Hebrew v0_281 = 1893 := ⟨rfl, rfl⟩

/-- Proverbs 10:27 (Pym 33, 3520). -/
def v0_282 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Vav, .Samekh, .Yod, .PeFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Qof, .Tsadi, .Resh, .Nun, .He]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 33 ∧ verseTotal .Hebrew v0_282 = 3520 := ⟨rfl, rfl⟩

/-- Proverbs 10:28 (Pym 29, 3390). -/
def v0_283 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Het, .Lamed, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Tav, .Qof, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Alef, .Bet, .Dalet]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 29 ∧ verseTotal .Hebrew v0_283 = 3390 := ⟨rfl, rfl⟩

/-- Proverbs 10:29 (Pym 27, 1579). -/
def v0_284 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Lamed, .Tav, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Het, .Tav, .He],
    [.Lamed, .Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 27 ∧ verseTotal .Hebrew v0_284 = 1579 := ⟨rfl, rfl⟩

/-- Proverbs 10:30 (Pym 31, 1811). -/
def v0_285 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Mem, .Vav, .Tet],
    [.Vav, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 31 ∧ verseTotal .Hebrew v0_285 = 1811 := ⟨rfl, rfl⟩

/-- Proverbs 10:31 (Pym 29, 2758). -/
def v0_286 : VerseOf .Hebrew := [
    [.Pe, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Nun, .Vav, .Bet],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Lamed, .Shin, .Vav, .NunFinal],
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav],
    [.Tav, .Kaf, .Resh, .Tav]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 29 ∧ verseTotal .Hebrew v0_286 = 2758 := ⟨rfl, rfl⟩

/-- Proverbs 10:32 (Pym 31, 3107). -/
def v0_287 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tav, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Pe, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 31 ∧ verseTotal .Hebrew v0_287 = 3107 := ⟨rfl, rfl⟩

/-- Proverbs 11:1 (Pym 31, 2083). -/
def v0_288 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Mem, .Resh, .Mem, .He],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Resh, .Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 31 ∧ verseTotal .Hebrew v0_288 = 2083 := ⟨rfl, rfl⟩

/-- Proverbs 11:2 (Pym 27, 1021). -/
def v0_289 : VerseOf .Hebrew := [
    [.Bet, .Alef],
    [.Zayin, .Dalet, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Nun, .Vav, .Ayin, .Yod, .MemFinal],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 27 ∧ verseTotal .Hebrew v0_289 = 1021 := ⟨rfl, rfl⟩

/-- Proverbs 11:3 (Pym 26, 2489). -/
def v0_290 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Tav, .Nun, .Het, .MemFinal],
    [.Vav, .Samekh, .Lamed, .PeFinal],
    [.Bet, .Vav, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Dalet, .MemFinal]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 26 ∧ verseTotal .Hebrew v0_290 = 2489 := ⟨rfl, rfl⟩

/-- Proverbs 11:4 (Pym 31, 1774). -/
def v0_291 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed],
    [.He, .Vav, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Bet, .Resh, .He],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Tav, .Tsadi, .Yod, .Lamed],
    [.Mem, .Mem, .Vav, .Tav]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 31 ∧ verseTotal .Hebrew v0_291 = 1774 := ⟨rfl, rfl⟩

/-- Proverbs 11:5 (Pym 29, 3898). -/
def v0_292 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Tav, .Yod, .Shin, .Resh],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Bet, .Resh, .Shin, .Ayin, .Tav, .Vav],
    [.Yod, .Pe, .Lamed],
    [.Resh, .Shin, .Ayin]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 29 ∧ verseTotal .Hebrew v0_292 = 3898 := ⟨rfl, rfl⟩

/-- Proverbs 11:6 (Pym 29, 2272). -/
def v0_293 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Tav, .Tsadi, .Yod, .Lamed, .MemFinal],
    [.Vav, .Bet, .He, .Vav, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Dalet, .Vav]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 29 ∧ verseTotal .Hebrew v0_293 = 2272 := ⟨rfl, rfl⟩

/-- Proverbs 11:7 (Pym 33, 2950). -/
def v0_294 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Tav, .Alef, .Bet, .Dalet],
    [.Tav, .Qof, .Vav, .He],
    [.Vav, .Tav, .Vav, .Het, .Lamed, .Tav],
    [.Alef, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Bet, .Dalet, .He]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 33 ∧ verseTotal .Hebrew v0_294 = 2950 := ⟨rfl, rfl⟩

/-- Proverbs 11:8 (Pym 24, 2130). -/
def v0_295 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Tsadi, .Resh, .He],
    [.Nun, .Het, .Lamed, .TsadiFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 24 ∧ verseTotal .Hebrew v0_295 = 2130 := ⟨rfl, rfl⟩

/-- Proverbs 11:9 (Pym 30, 2104). -/
def v0_296 : VerseOf .Hebrew := [
    [.Bet, .Pe, .He],
    [.Het, .Nun, .PeFinal],
    [.Yod, .Shin, .Het, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Bet, .Dalet, .Ayin, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Het, .Lamed, .Tsadi, .Vav]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 30 ∧ verseTotal .Hebrew v0_296 = 2104 := ⟨rfl, rfl⟩

/-- Proverbs 11:10 (Pym 31, 2068). -/
def v0_297 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Vav, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Tav, .Ayin, .Lamed, .TsadiFinal],
    [.Qof, .Resh, .Yod, .He],
    [.Vav, .Bet, .Alef, .Bet, .Dalet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Resh, .Nun, .He]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 31 ∧ verseTotal .Hebrew v0_297 = 2068 := ⟨rfl, rfl⟩

/-- Proverbs 11:11 (Pym 30, 3913). -/
def v0_298 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Resh, .Kaf, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Tav, .Resh, .Vav, .MemFinal],
    [.Qof, .Resh, .Tav],
    [.Vav, .Bet, .Pe, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .He, .Resh, .Samekh]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 30 ∧ verseTotal .Hebrew v0_298 = 3913 := ⟨rfl, rfl⟩

/-- Proverbs 11:12 (Pym 27, 2329). -/
def v0_299 : VerseOf .Hebrew := [
    [.Bet, .Zayin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tav, .Bet, .Vav, .Nun, .Vav, .Tav],
    [.Yod, .Het, .Resh, .Yod, .Shin]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 27 ∧ verseTotal .Hebrew v0_299 = 2329 := ⟨rfl, rfl⟩

/-- Proverbs 11:13 (Pym 30, 1161). -/
def v0_300 : VerseOf .Hebrew := [
    [.He, .Vav, .Lamed, .KafFinal],
    [.Resh, .Kaf, .Yod, .Lamed],
    [.Mem, .Gimel, .Lamed, .He],
    [.Samekh, .Vav, .Dalet],
    [.Vav, .Nun, .Alef, .Mem, .NunFinal],
    [.Resh, .Vav, .Het],
    [.Mem, .Kaf, .Samekh, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 30 ∧ verseTotal .Hebrew v0_300 = 1161 := ⟨rfl, rfl⟩

/-- Proverbs 11:14 (Pym 28, 2306). -/
def v0_301 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Tav, .Het, .Bet, .Lamed, .Vav, .Tav],
    [.Yod, .Pe, .Lamed],
    [.Ayin, .MemFinal],
    [.Vav, .Tav, .Shin, .Vav, .Ayin, .He],
    [.Bet, .Resh, .Bet],
    [.Yod, .Vav, .Ayin, .TsadiFinal]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 28 ∧ verseTotal .Hebrew v0_301 = 2306 := ⟨rfl, rfl⟩

/-- Proverbs 11:15 (Pym 26, 2067). -/
def v0_302 : VerseOf .Hebrew := [
    [.Resh, .Ayin],
    [.Yod, .Resh, .Vav, .Ayin],
    [.Kaf, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Zayin, .Resh],
    [.Vav, .Shin, .Nun, .Alef],
    [.Tav, .Qof, .Ayin, .Yod, .MemFinal],
    [.Bet, .Vav, .Tet, .Het]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 26 ∧ verseTotal .Hebrew v0_302 = 2067 := ⟨rfl, rfl⟩

/-- Proverbs 11:16 (Pym 28, 3123). -/
def v0_303 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav],
    [.Het, .NunFinal],
    [.Tav, .Tav, .Mem, .KafFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Tav, .Mem, .Kaf, .Vav],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 28 ∧ verseTotal .Hebrew v0_303 = 3123 := ⟨rfl, rfl⟩

/-- Proverbs 11:17 (Pym 26, 1933). -/
def v0_304 : VerseOf .Hebrew := [
    [.Gimel, .Mem, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Ayin, .Kaf, .Resh],
    [.Shin, .Alef, .Resh, .Vav],
    [.Alef, .Kaf, .Zayin, .Resh, .Yod]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 26 ∧ verseTotal .Hebrew v0_304 = 1933 := ⟨rfl, rfl⟩

/-- Proverbs 11:18 (Pym 27, 3568). -/
def v0_305 : VerseOf .Hebrew := [
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Shin, .He],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Shin, .Qof, .Resh],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Shin, .Kaf, .Resh],
    [.Alef, .Mem, .Tav]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 27 ∧ verseTotal .Hebrew v0_305 = 3568 := ⟨rfl, rfl⟩

/-- Proverbs 11:19 (Pym 24, 1454). -/
def v0_306 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Mem, .Resh, .Dalet, .PeFinal],
    [.Resh, .Ayin, .He],
    [.Lamed, .Mem, .Vav, .Tav, .Vav]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 24 ∧ verseTotal .Hebrew v0_306 = 1454 := ⟨rfl, rfl⟩

/-- Proverbs 11:20 (Pym 29, 2498). -/
def v0_307 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Qof, .Shin, .Yod],
    [.Lamed, .Bet],
    [.Vav, .Resh, .Tsadi, .Vav, .Nun, .Vav],
    [.Tav, .Mem, .Yod, .Mem, .Yod],
    [.Dalet, .Resh, .KafFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 29 ∧ verseTotal .Hebrew v0_307 = 2498 := ⟨rfl, rfl⟩

/-- Proverbs 11:21 (Pym 27, 1190). -/
def v0_308 : VerseOf .Hebrew := [
    [.Yod, .Dalet],
    [.Lamed, .Yod, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Resh, .Ayin],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Nun, .Mem, .Lamed, .Tet]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 27 ∧ verseTotal .Hebrew v0_308 = 1190 := ⟨rfl, rfl⟩

/-- Proverbs 11:22 (Pym 26, 1605). -/
def v0_309 : VerseOf .Hebrew := [
    [.Nun, .Zayin, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Bet, .Alef, .PeFinal],
    [.Het, .Zayin, .Yod, .Resh],
    [.Alef, .Shin, .He],
    [.Yod, .Pe, .He],
    [.Vav, .Samekh, .Resh, .Tav],
    [.Tet, .Ayin, .MemFinal]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 26 ∧ verseTotal .Hebrew v0_309 = 1605 := ⟨rfl, rfl⟩

/-- Proverbs 11:23 (Pym 28, 2902). -/
def v0_310 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Tav, .Qof, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 28 ∧ verseTotal .Hebrew v0_310 = 2902 := ⟨rfl, rfl⟩

/-- Proverbs 11:24 (Pym 31, 2174). -/
def v0_311 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Mem, .Pe, .Zayin, .Resh],
    [.Vav, .Nun, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Het, .Vav, .Shin, .KafFinal],
    [.Mem, .Yod, .Shin, .Resh],
    [.Alef, .KafFinal],
    [.Lamed, .Mem, .Het, .Samekh, .Vav, .Resh]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 31 ∧ verseTotal .Hebrew v0_311 = 2174 := ⟨rfl, rfl⟩

/-- Proverbs 11:25 (Pym 25, 1940). -/
def v0_312 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin],
    [.Bet, .Resh, .Kaf, .He],
    [.Tav, .Dalet, .Shin, .NunFinal],
    [.Vav, .Mem, .Resh, .Vav, .He],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Resh, .Alef]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 25 ∧ verseTotal .Hebrew v0_312 = 1940 := ⟨rfl, rfl⟩

/-- Proverbs 11:26 (Pym 28, 1878). -/
def v0_313 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Ayin],
    [.Bet, .Resh],
    [.Yod, .Qof, .Bet, .He, .Vav],
    [.Lamed, .Alef, .Vav, .MemFinal],
    [.Vav, .Bet, .Resh, .Kaf, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Mem, .Shin, .Bet, .Yod, .Resh]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 28 ∧ verseTotal .Hebrew v0_313 = 1878 := ⟨rfl, rfl⟩

/-- Proverbs 11:27 (Pym 27, 2533). -/
def v0_314 : VerseOf .Hebrew := [
    [.Shin, .Het, .Resh],
    [.Tet, .Vav, .Bet],
    [.Yod, .Bet, .Qof, .Shin],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Dalet, .Resh, .Shin],
    [.Resh, .Ayin, .He],
    [.Tav, .Bet, .Vav, .Alef, .Nun, .Vav]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 27 ∧ verseTotal .Hebrew v0_314 = 2533 := ⟨rfl, rfl⟩

/-- Proverbs 11:28 (Pym 31, 1424). -/
def v0_315 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Tet, .Het],
    [.Bet, .Ayin, .Shin, .Resh, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Pe, .Lamed],
    [.Vav, .Kaf, .Ayin, .Lamed, .He],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Pe, .Resh, .Het, .Vav]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 31 ∧ verseTotal .Hebrew v0_315 = 1424 := ⟨rfl, rfl⟩

/-- Proverbs 11:29 (Pym 29, 1285). -/
def v0_316 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Kaf, .Resh],
    [.Bet, .Yod, .Tav, .Vav],
    [.Yod, .Nun, .Het, .Lamed],
    [.Resh, .Vav, .Het],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Lamed, .Bet]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 29 ∧ verseTotal .Hebrew v0_316 = 1285 := ⟨rfl, rfl⟩

/-- Proverbs 11:30 (Pym 25, 1770). -/
def v0_317 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Het, .Kaf, .MemFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 25 ∧ verseTotal .Hebrew v0_317 = 1770 := ⟨rfl, rfl⟩

/-- Proverbs 11:31 (Pym 26, 1643). -/
def v0_318 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Het, .Vav, .Tet, .Alef]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 26 ∧ verseTotal .Hebrew v0_318 = 1643 := ⟨rfl, rfl⟩

/-- Proverbs 12:1 (Pym 25, 2259). -/
def v0_319 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .He, .Bet],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Shin, .Nun, .Alef],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Bet, .Ayin, .Resh]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 25 ∧ verseTotal .Hebrew v0_319 = 2259 := ⟨rfl, rfl⟩

/-- Proverbs 12:2 (Pym 30, 2029). -/
def v0_320 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Yod, .Pe, .Yod, .Qof],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Yod, .Resh, .Shin, .Yod, .Ayin]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 30 ∧ verseTotal .Hebrew v0_320 = 2029 := ⟨rfl, rfl⟩

/-- Proverbs 12:3 (Pym 29, 1891). -/
def v0_321 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Vav, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Resh, .Shin, .Ayin],
    [.Vav, .Shin, .Resh, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Mem, .Vav, .Tet]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 29 ∧ verseTotal .Hebrew v0_321 = 1891 := ⟨rfl, rfl⟩

/-- Proverbs 12:4 (Pym 32, 2844). -/
def v0_322 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav],
    [.Het, .Yod, .Lamed],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Bet, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Resh, .Qof, .Bet],
    [.Bet, .Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Vav],
    [.Mem, .Bet, .Yod, .Shin, .He]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 32 ∧ verseTotal .Hebrew v0_322 = 2844 := ⟨rfl, rfl⟩

/-- Proverbs 12:5 (Pym 31, 3190). -/
def v0_323 : VerseOf .Hebrew := [
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Tav, .Het, .Bet, .Lamed, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 31 ∧ verseTotal .Hebrew v0_323 = 3190 := ⟨rfl, rfl⟩

/-- Proverbs 12:6 (Pym 27, 1919). -/
def v0_324 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet],
    [.Dalet, .MemFinal],
    [.Vav, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Yod, .Lamed, .MemFinal]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 27 ∧ verseTotal .Hebrew v0_324 = 1919 := ⟨rfl, rfl⟩

/-- Proverbs 12:7 (Pym 28, 1634). -/
def v0_325 : VerseOf .Hebrew := [
    [.He, .Pe, .Vav, .KafFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Nun, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 28 ∧ verseTotal .Hebrew v0_325 = 1634 := ⟨rfl, rfl⟩

/-- Proverbs 12:8 (Pym 29, 1106). -/
def v0_326 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Yod],
    [.Shin, .Kaf, .Lamed, .Vav],
    [.Yod, .He, .Lamed, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Vav, .Nun, .Ayin, .Vav, .He],
    [.Lamed, .Bet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Bet, .Vav, .Zayin]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 29 ∧ verseTotal .Hebrew v0_326 = 1106 := ⟨rfl, rfl⟩

/-- Proverbs 12:9 (Pym 26, 1178). -/
def v0_327 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Nun, .Qof, .Lamed, .He],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Lamed, .Vav],
    [.Mem, .Mem, .Tav, .Kaf, .Bet, .Dalet],
    [.Vav, .Het, .Samekh, .Resh],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 26 ∧ verseTotal .Hebrew v0_327 = 1178 := ⟨rfl, rfl⟩

/-- Proverbs 12:10 (Pym 31, 2299). -/
def v0_328 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Nun, .Pe, .Shin],
    [.Bet, .He, .Mem, .Tav, .Vav],
    [.Vav, .Resh, .Het, .Mem, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Kaf, .Zayin, .Resh, .Yod]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 31 ∧ verseTotal .Hebrew v0_328 = 2299 := ⟨rfl, rfl⟩

/-- Proverbs 12:11 (Pym 30, 1977). -/
def v0_329 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Mem, .Tav, .Vav],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Resh, .Dalet, .PeFinal],
    [.Resh, .Yod, .Qof, .Yod, .MemFinal],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 30 ∧ verseTotal .Hebrew v0_329 = 1977 := ⟨rfl, rfl⟩

/-- Proverbs 12:12 (Pym 27, 2602). -/
def v0_330 : VerseOf .Hebrew := [
    [.Het, .Mem, .Dalet],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Tsadi, .Vav, .Dalet],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 27 ∧ verseTotal .Hebrew v0_330 = 2602 := ⟨rfl, rfl⟩

/-- Proverbs 12:13 (Pym 27, 2644). -/
def v0_331 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Shin, .Ayin],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Mem, .Vav, .Qof, .Shin],
    [.Resh, .Ayin],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Tsadi, .Resh, .He],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 27 ∧ verseTotal .Hebrew v0_331 = 2644 := ⟨rfl, rfl⟩

/-- Proverbs 12:14 (Pym 33, 1638). -/
def v0_332 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Resh, .Yod],
    [.Pe, .Yod],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Tet, .Vav, .Bet],
    [.Vav, .Gimel, .Mem, .Vav, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet],
    [.Lamed, .Vav]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 33 ∧ verseTotal .Hebrew v0_332 = 1638 := ⟨rfl, rfl⟩

/-- Proverbs 12:15 (Pym 27, 1608). -/
def v0_333 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Lamed, .Ayin, .Tsadi, .He],
    [.Het, .Kaf, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 27 ∧ verseTotal .Hebrew v0_333 = 1608 := ⟨rfl, rfl⟩

/-- Proverbs 12:16 (Pym 28, 944). -/
def v0_334 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Kaf, .Ayin, .Samekh, .Vav],
    [.Vav, .Kaf, .Samekh, .He],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Ayin, .Resh, .Vav, .MemFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 28 ∧ verseTotal .Hebrew v0_334 = 944 := ⟨rfl, rfl⟩

/-- Proverbs 12:17 (Pym 28, 1446). -/
def v0_335 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Yod, .Het],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Qof, .Resh, .Yod, .MemFinal],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 28 ∧ verseTotal .Hebrew v0_335 = 1446 := ⟨rfl, rfl⟩

/-- Proverbs 12:18 (Pym 30, 2143). -/
def v0_336 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Bet, .Vav, .Tet, .He],
    [.Kaf, .Mem, .Dalet, .Qof, .Resh, .Vav, .Tav],
    [.Het, .Resh, .Bet],
    [.Vav, .Lamed, .Shin, .Vav, .NunFinal],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Mem, .Resh, .Pe, .Alef]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 30 ∧ verseTotal .Hebrew v0_336 = 2143 := ⟨rfl, rfl⟩

/-- Proverbs 12:19 (Pym 29, 3156). -/
def v0_337 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tav],
    [.Alef, .Mem, .Tav],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Dalet],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Resh, .Gimel, .Yod, .Ayin, .He],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Shin, .Qof, .Resh]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 29 ∧ verseTotal .Hebrew v0_337 = 3156 := ⟨rfl, rfl⟩

/-- Proverbs 12:20 (Pym 27, 2052). -/
def v0_338 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Mem, .He],
    [.Bet, .Lamed, .Bet],
    [.Het, .Resh, .Shin, .Yod],
    [.Resh, .Ayin],
    [.Vav, .Lamed, .Yod, .Ayin, .Tsadi, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Mem, .Het, .He]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 27 ∧ verseTotal .Hebrew v0_338 = 2052 := ⟨rfl, rfl⟩

/-- Proverbs 12:21 (Pym 28, 1411). -/
def v0_339 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Alef, .Nun, .He],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Resh, .Ayin]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 28 ∧ verseTotal .Hebrew v0_339 = 1411 := ⟨rfl, rfl⟩

/-- Proverbs 12:22 (Pym 30, 3134). -/
def v0_340 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Shin, .Qof, .Resh],
    [.Vav, .Ayin, .Shin, .Yod],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Resh, .Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 30 ∧ verseTotal .Hebrew v0_340 = 3134 := ⟨rfl, rfl⟩

/-- Proverbs 12:23 (Pym 30, 1876). -/
def v0_341 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Kaf, .Samekh, .He],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Lamed, .Bet],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Vav, .Lamed, .Tav]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 30 ∧ verseTotal .Hebrew v0_341 = 1876 := ⟨rfl, rfl⟩

/-- Proverbs 12:24 (Pym 25, 1955). -/
def v0_342 : VerseOf .Hebrew := [
    [.Yod, .Dalet],
    [.Het, .Resh, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Mem, .Shin, .Vav, .Lamed],
    [.Vav, .Resh, .Mem, .Yod, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Mem, .Samekh]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 25 ∧ verseTotal .Hebrew v0_342 = 1955 := ⟨rfl, rfl⟩

/-- Proverbs 12:25 (Pym 28, 1373). -/
def v0_343 : VerseOf .Hebrew := [
    [.Dalet, .Alef, .Gimel, .He],
    [.Bet, .Lamed, .Bet],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Het, .Nun, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Tet, .Vav, .Bet],
    [.Yod, .Shin, .Mem, .Het, .Nun, .He]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 28 ∧ verseTotal .Hebrew v0_343 = 1373 := ⟨rfl, rfl⟩

/-- Proverbs 12:26 (Pym 25, 2895). -/
def v0_344 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Resh],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Tav, .Ayin, .MemFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 25 ∧ verseTotal .Hebrew v0_344 = 2895 := ⟨rfl, rfl⟩

/-- Proverbs 12:27 (Pym 28, 1360). -/
def v0_345 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Het, .Resh, .KafFinal],
    [.Resh, .Mem, .Yod, .He],
    [.Tsadi, .Yod, .Dalet, .Vav],
    [.Vav, .He, .Vav, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Qof, .Resh],
    [.Het, .Resh, .Vav, .TsadiFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 28 ∧ verseTotal .Hebrew v0_345 = 1360 := ⟨rfl, rfl⟩

/-- Proverbs 12:28 (Pym 26, 1652). -/
def v0_346 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh, .Het],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Nun, .Tav, .Yod, .Bet, .He],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 26 ∧ verseTotal .Hebrew v0_346 = 1652 := ⟨rfl, rfl⟩

/-- Proverbs 13:1 (Pym 23, 1274). -/
def v0_347 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Het, .Kaf, .MemFinal],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Bet],
    [.Vav, .Lamed, .TsadiFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Gimel, .Ayin, .Resh, .He]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 23 ∧ verseTotal .Hebrew v0_347 = 1274 := ⟨rfl, rfl⟩

/-- Proverbs 13:2 (Pym 28, 1412). -/
def v0_348 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Resh, .Yod],
    [.Pe, .Yod],
    [.Alef, .Yod, .Shin],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Vav, .Nun, .Pe, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Samekh]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 28 ∧ verseTotal .Hebrew v0_348 = 1412 := ⟨rfl, rfl⟩

/-- Proverbs 13:3 (Pym 27, 3177). -/
def v0_349 : VerseOf .Hebrew := [
    [.Nun, .Tsadi, .Resh],
    [.Pe, .Yod, .Vav],
    [.Shin, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Pe, .Shin, .Qof],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Mem, .Het, .Tav, .He],
    [.Lamed, .Vav]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 27 ∧ verseTotal .Hebrew v0_349 = 3177 := ⟨rfl, rfl⟩

/-- Proverbs 13:4 (Pym 29, 2683). -/
def v0_350 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Alef, .Vav, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Ayin, .Tsadi, .Lamed],
    [.Vav, .Nun, .Pe, .Shin],
    [.Het, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Dalet, .Shin, .NunFinal]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 29 ∧ verseTotal .Hebrew v0_350 = 2683 := ⟨rfl, rfl⟩

/-- Proverbs 13:5 (Pym 29, 2584). -/
def v0_351 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Shin, .Qof, .Resh],
    [.Yod, .Shin, .Nun, .Alef],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Resh, .Shin, .Ayin],
    [.Yod, .Bet, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Het, .Pe, .Yod, .Resh]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 29 ∧ verseTotal .Hebrew v0_351 = 2584 := ⟨rfl, rfl⟩

/-- Proverbs 13:6 (Pym 25, 3122). -/
def v0_352 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof, .He],
    [.Tav, .Tsadi, .Resh],
    [.Tav, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Vav, .Resh, .Shin, .Ayin, .He],
    [.Tav, .Samekh, .Lamed, .PeFinal],
    [.Het, .Tet, .Alef, .Tav]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 25 ∧ verseTotal .Hebrew v0_352 = 3122 := ⟨rfl, rfl⟩

/-- Proverbs 13:7 (Pym 25, 2952). -/
def v0_353 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Mem, .Tav, .Ayin, .Shin, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Mem, .Tav, .Resh, .Vav, .Shin, .Shin],
    [.Vav, .He, .Vav, .NunFinal],
    [.Resh, .Bet]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 25 ∧ verseTotal .Hebrew v0_353 = 2952 := ⟨rfl, rfl⟩

/-- Proverbs 13:8 (Pym 25, 2842). -/
def v0_354 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Resh],
    [.Nun, .Pe, .Shin],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Shin, .Resh, .Vav],
    [.Vav, .Resh, .Shin],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Gimel, .Ayin, .Resh, .He]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 25 ∧ verseTotal .Hebrew v0_354 = 2842 := ⟨rfl, rfl⟩

/-- Proverbs 13:9 (Pym 25, 1799). -/
def v0_355 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Vav, .Nun, .Resh],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .KafFinal]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 25 ∧ verseTotal .Hebrew v0_355 = 1799 := ⟨rfl, rfl⟩

/-- Proverbs 13:10 (Pym 26, 1710). -/
def v0_356 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Bet, .Zayin, .Dalet, .Vav, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Tsadi, .He],
    [.Vav, .Alef, .Tav],
    [.Nun, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 26 ∧ verseTotal .Hebrew v0_356 = 1710 := ⟨rfl, rfl⟩

/-- Proverbs 13:11 (Pym 23, 796). -/
def v0_357 : VerseOf .Hebrew := [
    [.He, .Vav, .NunFinal],
    [.Mem, .He, .Bet, .Lamed],
    [.Yod, .Mem, .Ayin, .Tet],
    [.Vav, .Qof, .Bet, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Yod, .Resh, .Bet, .He]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 23 ∧ verseTotal .Hebrew v0_357 = 796 := ⟨rfl, rfl⟩

/-- Proverbs 13:12 (Pym 30, 2018). -/
def v0_358 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Het, .Lamed, .Tav],
    [.Mem, .Mem, .Shin, .Kaf, .He],
    [.Mem, .Het, .Lamed, .He],
    [.Lamed, .Bet],
    [.Vav, .Ayin, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Tav, .Alef, .Vav, .He],
    [.Bet, .Alef, .He]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 30 ∧ verseTotal .Hebrew v0_358 = 2018 := ⟨rfl, rfl⟩

/-- Proverbs 13:13 (Pym 27, 1081). -/
def v0_359 : VerseOf .Hebrew := [
    [.Bet, .Zayin],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Yod, .Het, .Bet, .Lamed],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Tsadi, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 27 ∧ verseTotal .Hebrew v0_359 = 1081 := ⟨rfl, rfl⟩

/-- Proverbs 13:14 (Pym 27, 2720). -/
def v0_360 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .Tav],
    [.Het, .Kaf, .MemFinal],
    [.Mem, .Qof, .Vav, .Resh],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Qof, .Shin, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 27 ∧ verseTotal .Hebrew v0_360 = 2720 := ⟨rfl, rfl⟩

/-- Proverbs 13:15 (Pym 24, 1635). -/
def v0_361 : VerseOf .Hebrew := [
    [.Shin, .Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Yod, .Tav, .NunFinal],
    [.Het, .NunFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Alef, .Yod, .Tav, .NunFinal]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 24 ∧ verseTotal .Hebrew v0_361 = 1635 := ⟨rfl, rfl⟩

/-- Proverbs 13:16 (Pym 27, 2380). -/
def v0_362 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Dalet, .Ayin, .Tav],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Yod, .Pe, .Resh, .Shin],
    [.Alef, .Vav, .Lamed, .Tav]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 27 ∧ verseTotal .Hebrew v0_362 = 2380 := ⟨rfl, rfl⟩

/-- Proverbs 13:17 (Pym 27, 1827). -/
def v0_363 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Resh, .Shin, .Ayin],
    [.Yod, .Pe, .Lamed],
    [.Bet, .Resh, .Ayin],
    [.Vav, .Tsadi, .Yod, .Resh],
    [.Alef, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Resh, .Pe, .Alef]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 27 ∧ verseTotal .Hebrew v0_363 = 1827 := ⟨rfl, rfl⟩

/-- Proverbs 13:18 (Pym 30, 2786). -/
def v0_364 : VerseOf .Hebrew := [
    [.Resh, .Yod, .Shin],
    [.Vav, .Qof, .Lamed, .Vav, .NunFinal],
    [.Pe, .Vav, .Resh, .Ayin],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Shin, .Vav, .Mem, .Resh],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Yod, .Kaf, .Bet, .Dalet]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 30 ∧ verseTotal .Hebrew v0_364 = 2786 := ⟨rfl, rfl⟩

/-- Proverbs 13:19 (Pym 34, 3244). -/
def v0_365 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Vav, .He],
    [.Nun, .He, .Yod, .He],
    [.Tav, .Ayin, .Resh, .Bet],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Resh, .Ayin]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 34 ∧ verseTotal .Hebrew v0_365 = 3244 := ⟨rfl, rfl⟩

/-- Proverbs 13:20 (Pym 29, 1391). -/
def v0_366 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Kaf, .MemFinal],
    [.Vav, .Resh, .Ayin, .He],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Resh, .Vav, .Ayin]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 29 ∧ verseTotal .Hebrew v0_366 = 1391 := ⟨rfl, rfl⟩

/-- Proverbs 13:21 (Pym 28, 2085). -/
def v0_367 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Tav, .Resh, .Dalet, .PeFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 28 ∧ verseTotal .Hebrew v0_367 = 2085 := ⟨rfl, rfl⟩

/-- Proverbs 13:22 (Pym 32, 827). -/
def v0_368 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Yod, .Nun, .Het, .Yod, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Het, .Yod, .Lamed],
    [.Het, .Vav, .Tet, .Alef]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 32 ∧ verseTotal .Hebrew v0_368 = 827 := ⟨rfl, rfl⟩

/-- Proverbs 13:23 (Pym 27, 2037). -/
def v0_369 : VerseOf .Hebrew := [
    [.Resh, .Bet],
    [.Alef, .Kaf, .Lamed],
    [.Nun, .Yod, .Resh],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin],
    [.Nun, .Samekh, .Pe, .He],
    [.Bet, .Lamed, .Alef],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 27 ∧ verseTotal .Hebrew v0_369 = 2037 := ⟨rfl, rfl⟩

/-- Proverbs 13:24 (Pym 28, 1906). -/
def v0_370 : VerseOf .Hebrew := [
    [.Het, .Vav, .Shin, .KafFinal],
    [.Shin, .Bet, .Tet, .Vav],
    [.Shin, .Vav, .Nun, .Alef],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .He, .Bet, .Vav],
    [.Shin, .Het, .Resh, .Vav],
    [.Mem, .Vav, .Samekh, .Resh]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 28 ∧ verseTotal .Hebrew v0_370 = 1906 := ⟨rfl, rfl⟩

/-- Proverbs 13:25 (Pym 28, 2448). -/
def v0_371 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Shin, .Bet, .Ayin],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Bet, .Tet, .NunFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Het, .Samekh, .Resh]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 28 ∧ verseTotal .Hebrew v0_371 = 2448 := ⟨rfl, rfl⟩

/-- Proverbs 14:1 (Pym 33, 2943). -/
def v0_372 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Mem, .Vav, .Tav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Tav, .He],
    [.Bet, .Yod, .Tav, .He],
    [.Vav, .Alef, .Vav, .Lamed, .Tav],
    [.Bet, .Yod, .Dalet, .Yod, .He],
    [.Tav, .He, .Resh, .Samekh, .Nun, .Vav]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 33 ∧ verseTotal .Hebrew v0_372 = 2943 := ⟨rfl, rfl⟩

/-- Proverbs 14:2 (Pym 31, 1181). -/
def v0_373 : VerseOf .Hebrew := [
    [.He, .Vav, .Lamed, .KafFinal],
    [.Bet, .Yod, .Shin, .Resh, .Vav],
    [.Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Lamed, .Vav, .Zayin],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Bet, .Vav, .Zayin, .He, .Vav]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 31 ∧ verseTotal .Hebrew v0_373 = 1181 := ⟨rfl, rfl⟩

/-- Proverbs 14:3 (Pym 30, 2271). -/
def v0_374 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Yod],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Het, .Tet, .Resh],
    [.Gimel, .Alef, .Vav, .He],
    [.Vav, .Shin, .Pe, .Tav, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Mem, .Vav, .Resh, .MemFinal]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 30 ∧ verseTotal .Hebrew v0_374 = 2271 := ⟨rfl, rfl⟩

/-- Proverbs 14:4 (Pym 30, 2054). -/
def v0_375 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Bet, .Vav, .Samekh],
    [.Bet, .Resh],
    [.Vav, .Resh, .Bet],
    [.Tav, .Bet, .Vav, .Alef, .Vav, .Tav],
    [.Bet, .Kaf, .Het],
    [.Shin, .Vav, .Resh]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 30 ∧ verseTotal .Hebrew v0_375 = 2054 := ⟨rfl, rfl⟩

/-- Proverbs 14:5 (Pym 29, 1158). -/
def v0_376 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Zayin, .Bet],
    [.Vav, .Yod, .Pe, .Yod, .Het],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Resh]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 29 ∧ verseTotal .Hebrew v0_376 = 1158 := ⟨rfl, rfl⟩

/-- Proverbs 14:6 (Pym 25, 1460). -/
def v0_377 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Shin],
    [.Lamed, .TsadiFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Lamed, .Nun, .Bet, .Vav, .NunFinal],
    [.Nun, .Qof, .Lamed]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 25 ∧ verseTotal .Hebrew v0_377 = 1460 := ⟨rfl, rfl⟩

/-- Proverbs 14:7 (Pym 28, 2394). -/
def v0_378 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Bet, .Lamed],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Shin, .Pe, .Tav, .Yod],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 28 ∧ verseTotal .Hebrew v0_378 = 2394 := ⟨rfl, rfl⟩

/-- Proverbs 14:8 (Pym 31, 1979). -/
def v0_379 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Mem, .Tav],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.He, .Bet, .Yod, .NunFinal],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Vav, .Lamed, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 31 ∧ verseTotal .Hebrew v0_379 = 1979 := ⟨rfl, rfl⟩

/-- Proverbs 14:9 (Pym 25, 1542). -/
def v0_380 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod, .MemFinal],
    [.Yod, .Lamed, .Yod, .TsadiFinal],
    [.Alef, .Shin, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Resh, .Tsadi, .Vav, .NunFinal]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 25 ∧ verseTotal .Hebrew v0_380 = 1542 := ⟨rfl, rfl⟩

/-- Proverbs 14:10 (Pym 29, 2880). -/
def v0_381 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Mem, .Resh, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Bet, .Shin, .Mem, .Het, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Ayin, .Resh, .Bet],
    [.Zayin, .Resh]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 29 ∧ verseTotal .Hebrew v0_381 = 2880 := ⟨rfl, rfl⟩

/-- Proverbs 14:11 (Pym 26, 2296). -/
def v0_382 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Dalet],
    [.Vav, .Alef, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Pe, .Resh, .Yod, .Het]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 26 ∧ verseTotal .Hebrew v0_382 = 2296 := ⟨rfl, rfl⟩

/-- Proverbs 14:12 (Pym 29, 2835). -/
def v0_383 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 29 ∧ verseTotal .Hebrew v0_383 = 2835 := ⟨rfl, rfl⟩

/-- Proverbs 14:13 (Pym 28, 1921). -/
def v0_384 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Shin, .Het, .Vav, .Qof],
    [.Yod, .Kaf, .Alef, .Bet],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Shin, .Mem, .Het, .He],
    [.Tav, .Vav, .Gimel, .He]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 28 ∧ verseTotal .Hebrew v0_384 = 1921 := ⟨rfl, rfl⟩

/-- Proverbs 14:14 (Pym 27, 1253). -/
def v0_385 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Samekh, .Vav, .Gimel],
    [.Lamed, .Bet],
    [.Vav, .Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 27 ∧ verseTotal .Hebrew v0_385 = 1253 := ⟨rfl, rfl⟩

/-- Proverbs 14:15 (Pym 28, 1818). -/
def v0_386 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Yod],
    [.Yod, .Alef, .Mem, .Yod, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Ayin, .Resh, .Vav, .MemFinal],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Lamed, .Alef, .Shin, .Resh, .Vav]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 28 ∧ verseTotal .Hebrew v0_386 = 1818 := ⟨rfl, rfl⟩

/-- Proverbs 14:16 (Pym 27, 1724). -/
def v0_387 : VerseOf .Hebrew := [
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Resh, .Alef],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Resh, .Ayin],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Mem, .Tav, .Ayin, .Bet, .Resh],
    [.Vav, .Bet, .Vav, .Tet, .Het]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 27 ∧ verseTotal .Hebrew v0_387 = 1724 := ⟨rfl, rfl⟩

/-- Proverbs 14:17 (Pym 28, 2514). -/
def v0_388 : VerseOf .Hebrew := [
    [.Qof, .Tsadi, .Resh],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Lamed, .Tav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Yod, .Shin, .Nun, .Alef]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 28 ∧ verseTotal .Hebrew v0_388 = 2514 := ⟨rfl, rfl⟩

/-- Proverbs 14:18 (Pym 28, 2544). -/
def v0_389 : VerseOf .Hebrew := [
    [.Nun, .Het, .Lamed, .Vav],
    [.Pe, .Tav, .Alef, .Yod, .MemFinal],
    [.Alef, .Vav, .Lamed, .Tav],
    [.Vav, .Ayin, .Resh, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Kaf, .Tav, .Resh, .Vav],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 28 ∧ verseTotal .Hebrew v0_389 = 2544 := ⟨rfl, rfl⟩

/-- Proverbs 14:19 (Pym 32, 2381). -/
def v0_390 : VerseOf .Hebrew := [
    [.Shin, .Het, .Vav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 32 ∧ verseTotal .Hebrew v0_390 = 2381 := ⟨rfl, rfl⟩

/-- Proverbs 14:20 (Pym 26, 2071). -/
def v0_391 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Yod, .Shin, .Nun, .Alef],
    [.Resh, .Shin],
    [.Vav, .Alef, .He, .Bet, .Yod],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 26 ∧ verseTotal .Hebrew v0_391 = 2071 := ⟨rfl, rfl⟩

/-- Proverbs 14:21 (Pym 27, 1201). -/
def v0_392 : VerseOf .Hebrew := [
    [.Bet, .Zayin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Het, .Vav, .Tet, .Alef],
    [.Vav, .Mem, .Het, .Vav, .Nun, .NunFinal],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh, .Yod, .Vav]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 27 ∧ verseTotal .Hebrew v0_392 = 1201 := ⟨rfl, rfl⟩

/-- Proverbs 14:22 (Pym 29, 2376). -/
def v0_393 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Tav, .Ayin, .Vav],
    [.Het, .Resh, .Shin, .Yod],
    [.Resh, .Ayin],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Het, .Resh, .Shin, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 29 ∧ verseTotal .Hebrew v0_393 = 2376 := ⟨rfl, rfl⟩

/-- Proverbs 14:23 (Pym 31, 2297). -/
def v0_394 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Bet],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Vav, .Tav, .Resh],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Alef, .KafFinal],
    [.Lamed, .Mem, .Het, .Samekh, .Vav, .Resh]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 31 ∧ verseTotal .Hebrew v0_394 = 2297 := ⟨rfl, rfl⟩

/-- Proverbs 14:24 (Pym 27, 2451). -/
def v0_395 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .Resh, .Tav],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .MemFinal],
    [.Alef, .Vav, .Lamed, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Lamed, .Tav]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 27 ∧ verseTotal .Hebrew v0_395 = 2451 := ⟨rfl, rfl⟩

/-- Proverbs 14:25 (Pym 27, 1989). -/
def v0_396 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Mem, .Tav],
    [.Vav, .Yod, .Pe, .Het],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 27 ∧ verseTotal .Hebrew v0_396 = 1989 := ⟨rfl, rfl⟩

/-- Proverbs 14:26 (Pym 29, 1022). -/
def v0_397 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .Het],
    [.Ayin, .Zayin],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Het, .Samekh, .He]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 29 ∧ verseTotal .Hebrew v0_397 = 1022 := ⟨rfl, rfl⟩

/-- Proverbs 14:27 (Pym 28, 2283). -/
def v0_398 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Vav, .Resh],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Qof, .Shin, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 28 ∧ verseTotal .Hebrew v0_398 = 2283 := ⟨rfl, rfl⟩

/-- Proverbs 14:28 (Pym 28, 2344). -/
def v0_399 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet],
    [.Ayin, .MemFinal],
    [.He, .Dalet, .Resh, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Alef, .Pe, .Samekh],
    [.Lamed, .Alef, .MemFinal],
    [.Mem, .Het, .Tav, .Tav],
    [.Resh, .Zayin, .Vav, .NunFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 28 ∧ verseTotal .Hebrew v0_399 = 2344 := ⟨rfl, rfl⟩
