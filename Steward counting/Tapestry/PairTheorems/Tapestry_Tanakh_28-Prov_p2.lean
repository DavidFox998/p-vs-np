/-!
# The Tapestry — Tanakh 28-Prov, part 2 of 3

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


/-- Proverbs 14:29 (Pym 29, 2354). -/
def v1_0 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Resh, .Bet],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Vav, .Qof, .Tsadi, .Resh],
    [.Resh, .Vav, .Het],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav, .Lamed, .Tav]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 29 ∧ verseTotal .Hebrew v1_0 = 2354 := ⟨rfl, rfl⟩

/-- Proverbs 14:30 (Pym 27, 2003). -/
def v1_1 : VerseOf .Hebrew := [
    [.Het, .Yod, .Yod],
    [.Bet, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet],
    [.Mem, .Resh, .Pe, .Alef],
    [.Vav, .Resh, .Qof, .Bet],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Qof, .Nun, .Alef, .He]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 27 ∧ verseTotal .Hebrew v1_1 = 2003 := ⟨rfl, rfl⟩

/-- Proverbs 14:31 (Pym 26, 1428). -/
def v1_2 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Qof],
    [.Dalet, .Lamed],
    [.Het, .Resh, .PeFinal],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Mem, .Kaf, .Bet, .Dalet, .Vav],
    [.Het, .Nun, .NunFinal],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 26 ∧ verseTotal .Hebrew v1_2 = 1428 := ⟨rfl, rfl⟩

/-- Proverbs 14:32 (Pym 25, 2012). -/
def v1_3 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Ayin, .Tav, .Vav],
    [.Yod, .Dalet, .Het, .He],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Het, .Samekh, .He],
    [.Bet, .Mem, .Vav, .Tav, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 25 ∧ verseTotal .Hebrew v1_3 = 2012 := ⟨rfl, rfl⟩

/-- Proverbs 14:33 (Pym 30, 1639). -/
def v1_4 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Bet],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Tav, .Nun, .Vav, .Het],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Bet, .Qof, .Resh, .Bet],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Tav, .Vav, .Dalet, .Ayin]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 30 ∧ verseTotal .Hebrew v1_4 = 1639 := ⟨rfl, rfl⟩

/-- Proverbs 14:34 (Pym 25, 1521). -/
def v1_5 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof, .He],
    [.Tav, .Resh, .Vav, .Mem, .MemFinal],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Het, .Tet, .Alef, .Tav]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 25 ∧ verseTotal .Hebrew v1_5 = 1521 := ⟨rfl, rfl⟩

/-- Proverbs 14:35 (Pym 30, 2398). -/
def v1_6 : VerseOf .Hebrew := [
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Vav, .Ayin, .Bet, .Resh, .Tav, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Bet, .Yod, .Shin]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 30 ∧ verseTotal .Hebrew v1_6 = 2398 := ⟨rfl, rfl⟩

/-- Proverbs 15:1 (Pym 26, 1330). -/
def v1_7 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Nun, .He],
    [.Resh, .KafFinal],
    [.Yod, .Shin, .Yod, .Bet],
    [.Het, .Mem, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Ayin, .Tsadi, .Bet],
    [.Yod, .Ayin, .Lamed, .He],
    [.Alef, .PeFinal]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 26 ∧ verseTotal .Hebrew v1_7 = 1330 := ⟨rfl, rfl⟩

/-- Proverbs 15:2 (Pym 34, 2204). -/
def v1_8 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Tav, .Yod, .Tet, .Yod, .Bet],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Pe, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Bet, .Yod, .Ayin],
    [.Alef, .Vav, .Lamed, .Tav]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 34 ∧ verseTotal .Hebrew v1_8 = 2204 := ⟨rfl, rfl⟩

/-- Proverbs 15:3 (Pym 29, 1373). -/
def v1_9 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Pe, .Vav, .Tav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 29 ∧ verseTotal .Hebrew v1_9 = 1373 := ⟨rfl, rfl⟩

/-- Proverbs 15:4 (Pym 27, 1836). -/
def v1_10 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Pe, .Alef],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Ayin, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Samekh, .Lamed, .PeFinal],
    [.Bet, .He],
    [.Shin, .Bet, .Resh],
    [.Bet, .Resh, .Vav, .Het]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 27 ∧ verseTotal .Hebrew v1_10 = 1836 := ⟨rfl, rfl⟩

/-- Proverbs 15:5 (Pym 29, 2223). -/
def v1_11 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod, .Lamed],
    [.Yod, .Nun, .Alef, .TsadiFinal],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Shin, .Mem, .Resh],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Yod, .Ayin, .Resh, .MemFinal]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 29 ∧ verseTotal .Hebrew v1_11 = 2223 := ⟨rfl, rfl⟩

/-- Proverbs 15:6 (Pym 27, 3063). -/
def v1_12 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Het, .Samekh, .NunFinal],
    [.Resh, .Bet],
    [.Vav, .Bet, .Tav, .Bet, .Vav, .Alef, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Nun, .Ayin, .Kaf, .Resh, .Tav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 27 ∧ verseTotal .Hebrew v1_12 = 3063 := ⟨rfl, rfl⟩

/-- Proverbs 15:7 (Pym 29, 1914). -/
def v1_13 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tav, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Zayin, .Resh, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Lamed, .Bet],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 29 ∧ verseTotal .Hebrew v1_13 = 1914 := ⟨rfl, rfl⟩

/-- Proverbs 15:8 (Pym 32, 3369). -/
def v1_14 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Pe, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Resh, .Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 32 ∧ verseTotal .Hebrew v1_14 = 3369 := ⟨rfl, rfl⟩

/-- Proverbs 15:9 (Pym 28, 2245). -/
def v1_15 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Mem, .Resh, .Dalet, .PeFinal],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Yod, .Alef, .He, .Bet]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 28 ∧ verseTotal .Hebrew v1_15 = 2245 := ⟨rfl, rfl⟩

/-- Proverbs 15:10 (Pym 26, 2541). -/
def v1_16 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Samekh, .Resh],
    [.Resh, .Ayin],
    [.Lamed, .Ayin, .Zayin, .Bet],
    [.Alef, .Resh, .Het],
    [.Shin, .Vav, .Nun, .Alef],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 26 ∧ verseTotal .Hebrew v1_16 = 2541 := ⟨rfl, rfl⟩

/-- Proverbs 15:11 (Pym 31, 1145). -/
def v1_17 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Bet, .Dalet, .Vav, .NunFinal],
    [.Nun, .Gimel, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Lamed, .Bet, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 31 ∧ verseTotal .Hebrew v1_17 = 1145 := ⟨rfl, rfl⟩

/-- Proverbs 15:12 (Pym 26, 484). -/
def v1_18 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Alef, .He, .Bet],
    [.Lamed, .TsadiFinal],
    [.He, .Vav, .Kaf, .Het],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .KafFinal]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 26 ∧ verseTotal .Hebrew v1_18 = 484 := ⟨rfl, rfl⟩

/-- Proverbs 15:13 (Pym 28, 1483). -/
def v1_19 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Shin, .Mem, .Het],
    [.Yod, .Yod, .Tet, .Bet],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tsadi, .Bet, .Tav],
    [.Lamed, .Bet],
    [.Resh, .Vav, .Het],
    [.Nun, .Kaf, .Alef, .He]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 28 ∧ verseTotal .Hebrew v1_19 = 1483 := ⟨rfl, rfl⟩

/-- Proverbs 15:14 (Pym 31, 2064). -/
def v1_20 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Yod, .Bet, .Qof, .Shin],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Pe, .Nun, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Resh, .Ayin, .He],
    [.Alef, .Vav, .Lamed, .Tav]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 31 ∧ verseTotal .Hebrew v1_20 = 2064 := ⟨rfl, rfl⟩

/-- Proverbs 15:15 (Pym 26, 1814). -/
def v1_21 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Bet],
    [.Mem, .Shin, .Tav, .He],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 26 ∧ verseTotal .Hebrew v1_21 = 1814 := ⟨rfl, rfl⟩

/-- Proverbs 15:16 (Pym 30, 1424). -/
def v1_22 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Mem, .Ayin, .Tet],
    [.Bet, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Vav, .Tsadi, .Resh],
    [.Resh, .Bet],
    [.Vav, .Mem, .He, .Vav, .Mem, .He],
    [.Bet, .Vav]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 30 ∧ verseTotal .Hebrew v1_22 = 1424 := ⟨rfl, rfl⟩

/-- Proverbs 15:17 (Pym 32, 2280). -/
def v1_23 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Alef, .Resh, .Het, .Tav],
    [.Yod, .Resh, .Qof],
    [.Vav, .Alef, .He, .Bet, .He],
    [.Shin, .MemFinal],
    [.Mem, .Shin, .Vav, .Resh],
    [.Alef, .Bet, .Vav, .Samekh],
    [.Vav, .Shin, .Nun, .Alef, .He],
    [.Bet, .Vav]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 32 ∧ verseTotal .Hebrew v1_23 = 2280 := ⟨rfl, rfl⟩

/-- Proverbs 15:18 (Pym 30, 1681). -/
def v1_24 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .He],
    [.Yod, .Gimel, .Resh, .He],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Yod, .Shin, .Qof, .Yod, .Tet],
    [.Resh, .Yod, .Bet]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 30 ∧ verseTotal .Hebrew v1_24 = 1681 := ⟨rfl, rfl⟩

/-- Proverbs 15:19 (Pym 27, 2206). -/
def v1_25 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .Tsadi, .Lamed],
    [.Kaf, .Mem, .Shin, .Kaf, .Tav],
    [.Het, .Dalet, .Qof],
    [.Vav, .Alef, .Resh, .Het],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Lamed, .He]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 27 ∧ verseTotal .Hebrew v1_25 = 2206 := ⟨rfl, rfl⟩

/-- Proverbs 15:20 (Pym 26, 719). -/
def v1_26 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Alef, .Bet],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Vav, .Zayin, .He],
    [.Alef, .Mem, .Vav]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 26 ∧ verseTotal .Hebrew v1_26 = 719 := ⟨rfl, rfl⟩

/-- Proverbs 15:21 (Pym 30, 2870). -/
def v1_27 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Tav],
    [.Shin, .Mem, .Het, .He],
    [.Lamed, .Het, .Samekh, .Resh],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Yod, .Yod, .Shin, .Resh],
    [.Lamed, .Kaf, .Tav]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 30 ∧ verseTotal .Hebrew v1_27 = 2870 := ⟨rfl, rfl⟩

/-- Proverbs 15:22 (Pym 30, 2156). -/
def v1_28 : VerseOf .Hebrew := [
    [.He, .Pe, .Resh],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Samekh, .Vav, .Dalet],
    [.Vav, .Bet, .Resh, .Bet],
    [.Yod, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Qof, .Vav, .MemFinal]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 30 ∧ verseTotal .Hebrew v1_28 = 2156 := ⟨rfl, rfl⟩

/-- Proverbs 15:23 (Pym 29, 1709). -/
def v1_29 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Bet, .Mem, .Ayin, .Nun, .He],
    [.Pe, .Yod, .Vav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Mem, .He],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 29 ∧ verseTotal .Hebrew v1_29 = 1709 := ⟨rfl, rfl⟩

/-- Proverbs 15:24 (Pym 33, 1769). -/
def v1_30 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Het],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Tet, .He]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 33 ∧ verseTotal .Hebrew v1_30 = 1769 := ⟨rfl, rfl⟩

/-- Proverbs 15:25 (Pym 27, 845). -/
def v1_31 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Gimel, .Alef, .Yod, .MemFinal],
    [.Yod, .Samekh, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tsadi, .Bet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed, .Mem, .Nun, .He]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 27 ∧ verseTotal .Hebrew v1_31 = 845 := ⟨rfl, rfl⟩

/-- Proverbs 15:26 (Pym 30, 2611). -/
def v1_32 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Resh, .Ayin],
    [.Vav, .Tet, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Nun, .Ayin, .MemFinal]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 30 ∧ verseTotal .Hebrew v1_32 = 2611 := ⟨rfl, rfl⟩

/-- Proverbs 15:27 (Pym 27, 2324). -/
def v1_33 : VerseOf .Hebrew := [
    [.Ayin, .Kaf, .Resh],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Vav, .Tsadi, .Ayin],
    [.Bet, .Tsadi, .Ayin],
    [.Vav, .Shin, .Vav, .Nun, .Alef],
    [.Mem, .Tav, .Nun, .Tav],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 27 ∧ verseTotal .Hebrew v1_33 = 2324 := ⟨rfl, rfl⟩

/-- Proverbs 15:28 (Pym 31, 2299). -/
def v1_34 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .He, .Gimel, .He],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav],
    [.Vav, .Pe, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Bet, .Yod, .Ayin],
    [.Resh, .Ayin, .Vav, .Tav]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 31 ∧ verseTotal .Hebrew v1_34 = 2299 := ⟨rfl, rfl⟩

/-- Proverbs 15:29 (Pym 29, 2590). -/
def v1_35 : VerseOf .Hebrew := [
    [.Resh, .Het, .Vav, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Tav, .Pe, .Lamed, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 29 ∧ verseTotal .Hebrew v1_35 = 2590 := ⟨rfl, rfl⟩

/-- Proverbs 15:30 (Pym 31, 2214). -/
def v1_36 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Vav, .Resh],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Lamed, .Bet],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Tav, .Dalet, .Shin, .NunFinal],
    [.Ayin, .Tsadi, .MemFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 31 ∧ verseTotal .Hebrew v1_36 = 2214 := ⟨rfl, rfl⟩

/-- Proverbs 15:31 (Pym 29, 2682). -/
def v1_37 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .NunFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Tav, .Lamed, .Yod, .NunFinal]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 29 ∧ verseTotal .Hebrew v1_37 = 2682 := ⟨rfl, rfl⟩

/-- Proverbs 15:32 (Pym 32, 2654). -/
def v1_38 : VerseOf .Hebrew := [
    [.Pe, .Vav, .Resh, .Ayin],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Mem, .Vav, .Alef, .Samekh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Shin, .Vav, .Mem, .Ayin],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Qof, .Vav, .Nun, .He],
    [.Lamed, .Bet]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 32 ∧ verseTotal .Hebrew v1_38 = 2654 := ⟨rfl, rfl⟩

/-- Proverbs 15:33 (Pym 29, 1355). -/
def v1_39 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Ayin, .Nun, .Vav, .He]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 29 ∧ verseTotal .Hebrew v1_39 = 1355 := ⟨rfl, rfl⟩

/-- Proverbs 16:1 (Pym 25, 1070). -/
def v1_40 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Mem, .Ayin, .Resh, .Kaf, .Yod],
    [.Lamed, .Bet],
    [.Vav, .Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Nun, .He],
    [.Lamed, .Shin, .Vav, .NunFinal]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 25 ∧ verseTotal .Hebrew v1_40 = 1070 := ⟨rfl, rfl⟩

/-- Proverbs 16:2 (Pym 30, 1892). -/
def v1_41 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Zayin, .KafFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Kaf, .NunFinal],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 30 ∧ verseTotal .Hebrew v1_41 = 1892 := ⟨rfl, rfl⟩

/-- Proverbs 16:3 (Pym 25, 1402). -/
def v1_42 : VerseOf .Hebrew := [
    [.Gimel, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Yod, .Kaf, .Nun, .Vav],
    [.Mem, .Het, .Shin, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 25 ∧ verseTotal .Hebrew v1_42 = 1402 := ⟨rfl, rfl⟩

/-- Proverbs 16:4 (Pym 28, 1437). -/
def v1_43 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Ayin, .Nun, .He, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 28 ∧ verseTotal .Hebrew v1_43 = 1437 := ⟨rfl, rfl⟩

/-- Proverbs 16:5 (Pym 27, 1250). -/
def v1_44 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .He],
    [.Lamed, .Bet],
    [.Yod, .Dalet],
    [.Lamed, .Yod, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 27 ∧ verseTotal .Hebrew v1_44 = 1250 := ⟨rfl, rfl⟩

/-- Proverbs 16:6 (Pym 31, 2178). -/
def v1_45 : VerseOf .Hebrew := [
    [.Bet, .Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Resh, .Ayin]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 31 ∧ verseTotal .Hebrew v1_45 = 2178 := ⟨rfl, rfl⟩

/-- Proverbs 16:7 (Pym 31, 2134). -/
def v1_46 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Vav],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 31 ∧ verseTotal .Hebrew v1_46 = 2134 := ⟨rfl, rfl⟩

/-- Proverbs 16:8 (Pym 27, 1856). -/
def v1_47 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Mem, .Ayin, .Tet],
    [.Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Mem, .Resh, .Bet],
    [.Tav, .Bet, .Vav, .Alef, .Vav, .Tav],
    [.Bet, .Lamed, .Alef],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 27 ∧ verseTotal .Hebrew v1_47 = 1856 := ⟨rfl, rfl⟩

/-- Proverbs 16:9 (Pym 26, 919). -/
def v1_48 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Het, .Shin, .Bet],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Tsadi, .Ayin, .Dalet, .Vav]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 26 ∧ verseTotal .Hebrew v1_48 = 919 := ⟨rfl, rfl⟩

/-- Proverbs 16:10 (Pym 26, 1888). -/
def v1_49 : VerseOf .Hebrew := [
    [.Qof, .Samekh, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Ayin, .Lamed],
    [.Pe, .Yod, .Vav]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 26 ∧ verseTotal .Hebrew v1_49 = 1888 := ⟨rfl, rfl⟩

/-- Proverbs 16:11 (Pym 32, 1393). -/
def v1_50 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Samekh],
    [.Vav, .Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Bet, .Nun, .Yod],
    [.Kaf, .Yod, .Samekh]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 32 ∧ verseTotal .Hebrew v1_50 = 1393 := ⟨rfl, rfl⟩

/-- Proverbs 16:12 (Pym 31, 2762). -/
def v1_51 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Kaf, .Yod],
    [.Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Yod, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Samekh, .Alef]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 31 ∧ verseTotal .Hebrew v1_51 = 2762 := ⟨rfl, rfl⟩

/-- Proverbs 16:13 (Pym 29, 2260). -/
def v1_52 : VerseOf .Hebrew := [
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Shin, .Pe, .Tav, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Alef, .He, .Bet]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 29 ∧ verseTotal .Hebrew v1_52 = 2260 := ⟨rfl, rfl⟩

/-- Proverbs 16:14 (Pym 27, 1835). -/
def v1_53 : VerseOf .Hebrew := [
    [.Het, .Mem, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Kaf, .Pe, .Resh, .Nun, .He]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 27 ∧ verseTotal .Hebrew v1_53 = 1835 := ⟨rfl, rfl⟩

/-- Proverbs 16:15 (Pym 28, 1433). -/
def v1_54 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav, .Resh],
    [.Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Resh, .Tsadi, .Vav, .Nun, .Vav],
    [.Kaf, .Ayin, .Bet],
    [.Mem, .Lamed, .Qof, .Vav, .Shin]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 28 ∧ verseTotal .Hebrew v1_54 = 1433 := ⟨rfl, rfl⟩

/-- Proverbs 16:16 (Pym 34, 1723). -/
def v1_55 : VerseOf .Hebrew := [
    [.Qof, .Nun, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .He],
    [.Tet, .Vav, .Bet],
    [.Mem, .Het, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Qof, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Nun, .He],
    [.Nun, .Bet, .Het, .Resh],
    [.Mem, .Kaf, .Samekh, .PeFinal]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 34 ∧ verseTotal .Hebrew v1_55 = 1723 := ⟨rfl, rfl⟩

/-- Proverbs 16:17 (Pym 29, 3212). -/
def v1_56 : VerseOf .Hebrew := [
    [.Mem, .Samekh, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Resh, .Ayin],
    [.Shin, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Nun, .Tsadi, .Resh],
    [.Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 29 ∧ verseTotal .Hebrew v1_56 = 3212 := ⟨rfl, rfl⟩

/-- Proverbs 16:18 (Pym 27, 1538). -/
def v1_57 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Bet, .Resh],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Shin, .Lamed, .Vav, .NunFinal],
    [.Gimel, .Bet, .He],
    [.Resh, .Vav, .Het]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 27 ∧ verseTotal .Hebrew v1_57 = 1538 := ⟨rfl, rfl⟩

/-- Proverbs 16:19 (Pym 29, 2215). -/
def v1_58 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Shin, .Pe, .Lamed],
    [.Resh, .Vav, .Het],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Qof],
    [.Shin, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Yod, .MemFinal]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 29 ∧ verseTotal .Hebrew v1_58 = 2215 := ⟨rfl, rfl⟩

/-- Proverbs 16:20 (Pym 32, 1440). -/
def v1_59 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Tet, .Vav, .Bet],
    [.Vav, .Bet, .Vav, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh, .Yod, .Vav]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 32 ∧ verseTotal .Hebrew v1_59 = 1440 := ⟨rfl, rfl⟩

/-- Proverbs 16:21 (Pym 30, 2223). -/
def v1_60 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Yod, .Qof, .Resh, .Alef],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Vav, .Mem, .Tav, .Qof],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Lamed, .Qof, .Het]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 30 ∧ verseTotal .Hebrew v1_60 = 2223 := ⟨rfl, rfl⟩

/-- Proverbs 16:22 (Pym 30, 1718). -/
def v1_61 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Resh],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Vav, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Lamed, .Tav]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 30 ∧ verseTotal .Hebrew v1_61 = 1718 := ⟨rfl, rfl⟩

/-- Proverbs 16:23 (Pym 29, 1771). -/
def v1_62 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Shin, .Kaf, .Yod, .Lamed],
    [.Pe, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Lamed, .Qof, .Het]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 29 ∧ verseTotal .Hebrew v1_62 = 1771 := ⟨rfl, rfl⟩

/-- Proverbs 16:24 (Pym 30, 2456). -/
def v1_63 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .PeFinal],
    [.Dalet, .Bet, .Shin],
    [.Alef, .Mem, .Resh, .Yod],
    [.Nun, .Ayin, .MemFinal],
    [.Mem, .Tav, .Vav, .Qof],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Vav, .Mem, .Resh, .Pe, .Alef],
    [.Lamed, .Ayin, .Tsadi, .MemFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 30 ∧ verseTotal .Hebrew v1_63 = 2456 := ⟨rfl, rfl⟩

/-- Proverbs 16:25 (Pym 29, 2835). -/
def v1_64 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 29 ∧ verseTotal .Hebrew v1_64 = 2835 := ⟨rfl, rfl⟩

/-- Proverbs 16:26 (Pym 25, 1099). -/
def v1_65 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin],
    [.Ayin, .Mem, .Lamed],
    [.Ayin, .Mem, .Lamed, .He],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Kaf, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Pe, .Yod, .He, .Vav]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 25 ∧ verseTotal .Hebrew v1_65 = 1099 := ⟨rfl, rfl⟩

/-- Proverbs 16:27 (Pym 29, 2868). -/
def v1_66 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Kaf, .Resh, .He],
    [.Resh, .Ayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Kaf, .Alef, .Shin],
    [.Tsadi, .Resh, .Bet, .Tav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 29 ∧ verseTotal .Hebrew v1_66 = 2868 := ⟨rfl, rfl⟩

/-- Proverbs 16:28 (Pym 31, 2430). -/
def v1_67 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav],
    [.Yod, .Shin, .Lamed, .Het],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Vav, .Nun, .Resh, .Gimel, .NunFinal],
    [.Mem, .Pe, .Resh, .Yod, .Dalet],
    [.Alef, .Lamed, .Vav, .PeFinal]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 31 ∧ verseTotal .Hebrew v1_67 = 2430 := ⟨rfl, rfl⟩

/-- Proverbs 16:29 (Pym 30, 1552). -/
def v1_68 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .Samekh],
    [.Yod, .Pe, .Tav, .He],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .He, .Vav, .Lamed, .Yod, .Kaf, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 30 ∧ verseTotal .Hebrew v1_68 = 1552 := ⟨rfl, rfl⟩

/-- Proverbs 16:30 (Pym 32, 3078). -/
def v1_69 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Het, .Shin, .Bet],
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav],
    [.Qof, .Resh, .TsadiFinal],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Kaf, .Lamed, .He],
    [.Resh, .Ayin, .He]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 32 ∧ verseTotal .Hebrew v1_69 = 3078 := ⟨rfl, rfl⟩

/-- Proverbs 16:31 (Pym 25, 3033). -/
def v1_70 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .Resh, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Shin, .Yod, .Bet, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Tav, .Mem, .Tsadi, .Alef]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 25 ∧ verseTotal .Hebrew v1_70 = 3033 := ⟨rfl, rfl⟩

/-- Proverbs 16:32 (Pym 31, 1592). -/
def v1_71 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Mem, .Gimel, .Bet, .Vav, .Resh],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .Resh, .Vav, .Het, .Vav],
    [.Mem, .Lamed, .Kaf, .Dalet],
    [.Ayin, .Yod, .Resh]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 31 ∧ verseTotal .Hebrew v1_71 = 1592 := ⟨rfl, rfl⟩

/-- Proverbs 16:33 (Pym 28, 1377). -/
def v1_72 : VerseOf .Hebrew := [
    [.Bet, .Het, .Yod, .Qof],
    [.Yod, .Vav, .Tet, .Lamed],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Vav, .Mem, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Vav]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 28 ∧ verseTotal .Hebrew v1_72 = 1377 := ⟨rfl, rfl⟩

/-- Proverbs 17:1 (Pym 30, 1828). -/
def v1_73 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Pe, .Tav],
    [.Het, .Resh, .Bet, .He],
    [.Vav, .Shin, .Lamed, .Vav, .He],
    [.Bet, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Alef],
    [.Zayin, .Bet, .Het, .Yod],
    [.Resh, .Yod, .Bet]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 30 ∧ verseTotal .Hebrew v1_73 = 1828 := ⟨rfl, rfl⟩

/-- Proverbs 17:2 (Pym 36, 1996). -/
def v1_74 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Yod, .Mem, .Shin, .Lamed],
    [.Bet, .Bet, .NunFinal],
    [.Mem, .Bet, .Yod, .Shin],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Yod, .Het, .Lamed, .Qof],
    [.Nun, .Het, .Lamed, .He]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 36 ∧ verseTotal .Hebrew v1_74 = 1996 := ⟨rfl, rfl⟩

/-- Proverbs 17:3 (Pym 28, 1406). -/
def v1_75 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Resh, .PeFinal],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Vav, .Resh],
    [.Lamed, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Het, .NunFinal],
    [.Lamed, .Bet, .Vav, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 28 ∧ verseTotal .Hebrew v1_75 = 1406 := ⟨rfl, rfl⟩

/-- Proverbs 17:4 (Pym 32, 3303). -/
def v1_76 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Ayin],
    [.Mem, .Qof, .Shin, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Shin, .Qof, .Resh],
    [.Mem, .Zayin, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.He, .Vav, .Tav]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 32 ∧ verseTotal .Hebrew v1_76 = 3303 := ⟨rfl, rfl⟩

/-- Proverbs 17:5 (Pym 26, 1891). -/
def v1_77 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Gimel],
    [.Lamed, .Resh, .Shin],
    [.Het, .Resh, .PeFinal],
    [.Ayin, .Shin, .He, .Vav],
    [.Shin, .Mem, .Het],
    [.Lamed, .Alef, .Yod, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 26 ∧ verseTotal .Hebrew v1_77 = 1891 := ⟨rfl, rfl⟩

/-- Proverbs 17:6 (Pym 31, 2688). -/
def v1_78 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .Resh, .Tav],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 31 ∧ verseTotal .Hebrew v1_78 = 2688 := ⟨rfl, rfl⟩

/-- Proverbs 17:7 (Pym 31, 3182). -/
def v1_79 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Alef, .Vav, .He],
    [.Lamed, .Nun, .Bet, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Yod, .Tav, .Resh],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Lamed, .Nun, .Dalet, .Yod, .Bet],
    [.Shin, .Pe, .Tav],
    [.Shin, .Qof, .Resh]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 31 ∧ verseTotal .Hebrew v1_79 = 3182 := ⟨rfl, rfl⟩

/-- Proverbs 17:8 (Pym 35, 1785). -/
def v1_80 : VerseOf .Hebrew := [
    [.Alef, .Bet, .NunFinal],
    [.Het, .NunFinal],
    [.He, .Shin, .Het, .Dalet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Nun, .He],
    [.Yod, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 35 ∧ verseTotal .Hebrew v1_80 = 1785 := ⟨rfl, rfl⟩

/-- Proverbs 17:9 (Pym 32, 2050). -/
def v1_81 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Samekh, .He],
    [.Pe, .Shin, .Ayin],
    [.Mem, .Bet, .Qof, .Shin],
    [.Alef, .He, .Bet, .He],
    [.Vav, .Shin, .Nun, .He],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Mem, .Pe, .Resh, .Yod, .Dalet],
    [.Alef, .Lamed, .Vav, .PeFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 32 ∧ verseTotal .Hebrew v1_81 = 2050 := ⟨rfl, rfl⟩

/-- Proverbs 17:10 (Pym 24, 1827). -/
def v1_82 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Gimel, .Ayin, .Resh, .He],
    [.Bet, .Mem, .Bet, .Yod, .NunFinal],
    [.Mem, .He, .Kaf, .Vav, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Mem, .Alef, .He]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 24 ∧ verseTotal .Hebrew v1_82 = 1827 := ⟨rfl, rfl⟩

/-- Proverbs 17:11 (Pym 27, 1644). -/
def v1_83 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Mem, .Resh, .Yod],
    [.Yod, .Bet, .Qof, .Shin],
    [.Resh, .Ayin],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Kaf, .Zayin, .Resh, .Yod],
    [.Yod, .Shin, .Lamed, .Het],
    [.Bet, .Vav]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 27 ∧ verseTotal .Hebrew v1_83 = 1644 := ⟨rfl, rfl⟩

/-- Proverbs 17:12 (Pym 27, 1666). -/
def v1_84 : VerseOf .Hebrew := [
    [.Pe, .Gimel, .Vav, .Shin],
    [.Dalet, .Bet],
    [.Shin, .Kaf, .Vav, .Lamed],
    [.Bet, .Alef, .Yod, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Bet, .Alef, .Vav, .Lamed, .Tav, .Vav]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 27 ∧ verseTotal .Hebrew v1_84 = 1666 := ⟨rfl, rfl⟩

/-- Proverbs 17:13 (Pym 28, 2971). -/
def v1_85 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Yod, .Bet],
    [.Resh, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Yod, .Shin],
    [.Resh, .Ayin, .He],
    [.Mem, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 28 ∧ verseTotal .Hebrew v1_85 = 2971 := ⟨rfl, rfl⟩

/-- Proverbs 17:14 (Pym 34, 2662). -/
def v1_86 : VerseOf .Hebrew := [
    [.Pe, .Vav, .Tet, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Tav, .Gimel, .Lamed, .Ayin],
    [.He, .Resh, .Yod, .Bet],
    [.Nun, .Tet, .Vav, .Shin]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 34 ∧ verseTotal .Hebrew v1_86 = 2662 := ⟨rfl, rfl⟩

/-- Proverbs 17:15 (Pym 34, 2996). -/
def v1_87 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Dalet, .Yod, .Qof],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Mem, .Resh, .Shin, .Yod, .Ayin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 34 ∧ verseTotal .Hebrew v1_87 = 2996 := ⟨rfl, rfl⟩

/-- Proverbs 17:16 (Pym 31, 1239). -/
def v1_88 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Mem, .Het, .Yod, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Lamed, .Qof, .Nun, .Vav, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Lamed, .Bet],
    [.Alef, .Yod, .NunFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 31 ∧ verseTotal .Hebrew v1_88 = 1239 := ⟨rfl, rfl⟩

/-- Proverbs 17:17 (Pym 22, 1195). -/
def v1_89 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Alef, .He, .Bet],
    [.He, .Resh, .Ayin],
    [.Vav, .Alef, .Het],
    [.Lamed, .Tsadi, .Resh, .He],
    [.Yod, .Vav, .Lamed, .Dalet]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 22 ∧ verseTotal .Hebrew v1_89 = 1195 := ⟨rfl, rfl⟩

/-- Proverbs 17:18 (Pym 29, 2021). -/
def v1_90 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet],
    [.Tav, .Vav, .Qof, .Ayin],
    [.Kaf, .PeFinal],
    [.Ayin, .Resh, .Bet],
    [.Ayin, .Resh, .Bet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 29 ∧ verseTotal .Hebrew v1_90 = 2021 := ⟨rfl, rfl⟩

/-- Proverbs 17:19 (Pym 28, 2099). -/
def v1_91 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet],
    [.Pe, .Shin, .Ayin],
    [.Alef, .He, .Bet],
    [.Mem, .Tsadi, .He],
    [.Mem, .Gimel, .Bet, .Yod, .He],
    [.Pe, .Tav, .Het, .Vav],
    [.Mem, .Bet, .Qof, .Shin],
    [.Shin, .Bet, .Resh]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 28 ∧ verseTotal .Hebrew v1_91 = 2099 := ⟨rfl, rfl⟩

/-- Proverbs 17:20 (Pym 33, 1649). -/
def v1_92 : VerseOf .Hebrew := [
    [.Ayin, .Qof, .Shin],
    [.Lamed, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Tet, .Vav, .Bet],
    [.Vav, .Nun, .He, .Pe, .KafFinal],
    [.Bet, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Bet, .Resh, .Ayin, .He]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 33 ∧ verseTotal .Hebrew v1_92 = 1649 := ⟨rfl, rfl⟩

/-- Proverbs 17:21 (Pym 27, 1134). -/
def v1_93 : VerseOf .Hebrew := [
    [.Yod, .Lamed, .Dalet],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Lamed, .Tav, .Vav, .Gimel, .He],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Het],
    [.Alef, .Bet, .Yod],
    [.Nun, .Bet, .Lamed]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 27 ∧ verseTotal .Hebrew v1_93 = 1134 := ⟨rfl, rfl⟩

/-- Proverbs 17:22 (Pym 27, 1675). -/
def v1_94 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Shin, .Mem, .Het],
    [.Yod, .Yod, .Tet, .Bet],
    [.Gimel, .He, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.Nun, .Kaf, .Alef, .He],
    [.Tav, .Yod, .Bet, .Shin],
    [.Gimel, .Resh, .MemFinal]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 27 ∧ verseTotal .Hebrew v1_94 = 1675 := ⟨rfl, rfl⟩

/-- Proverbs 17:23 (Pym 27, 2652). -/
def v1_95 : VerseOf .Hebrew := [
    [.Shin, .Het, .Dalet],
    [.Mem, .Het, .Yod, .Qof],
    [.Resh, .Shin, .Ayin],
    [.Yod, .Qof, .Het],
    [.Lamed, .He, .Tet, .Vav, .Tav],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 27 ∧ verseTotal .Hebrew v1_95 = 2652 := ⟨rfl, rfl⟩

/-- Proverbs 17:24 (Pym 29, 1470). -/
def v1_96 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Bet, .Qof, .Tsadi, .He],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 29 ∧ verseTotal .Hebrew v1_96 = 1470 := ⟨rfl, rfl⟩

/-- Proverbs 17:25 (Pym 25, 1143). -/
def v1_97 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .Samekh],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Bet, .NunFinal],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Mem, .Mem, .Resh],
    [.Lamed, .Yod, .Vav, .Lamed, .Dalet, .Tav, .Vav]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 25 ∧ verseTotal .Hebrew v1_97 = 1143 := ⟨rfl, rfl⟩

/-- Proverbs 17:26 (Pym 32, 1938). -/
def v1_98 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Ayin, .Nun, .Vav, .Shin],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 32 ∧ verseTotal .Hebrew v1_98 = 1938 := ⟨rfl, rfl⟩

/-- Proverbs 17:27 (Pym 30, 2449). -/
def v1_99 : VerseOf .Hebrew := [
    [.Het, .Vav, .Shin, .KafFinal],
    [.Alef, .Mem, .Resh, .Yod, .Vav],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Qof, .Resh],
    [.Resh, .Vav, .Het],
    [.Alef, .Yod, .Shin],
    [.Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 30 ∧ verseTotal .Hebrew v1_99 = 2449 := ⟨rfl, rfl⟩

/-- Proverbs 17:28 (Pym 30, 1990). -/
def v1_100 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Mem, .Het, .Resh, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Het, .Shin, .Bet],
    [.Alef, .Tet, .MemFinal],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Nun, .Bet, .Vav, .NunFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 30 ∧ verseTotal .Hebrew v1_100 = 1990 := ⟨rfl, rfl⟩

/-- Proverbs 18:1 (Pym 26, 2474). -/
def v1_101 : VerseOf .Hebrew := [
    [.Lamed, .Tav, .Alef, .Vav, .He],
    [.Yod, .Bet, .Qof, .Shin],
    [.Nun, .Pe, .Resh, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Tav, .Vav, .Shin, .Yod, .He],
    [.Yod, .Tav, .Gimel, .Lamed, .Ayin]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 26 ∧ verseTotal .Hebrew v1_101 = 2474 := ⟨rfl, rfl⟩

/-- Proverbs 18:2 (Pym 30, 1759). -/
def v1_102 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Bet, .Tav, .Bet, .Vav, .Nun, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .He, .Tav, .Gimel, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Vav]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 30 ∧ verseTotal .Hebrew v1_102 = 1759 := ⟨rfl, rfl⟩

/-- Proverbs 18:3 (Pym 25, 1237). -/
def v1_103 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Vav, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Bet, .Alef],
    [.Gimel, .MemFinal],
    [.Bet, .Vav, .Zayin],
    [.Vav, .Ayin, .MemFinal],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Het, .Resh, .Pe, .He]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 25 ∧ verseTotal .Hebrew v1_103 = 1237 := ⟨rfl, rfl⟩

/-- Proverbs 18:4 (Pym 31, 1596). -/
def v1_104 : VerseOf .Hebrew := [
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Pe, .Yod],
    [.Alef, .Yod, .Shin],
    [.Nun, .Het, .Lamed],
    [.Nun, .Bet, .Ayin],
    [.Mem, .Qof, .Vav, .Resh],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 31 ∧ verseTotal .Hebrew v1_104 = 1596 := ⟨rfl, rfl⟩

/-- Proverbs 18:5 (Pym 28, 2544). -/
def v1_105 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Lamed, .He, .Tet, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 28 ∧ verseTotal .Hebrew v1_105 = 2544 := ⟨rfl, rfl⟩

/-- Proverbs 18:6 (Pym 31, 2107). -/
def v1_106 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tav, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Resh, .Yod, .Bet],
    [.Vav, .Pe, .Yod, .Vav],
    [.Lamed, .Mem, .He, .Lamed, .Mem, .Vav, .Tav],
    [.Yod, .Qof, .Resh, .Alef]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 31 ∧ verseTotal .Hebrew v1_106 = 2107 := ⟨rfl, rfl⟩

/-- Proverbs 18:7 (Pym 26, 2383). -/
def v1_107 : VerseOf .Hebrew := [
    [.Pe, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Mem, .Het, .Tav, .He],
    [.Lamed, .Vav],
    [.Vav, .Shin, .Pe, .Tav, .Yod, .Vav],
    [.Mem, .Vav, .Qof, .Shin],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 26 ∧ verseTotal .Hebrew v1_107 = 2383 := ⟨rfl, rfl⟩

/-- Proverbs 18:8 (Pym 30, 1658). -/
def v1_108 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Resh, .Gimel, .NunFinal],
    [.Kaf, .Mem, .Tav, .Lamed, .He, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Het, .Dalet, .Resh, .Yod],
    [.Bet, .Tet, .NunFinal]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 30 ∧ verseTotal .Hebrew v1_108 = 1658 := ⟨rfl, rfl⟩

/-- Proverbs 18:9 (Pym 28, 2178). -/
def v1_109 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Mem, .Tav, .Resh, .Pe, .He],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Alef, .Het],
    [.He, .Vav, .Alef],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Mem, .Shin, .Het, .Yod, .Tav]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 28 ∧ verseTotal .Hebrew v1_109 = 2178 := ⟨rfl, rfl⟩

/-- Proverbs 18:10 (Pym 27, 1399). -/
def v1_110 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Zayin],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Vav],
    [.Yod, .Resh, .Vav, .TsadiFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Nun, .Shin, .Gimel, .Bet]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 27 ∧ verseTotal .Hebrew v1_110 = 1399 := ⟨rfl, rfl⟩

/-- Proverbs 18:11 (Pym 32, 2657). -/
def v1_111 : VerseOf .Hebrew := [
    [.He, .Vav, .NunFinal],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Qof, .Resh, .Yod, .Tav],
    [.Ayin, .Zayin, .Vav],
    [.Vav, .Kaf, .Het, .Vav, .Mem, .He],
    [.Nun, .Shin, .Gimel, .Bet, .He],
    [.Bet, .Mem, .Shin, .Kaf, .Yod, .Tav, .Vav]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 32 ∧ verseTotal .Hebrew v1_111 = 2657 := ⟨rfl, rfl⟩

/-- Proverbs 18:12 (Pym 29, 1374). -/
def v1_112 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Bet, .Resh],
    [.Yod, .Gimel, .Bet, .He],
    [.Lamed, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Ayin, .Nun, .Vav, .He]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 29 ∧ verseTotal .Hebrew v1_112 = 1374 := ⟨rfl, rfl⟩

/-- Proverbs 18:13 (Pym 29, 1819). -/
def v1_113 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Yod, .Bet],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Vav, .Lamed, .Tav],
    [.He, .Yod, .Alef],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Lamed, .Mem, .He]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 29 ∧ verseTotal .Hebrew v1_113 = 1819 := ⟨rfl, rfl⟩

/-- Proverbs 18:14 (Pym 31, 1436). -/
def v1_114 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het],
    [.Alef, .Yod, .Shin],
    [.Yod, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Mem, .Het, .Lamed, .He, .Vav],
    [.Vav, .Resh, .Vav, .Het],
    [.Nun, .Kaf, .Alef, .He],
    [.Mem, .Yod],
    [.Yod, .Shin, .Alef, .Nun, .He]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 31 ∧ verseTotal .Hebrew v1_114 = 1436 := ⟨rfl, rfl⟩

/-- Proverbs 18:15 (Pym 29, 2237). -/
def v1_115 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Yod, .Qof, .Nun, .He],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Alef, .Zayin, .NunFinal],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Tav, .Bet, .Qof, .Shin],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 29 ∧ verseTotal .Hebrew v1_115 = 2237 := ⟨rfl, rfl⟩

/-- Proverbs 18:16 (Pym 28, 1188). -/
def v1_116 : VerseOf .Hebrew := [
    [.Mem, .Tav, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Resh, .Het, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Nun, .Het, .Nun, .Vav]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 28 ∧ verseTotal .Hebrew v1_116 = 1188 := ⟨rfl, rfl⟩

/-- Proverbs 18:17 (Pym 27, 1600). -/
def v1_117 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Bet, .Vav],
    [.Yod, .Bet, .Alef],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Het, .Qof, .Resh, .Vav]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 27 ∧ verseTotal .Hebrew v1_117 = 1600 := ⟨rfl, rfl⟩

/-- Proverbs 18:18 (Pym 31, 1748). -/
def v1_118 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .Tav],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Pe, .Resh, .Yod, .Dalet]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 31 ∧ verseTotal .Hebrew v1_118 = 1748 := ⟨rfl, rfl⟩

/-- Proverbs 18:19 (Pym 30, 2029). -/
def v1_119 : VerseOf .Hebrew := [
    [.Alef, .Het],
    [.Nun, .Pe, .Shin, .Ayin],
    [.Mem, .Qof, .Resh, .Yod, .Tav],
    [.Ayin, .Zayin],
    [.Vav, .Mem, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Resh, .Yod, .Het],
    [.Alef, .Resh, .Mem, .Vav, .NunFinal]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 30 ∧ verseTotal .Hebrew v1_119 = 2029 := ⟨rfl, rfl⟩

/-- Proverbs 18:20 (Pym 31, 3557). -/
def v1_120 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Resh, .Yod],
    [.Pe, .Yod],
    [.Alef, .Yod, .Shin],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Bet, .Tet, .Nun, .Vav],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Yod, .Shin, .Bet, .Ayin]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 31 ∧ verseTotal .Hebrew v1_120 = 3557 := ⟨rfl, rfl⟩

/-- Proverbs 18:21 (Pym 29, 1307). -/
def v1_121 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Tav],
    [.Vav, .Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Vav, .Alef, .He, .Bet, .Yod, .He],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Pe, .Resh, .Yod, .He]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 29 ∧ verseTotal .Hebrew v1_121 = 1307 := ⟨rfl, rfl⟩

/-- Proverbs 18:22 (Pym 25, 1193). -/
def v1_122 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Alef],
    [.Alef, .Shin, .He],
    [.Mem, .Tsadi, .Alef],
    [.Tet, .Vav, .Bet],
    [.Vav, .Yod, .Pe, .Qof],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Yod, .He, .Vav, .He]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 25 ∧ verseTotal .Hebrew v1_122 = 1193 := ⟨rfl, rfl⟩

/-- Proverbs 18:23 (Pym 26, 2484). -/
def v1_123 : VerseOf .Hebrew := [
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Resh, .Shin],
    [.Vav, .Ayin, .Shin, .Yod, .Resh],
    [.Yod, .Ayin, .Nun, .He],
    [.Ayin, .Zayin, .Vav, .Tav]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 26 ∧ verseTotal .Hebrew v1_123 = 2484 := ⟨rfl, rfl⟩

/-- Proverbs 18:24 (Pym 25, 1885). -/
def v1_124 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .He, .Tav, .Resh, .Ayin, .Ayin],
    [.Vav, .Yod, .Shin],
    [.Alef, .He, .Bet],
    [.Dalet, .Bet, .Qof],
    [.Mem, .Alef, .Het]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 25 ∧ verseTotal .Hebrew v1_124 = 1885 := ⟨rfl, rfl⟩

/-- Proverbs 19:1 (Pym 30, 2470). -/
def v1_125 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Resh, .Shin],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Bet, .Tav, .Mem, .Vav],
    [.Mem, .Ayin, .Qof, .Shin],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .Samekh, .Yod, .Lamed]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 30 ∧ verseTotal .Hebrew v1_125 = 2470 := ⟨rfl, rfl⟩

/-- Proverbs 19:2 (Pym 29, 1434). -/
def v1_126 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Lamed, .Alef],
    [.Dalet, .Ayin, .Tav],
    [.Nun, .Pe, .Shin],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .TsadiFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Het, .Vav, .Tet, .Alef]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 29 ∧ verseTotal .Hebrew v1_126 = 1434 := ⟨rfl, rfl⟩

/-- Proverbs 19:3 (Pym 29, 1619). -/
def v1_127 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Samekh, .Lamed, .PeFinal],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Zayin, .Ayin, .PeFinal],
    [.Lamed, .Bet, .Vav]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 29 ∧ verseTotal .Hebrew v1_127 = 1619 := ⟨rfl, rfl⟩

/-- Proverbs 19:4 (Pym 27, 1448). -/
def v1_128 : VerseOf .Hebrew := [
    [.He, .Vav, .NunFinal],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Dalet, .Lamed],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Yod, .Pe, .Resh, .Dalet]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 27 ∧ verseTotal .Hebrew v1_128 = 1448 := ⟨rfl, rfl⟩

/-- Proverbs 19:5 (Pym 29, 1233). -/
def v1_129 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Vav, .Yod, .Pe, .Yod, .Het],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 29 ∧ verseTotal .Hebrew v1_129 = 1233 := ⟨rfl, rfl⟩

/-- Proverbs 19:6 (Pym 28, 1674). -/
def v1_130 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Het, .Lamed, .Vav],
    [.Pe, .Nun, .Yod],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Resh, .Ayin],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Mem, .Tav, .NunFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 28 ∧ verseTotal .Hebrew v1_130 = 1674 := ⟨rfl, rfl⟩

/-- Proverbs 19:7 (Pym 43, 2509). -/
def v1_131 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod],
    [.Resh, .Shin],
    [.Shin, .Nun, .Alef, .He, .Vav],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Resh, .Het, .Qof, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Resh, .Dalet, .PeFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Mem, .He]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 43 ∧ verseTotal .Hebrew v1_131 = 2509 := ⟨rfl, rfl⟩

/-- Proverbs 19:8 (Pym 27, 1812). -/
def v1_132 : VerseOf .Hebrew := [
    [.Qof, .Nun, .He],
    [.Lamed, .Bet],
    [.Alef, .He, .Bet],
    [.Nun, .Pe, .Shin, .Vav],
    [.Shin, .Mem, .Resh],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 27 ∧ verseTotal .Hebrew v1_132 = 1812 := ⟨rfl, rfl⟩

/-- Proverbs 19:9 (Pym 27, 1130). -/
def v1_133 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Vav, .Yod, .Pe, .Yod, .Het],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.Yod, .Alef, .Bet, .Dalet]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 27 ∧ verseTotal .Hebrew v1_133 = 1130 := ⟨rfl, rfl⟩

/-- Proverbs 19:10 (Pym 32, 1911). -/
def v1_134 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Alef, .Vav, .He],
    [.Lamed, .Kaf, .Samekh, .Yod, .Lamed],
    [.Tav, .Ayin, .Nun, .Vav, .Gimel],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Mem, .Shin, .Lamed],
    [.Bet, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 32 ∧ verseTotal .Hebrew v1_134 = 1911 := ⟨rfl, rfl⟩

/-- Proverbs 19:11 (Pym 29, 2633). -/
def v1_135 : VerseOf .Hebrew := [
    [.Shin, .Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Alef, .Resh, .Yod, .KafFinal],
    [.Alef, .Pe, .Vav],
    [.Vav, .Tav, .Pe, .Alef, .Resh, .Tav, .Vav],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Shin, .Ayin]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 29 ∧ verseTotal .Hebrew v1_135 = 2633 := ⟨rfl, rfl⟩

/-- Proverbs 19:12 (Pym 28, 1561). -/
def v1_136 : VerseOf .Hebrew := [
    [.Nun, .He, .MemFinal],
    [.Kaf, .Kaf, .Pe, .Yod, .Resh],
    [.Zayin, .Ayin, .PeFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Tet, .Lamed],
    [.Ayin, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.Resh, .Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 28 ∧ verseTotal .Hebrew v1_136 = 1561 := ⟨rfl, rfl⟩

/-- Proverbs 19:13 (Pym 29, 1385). -/
def v1_137 : VerseOf .Hebrew := [
    [.He, .Vav, .Tav],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Bet, .NunFinal],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Dalet, .Lamed, .PeFinal],
    [.Tet, .Resh, .Dalet],
    [.Mem, .Dalet, .Yod, .Nun, .Yod],
    [.Alef, .Shin, .He]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 29 ∧ verseTotal .Hebrew v1_137 = 1385 := ⟨rfl, rfl⟩

/-- Proverbs 19:14 (Pym 29, 2544). -/
def v1_138 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Vav, .He, .Vav, .NunFinal],
    [.Nun, .Het, .Lamed, .Tav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Vav, .Mem, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .He],
    [.Mem, .Shin, .Kaf, .Lamed, .Tav]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 29 ∧ verseTotal .Hebrew v1_138 = 2544 := ⟨rfl, rfl⟩

/-- Proverbs 19:15 (Pym 25, 2727). -/
def v1_139 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Lamed, .He],
    [.Tav, .Pe, .Yod, .Lamed],
    [.Tav, .Resh, .Dalet, .Mem, .He],
    [.Vav, .Nun, .Pe, .Shin],
    [.Resh, .Mem, .Yod, .He],
    [.Tav, .Resh, .Ayin, .Bet]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 25 ∧ verseTotal .Hebrew v1_139 = 2727 := ⟨rfl, rfl⟩

/-- Proverbs 19:16 (Pym 27, 2373). -/
def v1_140 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .He],
    [.Shin, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Vav, .Zayin, .He],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 27 ∧ verseTotal .Hebrew v1_140 = 2373 := ⟨rfl, rfl⟩

/-- Proverbs 19:17 (Pym 25, 756). -/
def v1_141 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Het, .Vav, .Nun, .NunFinal],
    [.Dalet, .Lamed],
    [.Vav, .Gimel, .Mem, .Lamed, .Vav],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 25 ∧ verseTotal .Hebrew v1_141 = 756 := ⟨rfl, rfl⟩

/-- Proverbs 19:18 (Pym 31, 2873). -/
def v1_142 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Resh],
    [.Bet, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Tav, .Qof, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Yod, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Alef],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 31 ∧ verseTotal .Hebrew v1_142 = 2873 := ⟨rfl, rfl⟩

/-- Proverbs 19:19 (Pym 28, 2290). -/
def v1_143 : VerseOf .Hebrew := [
    [.Gimel, .Resh, .Lamed],
    [.Het, .Mem, .He],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Nun, .Shin],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Tsadi, .Yod, .Lamed],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Tav, .Vav, .Samekh, .PeFinal]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 28 ∧ verseTotal .Hebrew v1_143 = 2290 := ⟨rfl, rfl⟩

/-- Proverbs 19:20 (Pym 29, 2318). -/
def v1_144 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Qof, .Bet, .Lamed],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Kaf, .MemFinal],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav, .KafFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 29 ∧ verseTotal .Hebrew v1_144 = 2318 := ⟨rfl, rfl⟩

/-- Proverbs 19:21 (Pym 31, 2863). -/
def v1_145 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Vav, .Tav],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Bet, .Lamed, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Tsadi, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 31 ∧ verseTotal .Hebrew v1_145 = 2863 := ⟨rfl, rfl⟩

/-- Proverbs 19:22 (Pym 24, 1833). -/
def v1_146 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Tet, .Vav, .Bet],
    [.Resh, .Shin],
    [.Mem, .Alef, .Yod, .Shin],
    [.Kaf, .Zayin, .Bet]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 24 ∧ verseTotal .Hebrew v1_146 = 1833 := ⟨rfl, rfl⟩

/-- Proverbs 19:23 (Pym 29, 1709). -/
def v1_147 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Bet, .Lamed],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Resh, .Ayin]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 29 ∧ verseTotal .Hebrew v1_147 = 1709 := ⟨rfl, rfl⟩

/-- Proverbs 19:24 (Pym 30, 1422). -/
def v1_148 : VerseOf .Hebrew := [
    [.Tet, .Mem, .NunFinal],
    [.Ayin, .Tsadi, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Tsadi, .Lamed, .Het, .Tav],
    [.Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Yod, .He, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .He]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 30 ∧ verseTotal .Hebrew v1_148 = 1422 := ⟨rfl, rfl⟩

/-- Proverbs 19:25 (Pym 31, 2100). -/
def v1_149 : VerseOf .Hebrew := [
    [.Lamed, .TsadiFinal],
    [.Tav, .Kaf, .He],
    [.Vav, .Pe, .Tav, .Yod],
    [.Yod, .Ayin, .Resh, .MemFinal],
    [.Vav, .He, .Vav, .Kaf, .Yod, .Het],
    [.Lamed, .Nun, .Bet, .Vav, .NunFinal],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 31 ∧ verseTotal .Hebrew v1_149 = 2100 := ⟨rfl, rfl⟩

/-- Proverbs 19:26 (Pym 25, 1370). -/
def v1_150 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Dalet, .Dalet],
    [.Alef, .Bet],
    [.Yod, .Bet, .Resh, .Yod, .Het],
    [.Alef, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Bet, .Yod, .Shin],
    [.Vav, .Mem, .Het, .Pe, .Yod, .Resh]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 25 ∧ verseTotal .Hebrew v1_150 = 1370 := ⟨rfl, rfl⟩

/-- Proverbs 19:27 (Pym 27, 2354). -/
def v1_151 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Lamed, .Shin, .Gimel, .Vav, .Tav],
    [.Mem, .Alef, .Mem, .Resh, .Yod],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 27 ∧ verseTotal .Hebrew v1_151 = 2354 := ⟨rfl, rfl⟩

/-- Proverbs 19:28 (Pym 30, 1670). -/
def v1_152 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Yod, .Lamed, .Yod, .TsadiFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Pe, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Bet, .Lamed, .Ayin],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 30 ∧ verseTotal .Hebrew v1_152 = 1670 := ⟨rfl, rfl⟩

/-- Proverbs 19:29 (Pym 31, 1507). -/
def v1_153 : VerseOf .Hebrew := [
    [.Nun, .Kaf, .Vav, .Nun, .Vav],
    [.Lamed, .Lamed, .Tsadi, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Mem, .He, .Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Gimel, .Vav],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 31 ∧ verseTotal .Hebrew v1_153 = 1507 := ⟨rfl, rfl⟩

/-- Proverbs 20:1 (Pym 26, 1246). -/
def v1_154 : VerseOf .Hebrew := [
    [.Lamed, .TsadiFinal],
    [.He, .Yod, .Yod, .NunFinal],
    [.He, .Mem, .He],
    [.Shin, .Kaf, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Gimel, .He],
    [.Bet, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Het, .Kaf, .MemFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 26 ∧ verseTotal .Hebrew v1_154 = 1246 := ⟨rfl, rfl⟩

/-- Proverbs 20:2 (Pym 29, 2144). -/
def v1_155 : VerseOf .Hebrew := [
    [.Nun, .He, .MemFinal],
    [.Kaf, .Kaf, .Pe, .Yod, .Resh],
    [.Alef, .Yod, .Mem, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tav, .Ayin, .Bet, .Resh, .Vav],
    [.Het, .Vav, .Tet, .Alef],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 29 ∧ verseTotal .Hebrew v1_155 = 2144 := ⟨rfl, rfl⟩

/-- Proverbs 20:3 (Pym 27, 1943). -/
def v1_156 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Shin, .Bet, .Tav],
    [.Mem, .Resh, .Yod, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Yod, .Tav, .Gimel, .Lamed, .Ayin]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 27 ∧ verseTotal .Hebrew v1_156 = 1943 := ⟨rfl, rfl⟩

/-- Proverbs 20:4 (Pym 26, 1877). -/
def v1_157 : VerseOf .Hebrew := [
    [.Mem, .Het, .Resh, .PeFinal],
    [.Ayin, .Tsadi, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Het, .Resh, .Shin],
    [.Yod, .Shin, .Alef, .Lamed],
    [.Bet, .Qof, .Tsadi, .Yod, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 26 ∧ verseTotal .Hebrew v1_157 = 1877 := ⟨rfl, rfl⟩

/-- Proverbs 20:5 (Pym 31, 1739). -/
def v1_158 : VerseOf .Hebrew := [
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .He],
    [.Bet, .Lamed, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Yod, .Dalet, .Lamed, .Nun, .He]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 31 ∧ verseTotal .Hebrew v1_158 = 1739 := ⟨rfl, rfl⟩

/-- Proverbs 20:6 (Pym 32, 1602). -/
def v1_159 : VerseOf .Hebrew := [
    [.Resh, .Bet],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Yod, .Shin],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 32 ∧ verseTotal .Hebrew v1_159 = 1602 := ⟨rfl, rfl⟩

/-- Proverbs 20:7 (Pym 26, 1951). -/
def v1_160 : VerseOf .Hebrew := [
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Tav, .Mem, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Shin, .Resh, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 26 ∧ verseTotal .Hebrew v1_160 = 1951 := ⟨rfl, rfl⟩

/-- Proverbs 20:8 (Pym 29, 1373). -/
def v1_161 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Yod, .NunFinal],
    [.Mem, .Zayin, .Resh, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Resh, .Ayin]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 29 ∧ verseTotal .Hebrew v1_161 = 1373 := ⟨rfl, rfl⟩

/-- Proverbs 20:9 (Pym 25, 1882). -/
def v1_162 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Zayin, .Kaf, .Yod, .Tav, .Yod],
    [.Lamed, .Bet, .Yod],
    [.Tet, .He, .Resh, .Tav, .Yod],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Yod]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 25 ∧ verseTotal .Hebrew v1_162 = 1882 := ⟨rfl, rfl⟩

/-- Proverbs 20:10 (Pym 32, 1662). -/
def v1_163 : VerseOf .Hebrew := [
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Alef, .Yod, .Pe, .He],
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 32 ∧ verseTotal .Hebrew v1_163 = 1662 := ⟨rfl, rfl⟩

/-- Proverbs 20:11 (Pym 31, 2042). -/
def v1_164 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Vav],
    [.Yod, .Tav, .Nun, .Kaf, .Resh],
    [.Nun, .Ayin, .Resh],
    [.Alef, .MemFinal],
    [.Zayin, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Shin, .Resh],
    [.Pe, .Ayin, .Lamed, .Vav]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 31 ∧ verseTotal .Hebrew v1_164 = 2042 := ⟨rfl, rfl⟩

/-- Proverbs 20:12 (Pym 28, 2059). -/
def v1_165 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .NunFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 28 ∧ verseTotal .Hebrew v1_165 = 2059 := ⟨rfl, rfl⟩

/-- Proverbs 20:13 (Pym 29, 2628). -/
def v1_166 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .He, .Bet],
    [.Shin, .Nun, .He],
    [.Pe, .NunFinal],
    [.Tav, .Vav, .Resh, .Shin],
    [.Pe, .Qof, .Het],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Shin, .Bet, .Ayin],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 29 ∧ verseTotal .Hebrew v1_166 = 2628 := ⟨rfl, rfl⟩

/-- Proverbs 20:14 (Pym 26, 1520). -/
def v1_167 : VerseOf .Hebrew := [
    [.Resh, .Ayin],
    [.Resh, .Ayin],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Qof, .Vav, .Nun, .He],
    [.Vav, .Alef, .Zayin, .Lamed],
    [.Lamed, .Vav],
    [.Alef, .Zayin],
    [.Yod, .Tav, .He, .Lamed, .Lamed]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 26 ∧ verseTotal .Hebrew v1_167 = 1520 := ⟨rfl, rfl⟩

/-- Proverbs 20:15 (Pym 28, 2412). -/
def v1_168 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Zayin, .He, .Bet],
    [.Vav, .Resh, .Bet],
    [.Pe, .Nun, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Yod, .Qof, .Resh],
    [.Shin, .Pe, .Tav, .Yod],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 28 ∧ verseTotal .Hebrew v1_168 = 2412 := ⟨rfl, rfl⟩

/-- Proverbs 20:16 (Pym 28, 1115). -/
def v1_169 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Het],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Zayin, .Resh],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Nun, .Kaf, .Resh, .Yod, .MemFinal],
    [.Het, .Bet, .Lamed, .He, .Vav]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 28 ∧ verseTotal .Hebrew v1_169 = 1115 := ⟨rfl, rfl⟩

/-- Proverbs 20:17 (Pym 28, 1876). -/
def v1_170 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Bet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Qof, .Resh],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Pe, .Yod, .He, .Vav],
    [.Het, .Tsadi, .TsadiFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 28 ∧ verseTotal .Hebrew v1_170 = 1876 := ⟨rfl, rfl⟩

/-- Proverbs 20:18 (Pym 30, 2751). -/
def v1_171 : VerseOf .Hebrew := [
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Bet, .Ayin, .Tsadi, .He],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Vav, .Bet, .Tav, .Het, .Bet, .Lamed, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 30 ∧ verseTotal .Hebrew v1_171 = 2751 := ⟨rfl, rfl⟩

/-- Proverbs 20:19 (Pym 32, 2855). -/
def v1_172 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Lamed, .He],
    [.Samekh, .Vav, .Dalet],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Resh, .Kaf, .Yod, .Lamed],
    [.Vav, .Lamed, .Pe, .Tav, .He],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Ayin, .Resh, .Bet]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 32 ∧ verseTotal .Hebrew v1_172 = 2855 := ⟨rfl, rfl⟩

/-- Proverbs 20:20 (Pym 28, 1329). -/
def v1_173 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Lamed, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Yod, .Dalet, .Ayin, .KafFinal],
    [.Nun, .Resh, .Vav],
    [.Bet, .Alef, .Yod, .Shin, .Vav, .NunFinal],
    [.Het, .Shin, .KafFinal]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 28 ∧ verseTotal .Hebrew v1_173 = 1329 := ⟨rfl, rfl⟩

/-- Proverbs 20:21 (Pym 28, 2414). -/
def v1_174 : VerseOf .Hebrew := [
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Bet, .Het, .Lamed, .Tav],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Resh, .KafFinal]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 28 ∧ verseTotal .Hebrew v1_174 = 2414 := ⟨rfl, rfl⟩

/-- Proverbs 20:22 (Pym 27, 1921). -/
def v1_175 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Lamed, .Mem, .He],
    [.Resh, .Ayin],
    [.Qof, .Vav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Ayin],
    [.Lamed, .KafFinal]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 27 ∧ verseTotal .Hebrew v1_175 = 1921 := ⟨rfl, rfl⟩

/-- Proverbs 20:23 (Pym 31, 1463). -/
def v1_176 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Vav, .Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Mem, .Resh, .Mem, .He],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 31 ∧ verseTotal .Hebrew v1_176 = 1463 := ⟨rfl, rfl⟩

/-- Proverbs 20:24 (Pym 27, 883). -/
def v1_177 : VerseOf .Hebrew := [
    [.Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Ayin, .Dalet, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 27 ∧ verseTotal .Hebrew v1_177 = 883 := ⟨rfl, rfl⟩

/-- Proverbs 20:25 (Pym 26, 1856). -/
def v1_178 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Qof, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Lamed, .Ayin],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Het, .Resh],
    [.Nun, .Dalet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Resh]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 26 ∧ verseTotal .Hebrew v1_178 = 1856 := ⟨rfl, rfl⟩

/-- Proverbs 20:26 (Pym 28, 1640). -/
def v1_179 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Resh, .He],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Vav, .Pe, .NunFinal]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 28 ∧ verseTotal .Hebrew v1_179 = 1640 := ⟨rfl, rfl⟩

/-- Proverbs 20:27 (Pym 25, 1832). -/
def v1_180 : VerseOf .Hebrew := [
    [.Nun, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Shin, .Mem, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Pe, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Dalet, .Resh, .Yod],
    [.Bet, .Tet, .NunFinal]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 25 ∧ verseTotal .Hebrew v1_180 = 1832 := ⟨rfl, rfl⟩

/-- Proverbs 20:28 (Pym 26, 1216). -/
def v1_181 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Yod, .Tsadi, .Resh, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Samekh, .Ayin, .Dalet],
    [.Bet, .Het, .Samekh, .Dalet],
    [.Kaf, .Samekh, .Alef, .Vav]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 26 ∧ verseTotal .Hebrew v1_181 = 1216 := ⟨rfl, rfl⟩

/-- Proverbs 20:29 (Pym 27, 2154). -/
def v1_182 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Het, .MemFinal],
    [.Vav, .He, .Dalet, .Resh],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Shin, .Yod, .Bet, .He]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 27 ∧ verseTotal .Hebrew v1_182 = 2154 := ⟨rfl, rfl⟩

/-- Proverbs 20:30 (Pym 28, 2633). -/
def v1_183 : VerseOf .Hebrew := [
    [.Het, .Bet, .Resh, .Vav, .Tav],
    [.Pe, .Tsadi, .Ayin],
    [.Tav, .Mem, .Resh, .Yod, .Qof],
    [.Bet, .Resh, .Ayin],
    [.Vav, .Mem, .Kaf, .Vav, .Tav],
    [.Het, .Dalet, .Resh, .Yod],
    [.Bet, .Tet, .NunFinal]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 28 ∧ verseTotal .Hebrew v1_183 = 2633 := ⟨rfl, rfl⟩

/-- Proverbs 21:1 (Pym 34, 1291). -/
def v1_184 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Gimel, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.Yod, .Tet, .Nun, .Vav]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 34 ∧ verseTotal .Hebrew v1_184 = 1291 := ⟨rfl, rfl⟩

/-- Proverbs 21:2 (Pym 29, 2183). -/
def v1_185 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Vav, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 29 ∧ verseTotal .Hebrew v1_185 = 2183 := ⟨rfl, rfl⟩

/-- Proverbs 21:3 (Pym 25, 1382). -/
def v1_186 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Nun, .Bet, .Het, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Zayin, .Bet, .Het]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 25 ∧ verseTotal .Hebrew v1_186 = 1382 := ⟨rfl, rfl⟩

/-- Proverbs 21:4 (Pym 25, 1962). -/
def v1_187 : VerseOf .Hebrew := [
    [.Resh, .Vav, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Lamed, .Bet],
    [.Nun, .Resh],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Het, .Tet, .Alef, .Tav]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 25 ∧ verseTotal .Hebrew v1_187 = 1962 := ⟨rfl, rfl⟩

/-- Proverbs 21:5 (Pym 30, 2269). -/
def v1_188 : VerseOf .Hebrew := [
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Het, .Resh, .Vav, .TsadiFinal],
    [.Alef, .KafFinal],
    [.Lamed, .Mem, .Vav, .Tav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .TsadiFinal],
    [.Alef, .KafFinal],
    [.Lamed, .Mem, .Het, .Samekh, .Vav, .Resh]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 30 ∧ verseTotal .Hebrew v1_188 = 2269 := ⟨rfl, rfl⟩

/-- Proverbs 21:6 (Pym 31, 2940). -/
def v1_189 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Lamed],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Lamed, .Shin, .Vav, .NunFinal],
    [.Shin, .Qof, .Resh],
    [.He, .Bet, .Lamed],
    [.Nun, .Dalet, .PeFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 31 ∧ verseTotal .Hebrew v1_189 = 2940 := ⟨rfl, rfl⟩

/-- Proverbs 21:7 (Pym 27, 2545). -/
def v1_190 : VerseOf .Hebrew := [
    [.Shin, .Dalet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Gimel, .Vav, .Resh, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 27 ∧ verseTotal .Hebrew v1_190 = 2545 := ⟨rfl, rfl⟩

/-- Proverbs 21:8 (Pym 24, 1682). -/
def v1_191 : VerseOf .Hebrew := [
    [.He, .Pe, .Kaf, .Pe, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Zayin, .Resh],
    [.Vav, .Zayin, .KafFinal],
    [.Yod, .Shin, .Resh],
    [.Pe, .Ayin, .Lamed, .Vav]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 24 ∧ verseTotal .Hebrew v1_191 = 1682 := ⟨rfl, rfl⟩

/-- Proverbs 21:9 (Pym 31, 2908). -/
def v1_192 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Tav],
    [.Gimel, .Gimel],
    [.Mem, .Alef, .Shin, .Tav],
    [.Mem, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Het, .Bet, .Resh]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 31 ∧ verseTotal .Hebrew v1_192 = 2908 := ⟨rfl, rfl⟩

/-- Proverbs 21:10 (Pym 27, 2210). -/
def v1_193 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin],
    [.Resh, .Shin, .Ayin],
    [.Alef, .Vav, .Tav, .He],
    [.Resh, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 27 ∧ verseTotal .Hebrew v1_193 = 2210 := ⟨rfl, rfl⟩

/-- Proverbs 21:11 (Pym 30, 2173). -/
def v1_194 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Nun, .Shin],
    [.Lamed, .TsadiFinal],
    [.Yod, .Het, .Kaf, .MemFinal],
    [.Pe, .Tav, .Yod],
    [.Vav, .Bet, .He, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Yod, .Qof, .Het],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 30 ∧ verseTotal .Hebrew v1_194 = 2173 := ⟨rfl, rfl⟩

/-- Proverbs 21:12 (Pym 28, 2746). -/
def v1_195 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Samekh, .Lamed, .PeFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Resh, .Ayin]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 28 ∧ verseTotal .Hebrew v1_195 = 2746 := ⟨rfl, rfl⟩

/-- Proverbs 21:13 (Pym 30, 1303). -/
def v1_196 : VerseOf .Hebrew := [
    [.Alef, .Tet, .MemFinal],
    [.Alef, .Zayin, .Nun, .Vav],
    [.Mem, .Zayin, .Ayin, .Qof, .Tav],
    [.Dalet, .Lamed],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 30 ∧ verseTotal .Hebrew v1_196 = 1303 := ⟨rfl, rfl⟩

/-- Proverbs 21:14 (Pym 26, 1911). -/
def v1_197 : VerseOf .Hebrew := [
    [.Mem, .Tav, .NunFinal],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Yod, .Kaf, .Pe, .He],
    [.Alef, .PeFinal],
    [.Vav, .Shin, .Het, .Dalet],
    [.Bet, .Het, .Qof],
    [.Het, .Mem, .He],
    [.Ayin, .Zayin, .He]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 26 ∧ verseTotal .Hebrew v1_197 = 1911 := ⟨rfl, rfl⟩

/-- Proverbs 21:15 (Pym 30, 2528). -/
def v1_198 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het, .He],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Mem, .Het, .Tav, .He],
    [.Lamed, .Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 30 ∧ verseTotal .Hebrew v1_198 = 2528 := ⟨rfl, rfl⟩

/-- Proverbs 21:16 (Pym 28, 1687). -/
def v1_199 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Vav, .Ayin, .He],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.He, .Shin, .Kaf, .Lamed],
    [.Bet, .Qof, .He, .Lamed],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Yod, .Nun, .Vav, .Het]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 28 ∧ verseTotal .Hebrew v1_199 = 1687 := ⟨rfl, rfl⟩

/-- Proverbs 21:17 (Pym 32, 2081). -/
def v1_200 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Mem, .Het, .Samekh, .Vav, .Resh],
    [.Alef, .He, .Bet],
    [.Shin, .Mem, .Het, .He],
    [.Alef, .He, .Bet],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .Yod, .Resh]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 32 ∧ verseTotal .Hebrew v1_200 = 2081 := ⟨rfl, rfl⟩

/-- Proverbs 21:18 (Pym 24, 2493). -/
def v1_201 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Resh],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Tav, .Het, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Vav, .Gimel, .Dalet]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 24 ∧ verseTotal .Hebrew v1_201 = 2493 := ⟨rfl, rfl⟩

/-- Proverbs 21:19 (Pym 28, 2305). -/
def v1_202 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Shin, .Bet, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Alef, .Shin, .Tav],
    [.Mem, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Samekh]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 28 ∧ verseTotal .Hebrew v1_202 = 2305 := ⟨rfl, rfl⟩

/-- Proverbs 21:20 (Pym 33, 1265). -/
def v1_203 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Tsadi, .Resh],
    [.Nun, .Het, .Mem, .Dalet],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Bet, .Nun, .Vav, .He],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Bet, .Lamed, .Ayin, .Nun, .Vav]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 33 ∧ verseTotal .Hebrew v1_203 = 1265 := ⟨rfl, rfl⟩

/-- Proverbs 21:21 (Pym 28, 1007). -/
def v1_204 : VerseOf .Hebrew := [
    [.Resh, .Dalet, .PeFinal],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 28 ∧ verseTotal .Hebrew v1_204 = 1007 := ⟨rfl, rfl⟩

/-- Proverbs 21:22 (Pym 25, 1069). -/
def v1_205 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Resh],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Ayin, .Zayin],
    [.Mem, .Bet, .Tet, .Het, .He]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 25 ∧ verseTotal .Hebrew v1_205 = 1069 := ⟨rfl, rfl⟩

/-- Proverbs 21:23 (Pym 24, 2746). -/
def v1_206 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Pe, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Resh, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 24 ∧ verseTotal .Hebrew v1_206 = 2746 := ⟨rfl, rfl⟩

/-- Proverbs 21:24 (Pym 24, 1824). -/
def v1_207 : VerseOf .Hebrew := [
    [.Zayin, .Dalet],
    [.Yod, .He, .Yod, .Resh],
    [.Lamed, .TsadiFinal],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Vav, .Shin, .He],
    [.Bet, .Ayin, .Bet, .Resh, .Tav],
    [.Zayin, .Dalet, .Vav, .NunFinal]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 24 ∧ verseTotal .Hebrew v1_207 = 1824 := ⟨rfl, rfl⟩

/-- Proverbs 21:25 (Pym 28, 2866). -/
def v1_208 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Vav, .Tav],
    [.Ayin, .Tsadi, .Lamed],
    [.Tav, .Mem, .Yod, .Tav, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Nun, .Vav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 28 ∧ verseTotal .Hebrew v1_208 = 2866 := ⟨rfl, rfl⟩

/-- Proverbs 21:26 (Pym 30, 1985). -/
def v1_209 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Tav, .Alef, .Vav, .He],
    [.Tav, .Alef, .Vav, .He],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Tav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Shin, .KafFinal]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 30 ∧ verseTotal .Hebrew v1_209 = 1985 := ⟨rfl, rfl⟩

/-- Proverbs 21:27 (Pym 27, 1364). -/
def v1_210 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Bet, .Zayin, .Mem, .He],
    [.Yod, .Bet, .Yod, .Alef, .Nun, .Vav]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 27 ∧ verseTotal .Hebrew v1_210 = 1364 := ⟨rfl, rfl⟩

/-- Proverbs 21:28 (Pym 27, 1297). -/
def v1_211 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.Yod, .Alef, .Bet, .Dalet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Shin, .Vav, .Mem, .Ayin],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Yod, .Dalet, .Bet, .Resh]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 27 ∧ verseTotal .Hebrew v1_211 = 1297 := ⟨rfl, rfl⟩

/-- Proverbs 21:29 (Pym 30, 1969). -/
def v1_212 : VerseOf .Hebrew := [
    [.He, .Ayin, .Zayin],
    [.Alef, .Yod, .Shin],
    [.Resh, .Shin, .Ayin],
    [.Bet, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 30 ∧ verseTotal .Hebrew v1_212 = 1969 := ⟨rfl, rfl⟩

/-- Proverbs 21:30 (Pym 31, 1009). -/
def v1_213 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Tsadi, .He],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 31 ∧ verseTotal .Hebrew v1_213 = 1009 := ⟨rfl, rfl⟩

/-- Proverbs 21:31 (Pym 28, 1299). -/
def v1_214 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Samekh],
    [.Mem, .Vav, .Kaf, .NunFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Yod, .He, .Vav, .He],
    [.He, .Tav, .Shin, .Vav, .Ayin, .He]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 28 ∧ verseTotal .Hebrew v1_214 = 1299 := ⟨rfl, rfl⟩

/-- Proverbs 22:1 (Pym 26, 1747). -/
def v1_215 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Het, .Resh],
    [.Shin, .MemFinal],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Resh, .Bet],
    [.Mem, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Mem, .Zayin, .He, .Bet],
    [.Het, .NunFinal],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 26 ∧ verseTotal .Hebrew v1_215 = 1747 := ⟨rfl, rfl⟩

/-- Proverbs 22:2 (Pym 22, 2016). -/
def v1_216 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Yod, .Resh],
    [.Vav, .Resh, .Shin],
    [.Nun, .Pe, .Gimel, .Shin, .Vav],
    [.Ayin, .Shin, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 22 ∧ verseTotal .Hebrew v1_216 = 2016 := ⟨rfl, rfl⟩

/-- Proverbs 22:3 (Pym 31, 2779). -/
def v1_217 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Resh, .Alef, .He],
    [.Resh, .Ayin, .He],
    [.Vav, .Yod, .Samekh, .Tav, .Resh],
    [.Vav, .Pe, .Tav, .Yod, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Nun, .Ayin, .Nun, .Shin, .Vav]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 31 ∧ verseTotal .Hebrew v1_217 = 2779 := ⟨rfl, rfl⟩

/-- Proverbs 22:4 (Pym 28, 1622). -/
def v1_218 : VerseOf .Hebrew := [
    [.Ayin, .Qof, .Bet],
    [.Ayin, .Nun, .Vav, .He],
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 28 ∧ verseTotal .Hebrew v1_218 = 1622 := ⟨rfl, rfl⟩

/-- Proverbs 22:5 (Pym 30, 2409). -/
def v1_219 : VerseOf .Hebrew := [
    [.Tsadi, .Nun, .Yod, .MemFinal],
    [.Pe, .Het, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Qof, .Shin],
    [.Shin, .Vav, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Yod, .Resh, .Het, .Qof],
    [.Mem, .He, .MemFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 30 ∧ verseTotal .Hebrew v1_219 = 2409 := ⟨rfl, rfl⟩

/-- Proverbs 22:6 (Pym 34, 1540). -/
def v1_220 : VerseOf .Hebrew := [
    [.Het, .Nun, .KafFinal],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Zayin, .Qof, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 34 ∧ verseTotal .Hebrew v1_220 = 1540 := ⟨rfl, rfl⟩

/-- Proverbs 22:7 (Pym 29, 2063). -/
def v1_221 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Yod, .Resh],
    [.Bet, .Resh, .Shin, .Yod, .MemFinal],
    [.Yod, .Mem, .Shin, .Vav, .Lamed],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Lamed, .Vav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Vav, .He]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 29 ∧ verseTotal .Hebrew v1_221 = 2063 := ⟨rfl, rfl⟩

/-- Proverbs 22:8 (Pym 29, 1917). -/
def v1_222 : VerseOf .Hebrew := [
    [.Zayin, .Vav, .Resh, .Ayin],
    [.Ayin, .Vav, .Lamed, .He],
    [.Yod, .Qof, .Tsadi, .Vav, .Resh],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Shin, .Bet, .Tet],
    [.Ayin, .Bet, .Resh, .Tav, .Vav],
    [.Yod, .Kaf, .Lamed, .He]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 29 ∧ verseTotal .Hebrew v1_222 = 1917 := ⟨rfl, rfl⟩

/-- Proverbs 22:9 (Pym 26, 1109). -/
def v1_223 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Lamed, .Het, .Mem, .Vav],
    [.Lamed, .Dalet, .Lamed]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 26 ∧ verseTotal .Hebrew v1_223 = 1109 := ⟨rfl, rfl⟩

/-- Proverbs 22:10 (Pym 26, 1804). -/
def v1_224 : VerseOf .Hebrew := [
    [.Gimel, .Resh, .Shin],
    [.Lamed, .TsadiFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Dalet, .Yod, .NunFinal],
    [.Vav, .Qof, .Lamed, .Vav, .NunFinal]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 26 ∧ verseTotal .Hebrew v1_224 = 1804 := ⟨rfl, rfl⟩

/-- Proverbs 22:11 (Pym 23, 1485). -/
def v1_225 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Lamed, .Bet],
    [.Het, .NunFinal],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 23 ∧ verseTotal .Hebrew v1_225 = 1485 := ⟨rfl, rfl⟩

/-- Proverbs 22:12 (Pym 27, 1397). -/
def v1_226 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tsadi, .Resh, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Yod, .Samekh, .Lamed, .PeFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Gimel, .Dalet]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 27 ∧ verseTotal .Hebrew v1_226 = 1397 := ⟨rfl, rfl⟩

/-- Proverbs 22:13 (Pym 26, 2091). -/
def v1_227 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Ayin, .Tsadi, .Lamed],
    [.Alef, .Resh, .Yod],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Resh, .Het, .Bet, .Vav, .Tav],
    [.Alef, .Resh, .Tsadi, .Het]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 26 ∧ verseTotal .Hebrew v1_227 = 2091 := ⟨rfl, rfl⟩

/-- Proverbs 22:14 (Pym 28, 1852). -/
def v1_228 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Het, .He],
    [.Ayin, .Mem, .Qof, .He],
    [.Pe, .Yod],
    [.Zayin, .Resh, .Vav, .Tav],
    [.Zayin, .Ayin, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Shin, .MemFinal]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 28 ∧ verseTotal .Hebrew v1_228 = 1852 := ⟨rfl, rfl⟩

/-- Proverbs 22:15 (Pym 33, 2538). -/
def v1_229 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Tav],
    [.Qof, .Shin, .Vav, .Resh, .He],
    [.Bet, .Lamed, .Bet],
    [.Nun, .Ayin, .Resh],
    [.Shin, .Bet, .Tet],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Yod, .Resh, .Het, .Yod, .Qof, .Nun, .He],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 33 ∧ verseTotal .Hebrew v1_229 = 2538 := ⟨rfl, rfl⟩

/-- Proverbs 22:16 (Pym 29, 2658). -/
def v1_230 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Qof],
    [.Dalet, .Lamed],
    [.Lamed, .He, .Resh, .Bet, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Yod, .Resh],
    [.Alef, .KafFinal],
    [.Lamed, .Mem, .Het, .Samekh, .Vav, .Resh]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 29 ∧ verseTotal .Hebrew v1_230 = 2658 := ⟨rfl, rfl⟩

/-- Proverbs 22:17 (Pym 32, 2524). -/
def v1_231 : VerseOf .Hebrew := [
    [.He, .Tet],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .KafFinal],
    [.Tav, .Shin, .Yod, .Tav],
    [.Lamed, .Dalet, .Ayin, .Tav, .Yod]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 32 ∧ verseTotal .Hebrew v1_231 = 2524 := ⟨rfl, rfl⟩

/-- Proverbs 22:18 (Pym 33, 2317). -/
def v1_232 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .MemFinal],
    [.Bet, .Bet, .Tet, .Nun, .KafFinal],
    [.Yod, .Kaf, .Nun, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .KafFinal]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 33 ∧ verseTotal .Hebrew v1_232 = 2317 := ⟨rfl, rfl⟩

/-- Proverbs 22:19 (Pym 31, 1621). -/
def v1_233 : VerseOf .Hebrew := [
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .Het, .KafFinal],
    [.He, .Vav, .Dalet, .Ayin, .Tav, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .PeFinal],
    [.Alef, .Tav, .He]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 31 ∧ verseTotal .Hebrew v1_233 = 1621 := ⟨rfl, rfl⟩

/-- Proverbs 22:20 (Pym 25, 2682). -/
def v1_234 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Kaf, .Tav, .Bet, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal],
    [.Bet, .Mem, .Vav, .Ayin, .Tsadi, .Tav],
    [.Vav, .Dalet, .Ayin, .Tav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 25 ∧ verseTotal .Hebrew v1_234 = 2682 := ⟨rfl, rfl⟩

/-- Proverbs 22:21 (Pym 36, 2723). -/
def v1_235 : VerseOf .Hebrew := [
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin, .KafFinal],
    [.Qof, .Shin, .Tet],
    [.Alef, .Mem, .Resh, .Yod],
    [.Alef, .Mem, .Tav],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav],
    [.Lamed, .Shin, .Lamed, .Het, .Yod, .KafFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 36 ∧ verseTotal .Hebrew v1_235 = 2723 := ⟨rfl, rfl⟩

/-- Proverbs 22:22 (Pym 29, 1745). -/
def v1_236 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Zayin, .Lamed],
    [.Dalet, .Lamed],
    [.Kaf, .Yod],
    [.Dalet, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Dalet, .Kaf, .Alef],
    [.Ayin, .Nun, .Yod],
    [.Bet, .Shin, .Ayin, .Resh]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 29 ∧ verseTotal .Hebrew v1_236 = 1745 := ⟨rfl, rfl⟩

/-- Proverbs 22:23 (Pym 29, 1766). -/
def v1_237 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Yod, .Bet],
    [.Resh, .Yod, .Bet, .MemFinal],
    [.Vav, .Qof, .Bet, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Bet, .Ayin, .Yod, .He, .MemFinal],
    [.Nun, .Pe, .Shin]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 29 ∧ verseTotal .Hebrew v1_237 = 1766 := ⟨rfl, rfl⟩

/-- Proverbs 22:24 (Pym 29, 3297). -/
def v1_238 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Alef, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 29 ∧ verseTotal .Hebrew v1_238 = 3297 := ⟨rfl, rfl⟩

/-- Proverbs 22:25 (Pym 25, 2726). -/
def v1_239 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Tav, .Alef, .Lamed, .PeFinal],
    [.Alef, .Resh, .Het, .Tav, .Vav],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Vav, .Qof, .Shin],
    [.Lamed, .Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 25 ∧ verseTotal .Hebrew v1_239 = 2726 := ⟨rfl, rfl⟩

/-- Proverbs 22:26 (Pym 23, 2199). -/
def v1_240 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Bet, .Tav, .Qof, .Ayin, .Yod],
    [.Kaf, .PeFinal],
    [.Bet, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Shin, .Alef, .Vav, .Tav]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 23 ∧ verseTotal .Hebrew v1_240 = 2199 := ⟨rfl, rfl⟩

/-- Proverbs 22:27 (Pym 28, 2005). -/
def v1_241 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Yod, .Qof, .Het],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Mem, .Tav, .Het, .Tav, .Yod, .KafFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 28 ∧ verseTotal .Hebrew v1_241 = 2005 := ⟨rfl, rfl⟩

/-- Proverbs 22:28 (Pym 25, 1997). -/
def v1_242 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Gimel],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 25 ∧ verseTotal .Hebrew v1_242 = 1997 := ⟨rfl, rfl⟩

/-- Proverbs 22:29 (Pym 48, 3404). -/
def v1_243 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Mem, .He, .Yod, .Resh],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Bet, .Lamed],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Het, .Shin, .Kaf, .Yod, .MemFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 48 ∧ verseTotal .Hebrew v1_243 = 3404 := ⟨rfl, rfl⟩

/-- Proverbs 23:1 (Pym 33, 3239). -/
def v1_244 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Bet],
    [.Lamed, .Lamed, .Het, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.Tav, .Bet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 33 ∧ verseTotal .Hebrew v1_244 = 3239 := ⟨rfl, rfl⟩

/-- Proverbs 23:2 (Pym 23, 2227). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.Shin, .Kaf, .Yod, .NunFinal],
    [.Bet, .Lamed, .Ayin, .KafFinal],
    [.Alef, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Tav, .He]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 23 ∧ verseTotal .Hebrew v1_245 = 2227 := ⟨rfl, rfl⟩

/-- Proverbs 23:3 (Pym 27, 1624). -/
def v1_246 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .Alef, .Vav],
    [.Lamed, .Mem, .Tet, .Ayin, .Mem, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Het, .MemFinal],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 27 ∧ verseTotal .Hebrew v1_246 = 1624 := ⟨rfl, rfl⟩

/-- Proverbs 23:4 (Pym 21, 1693). -/
def v1_247 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Gimel, .Ayin],
    [.Lamed, .He, .Ayin, .Shin, .Yod, .Resh],
    [.Mem, .Bet, .Yod, .Nun, .Tav, .KafFinal],
    [.Het, .Dalet, .Lamed]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 21 ∧ verseTotal .Hebrew v1_247 = 1693 := ⟨rfl, rfl⟩

/-- Proverbs 23:5 (Pym 47, 3009). -/
def v1_248 : VerseOf .Hebrew := [
    [.He, .Tav, .Ayin, .Vav, .PeFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Vav],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Vav, .Ayin, .Yod, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 47 ∧ verseTotal .Hebrew v1_248 = 3009 := ⟨rfl, rfl⟩

/-- Proverbs 23:6 (Pym 31, 2837). -/
def v1_249 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Resh, .Ayin],
    [.Ayin, .Yod, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Alef, .Vav],
    [.Lamed, .Mem, .Tet, .Ayin, .Mem, .Tav, .Yod, .Vav]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 31 ∧ verseTotal .Hebrew v1_249 = 2837 := ⟨rfl, rfl⟩

/-- Proverbs 23:7 (Pym 40, 2455). -/
def v1_250 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Mem, .Vav],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Tav, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Vav],
    [.Bet, .Lamed],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 40 ∧ verseTotal .Hebrew v1_250 = 2455 := ⟨rfl, rfl⟩

/-- Proverbs 23:8 (Pym 29, 2692). -/
def v1_251 : VerseOf .Hebrew := [
    [.Pe, .Tav, .KafFinal],
    [.Alef, .Kaf, .Lamed, .Tav],
    [.Tav, .Qof, .Yod, .Alef, .Nun, .He],
    [.Vav, .Shin, .Het, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.He, .Nun, .Ayin, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 29 ∧ verseTotal .Hebrew v1_251 = 2692 := ⟨rfl, rfl⟩

/-- Proverbs 23:9 (Pym 29, 1362). -/
def v1_252 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Vav, .Zayin],
    [.Lamed, .Shin, .Kaf, .Lamed],
    [.Mem, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 29 ∧ verseTotal .Hebrew v1_252 = 1362 := ⟨rfl, rfl⟩

/-- Proverbs 23:10 (Pym 29, 1943). -/
def v1_253 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Gimel],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Bet, .Shin, .Dalet, .Yod],
    [.Yod, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Alef]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 29 ∧ verseTotal .Hebrew v1_253 = 1943 := ⟨rfl, rfl⟩

/-- Proverbs 23:11 (Pym 25, 1527). -/
def v1_254 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Alef, .Lamed, .MemFinal],
    [.Het, .Zayin, .Qof],
    [.He, .Vav, .Alef],
    [.Yod, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Resh, .Yod, .Bet, .MemFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 25 ∧ verseTotal .Hebrew v1_254 = 1527 := ⟨rfl, rfl⟩

/-- Proverbs 23:12 (Pym 26, 1250). -/
def v1_255 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Alef, .He],
    [.Lamed, .Mem, .Vav, .Samekh, .Resh],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Alef, .Zayin, .Nun, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh, .Yod],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 26 ∧ verseTotal .Hebrew v1_255 = 1250 := ⟨rfl, rfl⟩

/-- Proverbs 23:13 (Pym 30, 2563). -/
def v1_256 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Mem, .Nun, .Ayin],
    [.Mem, .Nun, .Ayin, .Resh],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Kaf, .Yod],
    [.Tav, .Kaf, .Nun, .Vav],
    [.Bet, .Shin, .Bet, .Tet],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 30 ∧ verseTotal .Hebrew v1_256 = 2563 := ⟨rfl, rfl⟩

/-- Proverbs 23:14 (Pym 25, 2544). -/
def v1_257 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Bet, .Shin, .Bet, .Tet],
    [.Tav, .Kaf, .Nun, .Vav],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Mem, .Shin, .Alef, .Vav, .Lamed],
    [.Tav, .Tsadi, .Yod, .Lamed]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 25 ∧ verseTotal .Hebrew v1_257 = 2544 := ⟨rfl, rfl⟩

/-- Proverbs 23:15 (Pym 23, 727). -/
def v1_258 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Lamed, .Bet, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 23 ∧ verseTotal .Hebrew v1_258 = 727 := ⟨rfl, rfl⟩

/-- Proverbs 23:16 (Pym 28, 2662). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed, .Zayin, .Nun, .He],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav, .Yod],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 28 ∧ verseTotal .Hebrew v1_259 = 2662 := ⟨rfl, rfl⟩

/-- Proverbs 23:17 (Pym 34, 1135). -/
def v1_260 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Qof, .Nun, .Alef],
    [.Lamed, .Bet, .KafFinal],
    [.Bet, .Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 34 ∧ verseTotal .Hebrew v1_260 = 1135 := ⟨rfl, rfl⟩

/-- Proverbs 23:18 (Pym 23, 2983). -/
def v1_261 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Vav, .Tav, .Qof, .Vav, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 23 ∧ verseTotal .Hebrew v1_261 = 2983 := ⟨rfl, rfl⟩

/-- Proverbs 23:19 (Pym 24, 1737). -/
def v1_262 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Alef, .Tav, .He],
    [.Bet, .Nun, .Yod],
    [.Vav, .Het, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 24 ∧ verseTotal .Hebrew v1_262 = 1737 := ⟨rfl, rfl⟩

/-- Proverbs 23:20 (Pym 24, 1248). -/
def v1_263 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Bet, .Samekh, .Bet, .Alef, .Yod],
    [.Yod, .Yod, .NunFinal],
    [.Bet, .Zayin, .Lamed, .Lamed, .Yod],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 24 ∧ verseTotal .Hebrew v1_263 = 1248 := ⟨rfl, rfl⟩

/-- Proverbs 23:21 (Pym 29, 1957). -/
def v1_264 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Samekh, .Bet, .Alef],
    [.Vav, .Zayin, .Vav, .Lamed, .Lamed],
    [.Yod, .Vav, .Resh, .Shin],
    [.Vav, .Qof, .Resh, .Ayin, .Yod, .MemFinal],
    [.Tav, .Lamed, .Bet, .Yod, .Shin],
    [.Nun, .Vav, .Mem, .He]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 29 ∧ verseTotal .Hebrew v1_264 = 1957 := ⟨rfl, rfl⟩

/-- Proverbs 23:22 (Pym 30, 1254). -/
def v1_265 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Alef, .Bet, .Yod, .KafFinal],
    [.Zayin, .He],
    [.Yod, .Lamed, .Dalet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Vav, .Zayin],
    [.Kaf, .Yod],
    [.Zayin, .Qof, .Nun, .He],
    [.Alef, .Mem, .KafFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 30 ∧ verseTotal .Hebrew v1_265 = 1254 := ⟨rfl, rfl⟩

/-- Proverbs 23:23 (Pym 27, 1751). -/
def v1_266 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Tav],
    [.Qof, .Nun, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Mem, .Kaf, .Resh],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Bet, .Yod, .Nun, .He]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 27 ∧ verseTotal .Hebrew v1_266 = 1751 := ⟨rfl, rfl⟩

/-- Proverbs 23:24 (Pym 28, 795). -/
def v1_267 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Lamed],
    [.Yod, .Gimel, .Vav, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Vav, .Lamed, .Dalet],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Bet, .Vav]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 28 ∧ verseTotal .Hebrew v1_267 = 795 := ⟨rfl, rfl⟩

/-- Proverbs 23:25 (Pym 22, 1367). -/
def v1_268 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .KafFinal],
    [.Vav, .Tav, .Gimel, .Lamed],
    [.Yod, .Vav, .Lamed, .Dalet, .Tav, .KafFinal]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 22 ∧ verseTotal .Hebrew v1_268 = 1367 := ⟨rfl, rfl⟩

/-- Proverbs 23:26 (Pym 26, 1754). -/
def v1_269 : VerseOf .Hebrew := [
    [.Tav, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Yod],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Tav, .Resh, .Tsadi, .Nun, .He]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 26 ∧ verseTotal .Hebrew v1_269 = 1754 := ⟨rfl, rfl⟩

/-- Proverbs 23:27 (Pym 26, 1421). -/
def v1_270 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Vav, .Het, .He],
    [.Ayin, .Mem, .Qof, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.Vav, .Bet, .Alef, .Resh],
    [.Tsadi, .Resh, .He],
    [.Nun, .Kaf, .Resh, .Yod, .He]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 26 ∧ verseTotal .Hebrew v1_270 = 1421 := ⟨rfl, rfl⟩

/-- Proverbs 23:28 (Pym 28, 1872). -/
def v1_271 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.He, .Yod, .Alef],
    [.Kaf, .Het, .Tav, .PeFinal],
    [.Tav, .Alef, .Resh, .Bet],
    [.Vav, .Bet, .Vav, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Tav, .Vav, .Samekh, .PeFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 28 ∧ verseTotal .Hebrew v1_271 = 1872 := ⟨rfl, rfl⟩

/-- Proverbs 23:29 (Pym 53, 2046). -/
def v1_272 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Yod],
    [.Alef, .Vav, .Yod],
    [.Lamed, .Mem, .Yod],
    [.Alef, .Bet, .Vav, .Yod],
    [.Lamed, .Mem, .Yod],
    [.Mem, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod],
    [.Shin, .Yod, .Het],
    [.Lamed, .Mem, .Yod],
    [.Pe, .Tsadi, .Ayin, .Yod, .MemFinal],
    [.Het, .Nun, .MemFinal],
    [.Lamed, .Mem, .Yod],
    [.Het, .Kaf, .Lamed, .Lamed, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 53 ∧ verseTotal .Hebrew v1_272 = 2046 := ⟨rfl, rfl⟩

/-- Proverbs 23:30 (Pym 26, 1085). -/
def v1_273 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Yod, .Yod, .NunFinal],
    [.Lamed, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Het, .Qof, .Resh],
    [.Mem, .Mem, .Samekh, .KafFinal]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 26 ∧ verseTotal .Hebrew v1_273 = 1085 := ⟨rfl, rfl⟩

/-- Proverbs 23:31 (Pym 40, 2972). -/
def v1_274 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Resh, .Alef],
    [.Yod, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Tav, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Kaf, .Yod, .Samekh],
    [.Ayin, .Yod, .Nun, .Vav],
    [.Yod, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 40 ∧ verseTotal .Hebrew v1_274 = 2972 := ⟨rfl, rfl⟩

/-- Proverbs 23:32 (Pym 24, 2249). -/
def v1_275 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Tav, .Vav],
    [.Kaf, .Nun, .Het, .Shin],
    [.Yod, .Shin, .KafFinal],
    [.Vav, .Kaf, .Tsadi, .Pe, .Ayin, .Nun, .Yod],
    [.Yod, .Pe, .Resh, .Shin]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 24 ∧ verseTotal .Hebrew v1_275 = 2249 := ⟨rfl, rfl⟩

/-- Proverbs 23:33 (Pym 27, 2175). -/
def v1_276 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Zayin, .Resh, .Vav, .Tav],
    [.Vav, .Lamed, .Bet, .KafFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Tav, .He, .Pe, .Kaf, .Vav, .Tav]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 27 ∧ verseTotal .Hebrew v1_276 = 2175 := ⟨rfl, rfl⟩

/-- Proverbs 23:34 (Pym 26, 1748). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Kaf, .Shin, .Kaf, .Bet],
    [.Bet, .Lamed, .Bet],
    [.Yod, .MemFinal],
    [.Vav, .Kaf, .Shin, .Kaf, .Bet],
    [.Bet, .Resh, .Alef, .Shin],
    [.Het, .Bet, .Lamed]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 26 ∧ verseTotal .Hebrew v1_277 = 1748 := ⟨rfl, rfl⟩

/-- Proverbs 23:35 (Pym 46, 2595). -/
def v1_278 : VerseOf .Hebrew := [
    [.He, .Kaf, .Vav, .Nun, .Yod],
    [.Bet, .Lamed],
    [.Het, .Lamed, .Yod, .Tav, .Yod],
    [.He, .Lamed, .Mem, .Vav, .Nun, .Yod],
    [.Bet, .Lamed],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .Tav, .Yod],
    [.Alef, .Qof, .Yod, .TsadiFinal],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Alef, .Bet, .Qof, .Shin, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 46 ∧ verseTotal .Hebrew v1_278 = 2595 := ⟨rfl, rfl⟩

/-- Proverbs 24:1 (Pym 29, 2956). -/
def v1_279 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Qof, .Nun, .Alef],
    [.Bet, .Alef, .Nun, .Shin, .Yod],
    [.Resh, .Ayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Alef, .Vav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 29 ∧ verseTotal .Hebrew v1_279 = 2956 := ⟨rfl, rfl⟩

/-- Proverbs 24:2 (Pym 27, 2071). -/
def v1_280 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Dalet],
    [.Yod, .He, .Gimel, .He],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Ayin, .Mem, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Dalet, .Bet, .Resh, .Nun, .He]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 27 ∧ verseTotal .Hebrew v1_280 = 2071 := ⟨rfl, rfl⟩

/-- Proverbs 24:3 (Pym 25, 1561). -/
def v1_281 : VerseOf .Hebrew := [
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Yod, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Vav, .Bet, .Tav, .Bet, .Vav, .Nun, .He],
    [.Yod, .Tav, .Kaf, .Vav, .Nun, .NunFinal]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 25 ∧ verseTotal .Hebrew v1_281 = 1561 := ⟨rfl, rfl⟩

/-- Proverbs 24:4 (Pym 28, 1428). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Dalet, .Ayin, .Tav],
    [.Het, .Dalet, .Resh, .Yod, .MemFinal],
    [.Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Vav, .NunFinal],
    [.Yod, .Qof, .Resh],
    [.Vav, .Nun, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 28 ∧ verseTotal .Hebrew v1_282 = 1428 := ⟨rfl, rfl⟩

/-- Proverbs 24:5 (Pym 23, 1348). -/
def v1_283 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Resh],
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Vav, .Zayin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Dalet, .Ayin, .Tav],
    [.Mem, .Alef, .Mem, .TsadiFinal],
    [.Kaf, .Het]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 23 ∧ verseTotal .Hebrew v1_283 = 1348 := ⟨rfl, rfl⟩

/-- Proverbs 24:6 (Pym 33, 2993). -/
def v1_284 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Tav, .Het, .Bet, .Lamed, .Vav, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Tav, .Shin, .Vav, .Ayin, .He],
    [.Bet, .Resh, .Bet],
    [.Yod, .Vav, .Ayin, .TsadiFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 33 ∧ verseTotal .Hebrew v1_284 = 2993 := ⟨rfl, rfl⟩

/-- Proverbs 24:7 (Pym 29, 2400). -/
def v1_285 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Mem, .Vav, .Tav],
    [.Lamed, .Alef, .Vav, .Yod, .Lamed],
    [.Het, .Kaf, .Mem, .Vav, .Tav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.Pe, .Yod, .He, .Vav]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 29 ∧ verseTotal .Hebrew v1_285 = 2400 := ⟨rfl, rfl⟩

/-- Proverbs 24:8 (Pym 23, 1603). -/
def v1_286 : VerseOf .Hebrew := [
    [.Mem, .Het, .Shin, .Bet],
    [.Lamed, .He, .Resh, .Ayin],
    [.Lamed, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Yod, .Qof, .Resh, .Alef, .Vav]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 23 ∧ verseTotal .Hebrew v1_286 = 1603 := ⟨rfl, rfl⟩

/-- Proverbs 24:9 (Pym 23, 2381). -/
def v1_287 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Tav],
    [.Alef, .Vav, .Lamed, .Tav],
    [.Het, .Tet, .Alef, .Tav],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Lamed, .TsadiFinal]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 23 ∧ verseTotal .Hebrew v1_287 = 2381 := ⟨rfl, rfl⟩

/-- Proverbs 24:10 (Pym 19, 1791). -/
def v1_288 : VerseOf .Hebrew := [
    [.He, .Tav, .Resh, .Pe, .Yod, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Tsadi, .Resh],
    [.Kaf, .Het, .Kaf, .He]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 19 ∧ verseTotal .Hebrew v1_288 = 1791 := ⟨rfl, rfl⟩

/-- Proverbs 24:11 (Pym 28, 1907). -/
def v1_289 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Lamed],
    [.Lamed, .Qof, .Het, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .Tet, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Gimel],
    [.Alef, .MemFinal],
    [.Tav, .Het, .Shin, .Vav, .KafFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 28 ∧ verseTotal .Hebrew v1_289 = 1907 := ⟨rfl, rfl⟩

/-- Proverbs 24:12 (Pym 62, 3433). -/
def v1_290 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.He, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Zayin, .He],
    [.He, .Lamed, .Alef],
    [.Tav, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Vav, .Nun, .Tsadi, .Resh],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Pe, .Ayin, .Lamed, .Vav]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 62 ∧ verseTotal .Hebrew v1_290 = 3433 := ⟨rfl, rfl⟩

/-- Proverbs 24:13 (Pym 27, 1696). -/
def v1_291 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Bet, .Shin],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Vav, .Nun, .Pe, .Tav],
    [.Mem, .Tav, .Vav, .Qof],
    [.Ayin, .Lamed],
    [.Het, .Kaf, .KafFinal]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 27 ∧ verseTotal .Hebrew v1_291 = 1696 := ⟨rfl, rfl⟩

/-- Proverbs 24:14 (Pym 40, 4192). -/
def v1_292 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Dalet, .Ayin, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Lamed, .Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav],
    [.Vav, .Yod, .Shin],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Vav, .Tav, .Qof, .Vav, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 40 ∧ verseTotal .Hebrew v1_292 = 4192 := ⟨rfl, rfl⟩

/-- Proverbs 24:15 (Pym 27, 2536). -/
def v1_293 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Resh, .Bet],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Nun, .Vav, .He],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Dalet, .Dalet],
    [.Resh, .Bet, .Tsadi, .Vav]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 27 ∧ verseTotal .Hebrew v1_293 = 2536 := ⟨rfl, rfl⟩

/-- Proverbs 24:16 (Pym 31, 2147). -/
def v1_294 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Qof, .MemFinal],
    [.Vav, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .Resh, .Ayin, .He]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 31 ∧ verseTotal .Hebrew v1_294 = 2147 := ⟨rfl, rfl⟩

/-- Proverbs 24:17 (Pym 30, 1480). -/
def v1_295 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Pe, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Het],
    [.Vav, .Bet, .Kaf, .Shin, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Gimel, .Lamed],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 30 ∧ verseTotal .Hebrew v1_295 = 1480 := ⟨rfl, rfl⟩

/-- Proverbs 24:18 (Pym 32, 1362). -/
def v1_296 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Pe, .Vav]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 32 ∧ verseTotal .Hebrew v1_296 = 1362 := ⟨rfl, rfl⟩

/-- Proverbs 24:19 (Pym 24, 2605). -/
def v1_297 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .Het, .Resh],
    [.Bet, .Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Nun, .Alef],
    [.Bet, .Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 24 ∧ verseTotal .Hebrew v1_297 = 2605 := ⟨rfl, rfl⟩

/-- Proverbs 24:20 (Pym 27, 2374). -/
def v1_298 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Lamed, .Resh, .Ayin],
    [.Nun, .Resh],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .KafFinal]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 27 ∧ verseTotal .Hebrew v1_298 = 2374 := ⟨rfl, rfl⟩

/-- Proverbs 24:21 (Pym 30, 2415). -/
def v1_299 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Ayin, .Resh, .Bet]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 30 ∧ verseTotal .Hebrew v1_299 = 2415 := ⟨rfl, rfl⟩

/-- Proverbs 24:22 (Pym 29, 1407). -/
def v1_300 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .MemFinal],
    [.Vav, .Pe, .Yod, .Dalet],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 29 ∧ verseTotal .Hebrew v1_300 = 1407 := ⟨rfl, rfl⟩

/-- Proverbs 24:23 (Pym 28, 1112). -/
def v1_301 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Lamed, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.He, .Kaf, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Bet, .Lamed],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 28 ∧ verseTotal .Hebrew v1_301 = 1112 := ⟨rfl, rfl⟩

/-- Proverbs 24:24 (Pym 35, 1999). -/
def v1_302 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Tav, .He],
    [.Yod, .Qof, .Bet, .He, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Zayin, .Ayin, .Mem, .Vav, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 35 ∧ verseTotal .Hebrew v1_302 = 1999 := ⟨rfl, rfl⟩

/-- Proverbs 24:25 (Pym 30, 1549). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Vav, .Kaf, .Yod, .Het, .Yod, .MemFinal],
    [.Yod, .Nun, .Ayin, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 30 ∧ verseTotal .Hebrew v1_303 = 1549 := ⟨rfl, rfl⟩

/-- Proverbs 24:26 (Pym 22, 1976). -/
def v1_304 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Yod, .Shin, .Qof],
    [.Mem, .Shin, .Yod, .Bet],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Nun, .Kaf, .Het, .Yod, .MemFinal]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 22 ∧ verseTotal .Hebrew v1_304 = 1976 := ⟨rfl, rfl⟩

/-- Proverbs 24:27 (Pym 36, 2647). -/
def v1_305 : VerseOf .Hebrew := [
    [.He, .Kaf, .NunFinal],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .KafFinal],
    [.Vav, .Ayin, .Tav, .Dalet, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .Bet, .Nun, .Yod, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 36 ∧ verseTotal .Hebrew v1_305 = 2647 := ⟨rfl, rfl⟩

/-- Proverbs 24:28 (Pym 26, 2623). -/
def v1_306 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Ayin, .Dalet],
    [.Het, .Nun, .MemFinal],
    [.Bet, .Resh, .Ayin, .KafFinal],
    [.Vav, .He, .Pe, .Tav, .Yod, .Tav],
    [.Bet, .Shin, .Pe, .Tav, .Yod, .KafFinal]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 26 ∧ verseTotal .Hebrew v1_306 = 2623 := ⟨rfl, rfl⟩

/-- Proverbs 24:29 (Pym 36, 2950). -/
def v1_307 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Yod, .Bet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Ayin, .Lamed, .Vav]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 36 ∧ verseTotal .Hebrew v1_307 = 2950 := ⟨rfl, rfl⟩

/-- Proverbs 24:30 (Pym 30, 2303). -/
def v1_308 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .He],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Tsadi, .Lamed],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Resh, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Bet]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 30 ∧ verseTotal .Hebrew v1_308 = 2303 := ⟨rfl, rfl⟩

/-- Proverbs 24:31 (Pym 42, 1889). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed, .He],
    [.Kaf, .Lamed, .Vav],
    [.Qof, .Mem, .Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Vav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Het, .Resh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Resh],
    [.Alef, .Bet, .Nun, .Yod, .Vav],
    [.Nun, .He, .Resh, .Samekh, .He]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 42 ∧ verseTotal .Hebrew v1_309 = 1889 := ⟨rfl, rfl⟩

/-- Proverbs 24:32 (Pym 30, 2336). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Zayin, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Yod, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Mem, .Vav, .Samekh, .Resh]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 30 ∧ verseTotal .Hebrew v1_310 = 2336 := ⟨rfl, rfl⟩

/-- Proverbs 24:33 (Pym 30, 2541). -/
def v1_311 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Tet],
    [.Shin, .Nun, .Vav, .Tav],
    [.Mem, .Ayin, .Tet],
    [.Tav, .Nun, .Vav, .Mem, .Vav, .Tav],
    [.Mem, .Ayin, .Tet],
    [.Het, .Bet, .Qof],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Bet]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 30 ∧ verseTotal .Hebrew v1_311 = 2541 := ⟨rfl, rfl⟩

/-- Proverbs 24:34 (Pym 26, 1802). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Resh, .Yod, .Shin, .KafFinal],
    [.Vav, .Mem, .Het, .Samekh, .Resh, .Yod, .KafFinal],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Mem, .Gimel, .NunFinal]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 26 ∧ verseTotal .Hebrew v1_312 = 1802 := ⟨rfl, rfl⟩

/-- Proverbs 25:1 (Pym 39, 2537). -/
def v1_313 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Lamed, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Tav, .Yod, .Qof, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 39 ∧ verseTotal .Hebrew v1_313 = 2537 := ⟨rfl, rfl⟩

/-- Proverbs 25:2 (Pym 30, 1669). -/
def v1_314 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Samekh, .Tav, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Kaf, .Bet, .Dalet],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Het, .Qof, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 30 ∧ verseTotal .Hebrew v1_314 = 1669 := ⟨rfl, rfl⟩

/-- Proverbs 25:3 (Pym 30, 1750). -/
def v1_315 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Mem, .Qof],
    [.Vav, .Lamed, .Bet],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Qof, .Resh]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 30 ∧ verseTotal .Hebrew v1_315 = 1750 := ⟨rfl, rfl⟩

/-- Proverbs 25:4 (Pym 23, 904). -/
def v1_316 : VerseOf .Hebrew := [
    [.He, .Gimel, .Vav],
    [.Samekh, .Yod, .Gimel, .Yod, .MemFinal],
    [.Mem, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Tsadi, .Resh, .PeFinal],
    [.Kaf, .Lamed, .Yod]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 23 ∧ verseTotal .Hebrew v1_316 = 904 := ⟨rfl, rfl⟩

/-- Proverbs 25:5 (Pym 26, 1219). -/
def v1_317 : VerseOf .Hebrew := [
    [.He, .Gimel, .Vav],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Kaf, .Vav, .NunFinal],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Kaf, .Samekh, .Alef, .Vav]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 26 ∧ verseTotal .Hebrew v1_317 = 1219 := ⟨rfl, rfl⟩

/-- Proverbs 25:6 (Pym 31, 2126). -/
def v1_318 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .He, .Dalet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 31 ∧ verseTotal .Hebrew v1_318 = 2126 := ⟨rfl, rfl⟩

/-- Proverbs 25:7 (Pym 42, 2092). -/
def v1_319 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed, .He],
    [.He, .Nun, .He],
    [.Mem, .He, .Shin, .Pe, .Yod, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 42 ∧ verseTotal .Hebrew v1_319 = 2092 := ⟨rfl, rfl⟩

/-- Proverbs 25:8 (Pym 38, 3393). -/
def v1_320 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tsadi, .Alef],
    [.Lamed, .Resh, .Bet],
    [.Mem, .He, .Resh],
    [.Pe, .NunFinal],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Bet, .He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Resh, .Ayin, .KafFinal]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 38 ∧ verseTotal .Hebrew v1_320 = 3393 := ⟨rfl, rfl⟩

/-- Proverbs 25:9 (Pym 24, 1884). -/
def v1_321 : VerseOf .Hebrew := [
    [.Resh, .Yod, .Bet, .KafFinal],
    [.Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Vav, .Samekh, .Vav, .Dalet],
    [.Alef, .Het, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Lamed]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 24 ∧ verseTotal .Hebrew v1_321 = 1884 := ⟨rfl, rfl⟩

/-- Proverbs 25:10 (Pym 21, 1813). -/
def v1_322 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Het, .Samekh, .Dalet, .KafFinal],
    [.Shin, .Mem, .Ayin],
    [.Vav, .Dalet, .Bet, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 21 ∧ verseTotal .Hebrew v1_322 = 1813 := ⟨rfl, rfl⟩

/-- Proverbs 25:11 (Pym 31, 2115). -/
def v1_323 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Vav, .Het, .Yod],
    [.Zayin, .He, .Bet],
    [.Bet, .Mem, .Shin, .Kaf, .Yod, .Vav, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 31 ∧ verseTotal .Hebrew v1_323 = 2115 := ⟨rfl, rfl⟩

/-- Proverbs 25:12 (Pym 30, 1745). -/
def v1_324 : VerseOf .Hebrew := [
    [.Nun, .Zayin, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Het, .Lamed, .Yod],
    [.Kaf, .Tav, .MemFinal],
    [.Mem, .Vav, .Kaf, .Yod, .Het],
    [.Het, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Zayin, .NunFinal],
    [.Shin, .Mem, .Ayin, .Tav]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 30 ∧ verseTotal .Hebrew v1_324 = 1745 := ⟨rfl, rfl⟩

/-- Proverbs 25:13 (Pym 41, 3005). -/
def v1_325 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Nun, .Tav],
    [.Shin, .Lamed, .Gimel],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Tsadi, .Yod, .Resh],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Lamed, .Shin, .Lamed, .Het, .Yod, .Vav],
    [.Vav, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Yod, .Shin, .Yod, .Bet]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 41 ∧ verseTotal .Hebrew v1_325 = 3005 := ⟨rfl, rfl⟩

/-- Proverbs 25:14 (Pym 32, 3299). -/
def v1_326 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tav, .He, .Lamed, .Lamed],
    [.Bet, .Mem, .Tav, .Tav],
    [.Shin, .Qof, .Resh]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 32 ∧ verseTotal .Hebrew v1_326 = 3299 := ⟨rfl, rfl⟩

/-- Proverbs 25:15 (Pym 31, 2861). -/
def v1_327 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Yod, .Pe, .Tav, .He],
    [.Qof, .Tsadi, .Yod, .NunFinal],
    [.Vav, .Lamed, .Shin, .Vav, .NunFinal],
    [.Resh, .Kaf, .He],
    [.Tav, .Shin, .Bet, .Resh],
    [.Gimel, .Resh, .MemFinal]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 31 ∧ verseTotal .Hebrew v1_327 = 2861 := ⟨rfl, rfl⟩

/-- Proverbs 25:16 (Pym 27, 2398). -/
def v1_328 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Shin],
    [.Mem, .Tsadi, .Alef, .Tav],
    [.Alef, .Kaf, .Lamed],
    [.Dalet, .Yod, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Bet, .Ayin, .Nun, .Vav],
    [.Vav, .He, .Qof, .Alef, .Tav, .Vav]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 27 ∧ verseTotal .Hebrew v1_328 = 2398 := ⟨rfl, rfl⟩

/-- Proverbs 25:17 (Pym 26, 2209). -/
def v1_329 : VerseOf .Hebrew := [
    [.He, .Qof, .Resh],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Pe, .NunFinal],
    [.Yod, .Shin, .Bet, .Ayin, .KafFinal],
    [.Vav, .Shin, .Nun, .Alef, .KafFinal]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 26 ∧ verseTotal .Hebrew v1_329 = 2209 := ⟨rfl, rfl⟩

/-- Proverbs 25:18 (Pym 31, 2339). -/
def v1_330 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Yod, .TsadiFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Vav, .Het, .TsadiFinal],
    [.Shin, .Nun, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Nun, .He],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Resh]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 31 ∧ verseTotal .Hebrew v1_330 = 2339 := ⟨rfl, rfl⟩

/-- Proverbs 25:19 (Pym 29, 1811). -/
def v1_331 : VerseOf .Hebrew := [
    [.Shin, .NunFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Resh, .Gimel, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet, .Tav],
    [.Mem, .Bet, .Tet, .Het],
    [.Bet, .Vav, .Gimel, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 29 ∧ verseTotal .Hebrew v1_331 = 1811 := ⟨rfl, rfl⟩

/-- Proverbs 25:20 (Pym 36, 2839). -/
def v1_332 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Dalet, .He],
    [.Bet, .Gimel, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .He],
    [.Het, .Mem, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Nun, .Tav, .Resh],
    [.Vav, .Shin, .Resh],
    [.Bet, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Resh, .Ayin]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 36 ∧ verseTotal .Hebrew v1_332 = 2839 := ⟨rfl, rfl⟩

/-- Proverbs 25:21 (Pym 32, 1513). -/
def v1_333 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Resh, .Ayin, .Bet],
    [.Shin, .Nun, .Alef, .KafFinal],
    [.He, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Tsadi, .Mem, .Alef],
    [.He, .Shin, .Qof, .He, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 32 ∧ verseTotal .Hebrew v1_333 = 1513 := ⟨rfl, rfl⟩

/-- Proverbs 25:22 (Pym 30, 2009). -/
def v1_334 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Het, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Het, .Tav, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 30 ∧ verseTotal .Hebrew v1_334 = 2009 := ⟨rfl, rfl⟩

/-- Proverbs 25:23 (Pym 33, 2706). -/
def v1_335 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Tav, .Het, .Vav, .Lamed, .Lamed],
    [.Gimel, .Shin, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Nun, .Zayin, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Samekh, .Tav, .Resh]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 33 ∧ verseTotal .Hebrew v1_335 = 2706 := ⟨rfl, rfl⟩

/-- Proverbs 25:24 (Pym 30, 2874). -/
def v1_336 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Shin, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Tav],
    [.Gimel, .Gimel],
    [.Mem, .Alef, .Shin, .Tav],
    [.Mem, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Het, .Bet, .Resh]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 30 ∧ verseTotal .Hebrew v1_336 = 2874 := ⟨rfl, rfl⟩

/-- Proverbs 25:25 (Pym 34, 2263). -/
def v1_337 : VerseOf .Hebrew := [
    [.Mem, .Yod, .MemFinal],
    [.Qof, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Ayin, .Yod, .Pe, .He],
    [.Vav, .Shin, .Mem, .Vav, .Ayin, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Het, .Qof]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 34 ∧ verseTotal .Hebrew v1_337 = 2263 := ⟨rfl, rfl⟩

/-- Proverbs 25:26 (Pym 30, 2893). -/
def v1_338 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Nun, .Resh, .Pe, .Shin],
    [.Vav, .Mem, .Qof, .Vav, .Resh],
    [.Mem, .Shin, .Het, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Tet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Shin, .Ayin]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 30 ∧ verseTotal .Hebrew v1_338 = 2893 := ⟨rfl, rfl⟩

/-- Proverbs 25:27 (Pym 28, 1430). -/
def v1_339 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Lamed],
    [.Dalet, .Bet, .Shin],
    [.He, .Resh, .Bet, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Vav, .Het, .Qof, .Resh],
    [.Kaf, .Bet, .Dalet, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 28 ∧ verseTotal .Hebrew v1_339 = 1430 := ⟨rfl, rfl⟩

/-- Proverbs 25:28 (Pym 33, 2304). -/
def v1_340 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Resh],
    [.Pe, .Resh, .Vav, .Tsadi, .He],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Vav, .Mem, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Ayin, .Tsadi, .Resh],
    [.Lamed, .Resh, .Vav, .Het, .Vav]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 33 ∧ verseTotal .Hebrew v1_340 = 2304 := ⟨rfl, rfl⟩

/-- Proverbs 26:1 (Pym 35, 1577). -/
def v1_341 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Lamed, .Gimel],
    [.Bet, .Qof, .Yod, .TsadiFinal],
    [.Vav, .Kaf, .Mem, .Tet, .Resh],
    [.Bet, .Qof, .Tsadi, .Yod, .Resh],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Alef, .Vav, .He],
    [.Lamed, .Kaf, .Samekh, .Yod, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 35 ∧ verseTotal .Hebrew v1_341 = 1577 := ⟨rfl, rfl⟩

/-- Proverbs 26:2 (Pym 32, 2264). -/
def v1_342 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Lamed, .Nun, .Vav, .Dalet],
    [.Kaf, .Dalet, .Resh, .Vav, .Resh],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.Kaf, .NunFinal],
    [.Qof, .Lamed, .Lamed, .Tav],
    [.Het, .Nun, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 32 ∧ verseTotal .Hebrew v1_342 = 2264 := ⟨rfl, rfl⟩

/-- Proverbs 26:3 (Pym 28, 1724). -/
def v1_343 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Tet],
    [.Lamed, .Samekh, .Vav, .Samekh],
    [.Mem, .Tav, .Gimel],
    [.Lamed, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Shin, .Bet, .Tet],
    [.Lamed, .Gimel, .Vav],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 28 ∧ verseTotal .Hebrew v1_343 = 1724 := ⟨rfl, rfl⟩

/-- Proverbs 26:4 (Pym 28, 2460). -/
def v1_344 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Ayin, .NunFinal],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Kaf, .Alef, .Vav, .Lamed, .Tav, .Vav],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Vav, .He],
    [.Lamed, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 28 ∧ verseTotal .Hebrew v1_344 = 2460 := ⟨rfl, rfl⟩

/-- Proverbs 26:5 (Pym 28, 1084). -/
def v1_345 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Kaf, .Alef, .Vav, .Lamed, .Tav, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 28 ∧ verseTotal .Hebrew v1_345 = 1084 := ⟨rfl, rfl⟩

/-- Proverbs 26:6 (Pym 30, 2061). -/
def v1_346 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Tsadi, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Het, .Mem, .Samekh],
    [.Shin, .Tav, .He],
    [.Shin, .Lamed, .Het],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Samekh, .Yod, .Lamed]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 30 ∧ verseTotal .Hebrew v1_346 = 2061 := ⟨rfl, rfl⟩

/-- Proverbs 26:7 (Pym 25, 1326). -/
def v1_347 : VerseOf .Hebrew := [
    [.Dalet, .Lamed, .Yod, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Mem, .Pe, .Samekh, .Het],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .Pe, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 25 ∧ verseTotal .Hebrew v1_347 = 1326 := ⟨rfl, rfl⟩

/-- Proverbs 26:8 (Pym 29, 1617). -/
def v1_348 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Resh, .Vav, .Resh],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .Mem, .Resh, .Gimel, .Mem, .He],
    [.Kaf, .NunFinal],
    [.Nun, .Vav, .Tav, .NunFinal],
    [.Lamed, .Kaf, .Samekh, .Yod, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 29 ∧ verseTotal .Hebrew v1_348 = 1617 := ⟨rfl, rfl⟩

/-- Proverbs 26:9 (Pym 26, 1307). -/
def v1_349 : VerseOf .Hebrew := [
    [.Het, .Vav, .Het],
    [.Ayin, .Lamed, .He],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Kaf, .Vav, .Resh],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .Pe, .Yod],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 26 ∧ verseTotal .Hebrew v1_349 = 1307 := ⟨rfl, rfl⟩

/-- Proverbs 26:10 (Pym 26, 1860). -/
def v1_350 : VerseOf .Hebrew := [
    [.Resh, .Bet],
    [.Mem, .Het, .Vav, .Lamed, .Lamed],
    [.Kaf, .Lamed],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 26 ∧ verseTotal .Hebrew v1_350 = 1860 := ⟨rfl, rfl⟩

/-- Proverbs 26:11 (Pym 25, 1507). -/
def v1_351 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed, .Bet],
    [.Shin, .Bet],
    [.Ayin, .Lamed],
    [.Qof, .Alef, .Vav],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Shin, .Vav, .Nun, .He],
    [.Bet, .Alef, .Vav, .Lamed, .Tav, .Vav]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 25 ∧ verseTotal .Hebrew v1_351 = 1507 := ⟨rfl, rfl⟩

/-- Proverbs 26:12 (Pym 29, 1935). -/
def v1_352 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Tav, .Qof, .Vav, .He],
    [.Lamed, .Kaf, .Samekh, .Yod, .Lamed],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 29 ∧ verseTotal .Hebrew v1_352 = 1935 := ⟨rfl, rfl⟩

/-- Proverbs 26:13 (Pym 25, 1889). -/
def v1_353 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Ayin, .Tsadi, .Lamed],
    [.Shin, .Het, .Lamed],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Resh, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.He, .Resh, .Het, .Bet, .Vav, .Tav]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 25 ∧ verseTotal .Hebrew v1_353 = 1889 := ⟨rfl, rfl⟩

/-- Proverbs 26:14 (Pym 24, 2063). -/
def v1_354 : VerseOf .Hebrew := [
    [.He, .Dalet, .Lamed, .Tav],
    [.Tav, .Samekh, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.Tsadi, .Yod, .Resh, .He],
    [.Vav, .Ayin, .Tsadi, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Tav, .Vav]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 24 ∧ verseTotal .Hebrew v1_354 = 2063 := ⟨rfl, rfl⟩

/-- Proverbs 26:15 (Pym 29, 1404). -/
def v1_355 : VerseOf .Hebrew := [
    [.Tet, .Mem, .NunFinal],
    [.Ayin, .Tsadi, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Tsadi, .Lamed, .Het, .Tav],
    [.Nun, .Lamed, .Alef, .He],
    [.Lamed, .He, .Shin, .Yod, .Bet, .He],
    [.Alef, .Lamed],
    [.Pe, .Yod, .Vav]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 29 ∧ verseTotal .Hebrew v1_355 = 1404 := ⟨rfl, rfl⟩

/-- Proverbs 26:16 (Pym 25, 1304). -/
def v1_356 : VerseOf .Hebrew := [
    [.Het, .Kaf, .MemFinal],
    [.Ayin, .Tsadi, .Lamed],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Mem, .Shin, .Bet, .Ayin, .He],
    [.Mem, .Shin, .Yod, .Bet, .Yod],
    [.Tet, .Ayin, .MemFinal]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 25 ∧ verseTotal .Hebrew v1_356 = 1304 := ⟨rfl, rfl⟩

/-- Proverbs 26:17 (Pym 30, 1650). -/
def v1_357 : VerseOf .Hebrew := [
    [.Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Ayin, .Bet, .Resh],
    [.Mem, .Tav, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Yod, .Bet],
    [.Lamed, .Alef],
    [.Lamed, .Vav]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 30 ∧ verseTotal .Hebrew v1_357 = 1650 := ⟨rfl, rfl⟩

/-- Proverbs 26:18 (Pym 23, 1507). -/
def v1_358 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Tav, .Lamed, .He, .Lamed, .He],
    [.He, .Yod, .Resh, .He],
    [.Zayin, .Qof, .Yod, .MemFinal],
    [.Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Mem, .Vav, .Tav]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 23 ∧ verseTotal .Hebrew v1_358 = 1507 := ⟨rfl, rfl⟩

/-- Proverbs 26:19 (Pym 28, 2100). -/
def v1_359 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Mem, .He],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Alef],
    [.Mem, .Shin, .Het, .Qof],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 28 ∧ verseTotal .Hebrew v1_359 = 2100 := ⟨rfl, rfl⟩

/-- Proverbs 26:20 (Pym 31, 2363). -/
def v1_360 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Pe, .Samekh],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Kaf, .Bet, .He],
    [.Alef, .Shin],
    [.Vav, .Bet, .Alef, .Yod, .NunFinal],
    [.Nun, .Resh, .Gimel, .NunFinal],
    [.Yod, .Shin, .Tav, .Qof],
    [.Mem, .Dalet, .Vav, .NunFinal]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 31 ∧ verseTotal .Hebrew v1_360 = 2363 := ⟨rfl, rfl⟩

/-- Proverbs 26:21 (Pym 35, 1921). -/
def v1_361 : VerseOf .Hebrew := [
    [.Pe, .Het, .MemFinal],
    [.Lamed, .Gimel, .Het, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Alef, .Shin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Het, .Resh, .Het, .Resh],
    [.Resh, .Yod, .Bet]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 35 ∧ verseTotal .Hebrew v1_361 = 1921 := ⟨rfl, rfl⟩

/-- Proverbs 26:22 (Pym 30, 1658). -/
def v1_362 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Resh, .Gimel, .NunFinal],
    [.Kaf, .Mem, .Tav, .Lamed, .He, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Het, .Dalet, .Resh, .Yod],
    [.Bet, .Tet, .NunFinal]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 30 ∧ verseTotal .Hebrew v1_362 = 1658 := ⟨rfl, rfl⟩

/-- Proverbs 26:23 (Pym 32, 2428). -/
def v1_363 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .PeFinal],
    [.Samekh, .Yod, .Gimel, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Pe, .He],
    [.Ayin, .Lamed],
    [.Het, .Resh, .Shin],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Dalet, .Lamed, .Qof, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet],
    [.Resh, .Ayin]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 32 ∧ verseTotal .Hebrew v1_363 = 2428 := ⟨rfl, rfl⟩

/-- Proverbs 26:24 (Pym 27, 2746). -/
def v1_364 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Pe, .Tav, .Vav],
    [.Yod, .Nun, .Kaf, .Resh],
    [.Shin, .Vav, .Nun, .Alef],
    [.Vav, .Bet, .Qof, .Resh, .Bet, .Vav],
    [.Yod, .Shin, .Yod, .Tav],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 27 ∧ verseTotal .Hebrew v1_364 = 2746 := ⟨rfl, rfl⟩

/-- Proverbs 26:25 (Pym 33, 2146). -/
def v1_365 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Het, .Nun, .NunFinal],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .NunFinal],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Bet, .Lamed, .Bet, .Vav]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 33 ∧ verseTotal .Hebrew v1_365 = 2146 := ⟨rfl, rfl⟩

/-- Proverbs 26:26 (Pym 26, 2491). -/
def v1_366 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Samekh, .He],
    [.Shin, .Nun, .Alef, .He],
    [.Bet, .Mem, .Shin, .Alef, .Vav, .NunFinal],
    [.Tav, .Gimel, .Lamed, .He],
    [.Resh, .Ayin, .Tav, .Vav],
    [.Bet, .Qof, .He, .Lamed]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 26 ∧ verseTotal .Hebrew v1_366 = 2491 := ⟨rfl, rfl⟩

/-- Proverbs 26:27 (Pym 26, 1937). -/
def v1_367 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .He],
    [.Shin, .Het, .Tav],
    [.Bet, .He],
    [.Yod, .Pe, .Lamed],
    [.Vav, .Gimel, .Lamed, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Tav, .Shin, .Vav, .Bet]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 26 ∧ verseTotal .Hebrew v1_367 = 1937 := ⟨rfl, rfl⟩

/-- Proverbs 26:28 (Pym 29, 2058). -/
def v1_368 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Shin, .Qof, .Resh],
    [.Yod, .Shin, .Nun, .Alef],
    [.Dalet, .Kaf, .Yod, .Vav],
    [.Vav, .Pe, .He],
    [.Het, .Lamed, .Qof],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Dalet, .Het, .He]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 29 ∧ verseTotal .Hebrew v1_368 = 2058 := ⟨rfl, rfl⟩

/-- Proverbs 27:1 (Pym 29, 1882). -/
def v1_369 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .He, .Lamed, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin],
    [.Mem, .He],
    [.Yod, .Lamed, .Dalet],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 29 ∧ verseTotal .Hebrew v1_369 = 1882 := ⟨rfl, rfl⟩

/-- Proverbs 27:2 (Pym 25, 1576). -/
def v1_370 : VerseOf .Hebrew := [
    [.Yod, .He, .Lamed, .Lamed, .KafFinal],
    [.Zayin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Yod, .KafFinal],
    [.Nun, .Kaf, .Resh, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .KafFinal]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 25 ∧ verseTotal .Hebrew v1_370 = 1576 := ⟨rfl, rfl⟩

/-- Proverbs 27:3 (Pym 31, 897). -/
def v1_371 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Dalet],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Nun, .Tet, .Lamed],
    [.He, .Het, .Vav, .Lamed],
    [.Vav, .Kaf, .Ayin, .Samekh],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 31 ∧ verseTotal .Hebrew v1_371 = 897 := ⟨rfl, rfl⟩

/-- Proverbs 27:4 (Pym 31, 1679). -/
def v1_372 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Zayin, .Resh, .Yod, .Vav, .Tav],
    [.Het, .Mem, .He],
    [.Vav, .Shin, .Tet, .PeFinal],
    [.Alef, .PeFinal],
    [.Vav, .Mem, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Qof, .Nun, .Alef, .He]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 31 ∧ verseTotal .Hebrew v1_372 = 1679 := ⟨rfl, rfl⟩

/-- Proverbs 27:5 (Pym 23, 2087). -/
def v1_373 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet, .He],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Mem, .Gimel, .Lamed, .He],
    [.Mem, .Alef, .He, .Bet, .He],
    [.Mem, .Samekh, .Tav, .Resh, .Tav]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 23 ∧ verseTotal .Hebrew v1_373 = 2087 := ⟨rfl, rfl⟩

/-- Proverbs 27:6 (Pym 31, 2810). -/
def v1_374 : VerseOf .Hebrew := [
    [.Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Pe, .Tsadi, .Ayin, .Yod],
    [.Alef, .Vav, .He, .Bet],
    [.Vav, .Nun, .Ayin, .Tav, .Resh, .Vav, .Tav],
    [.Nun, .Shin, .Yod, .Qof, .Vav, .Tav],
    [.Shin, .Vav, .Nun, .Alef]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 31 ∧ verseTotal .Hebrew v1_374 = 2810 := ⟨rfl, rfl⟩

/-- Proverbs 27:7 (Pym 30, 3354). -/
def v1_375 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin],
    [.Shin, .Bet, .Ayin, .He],
    [.Tav, .Bet, .Vav, .Samekh],
    [.Nun, .Pe, .Tav],
    [.Vav, .Nun, .Pe, .Shin],
    [.Resh, .Ayin, .Bet, .He],
    [.Kaf, .Lamed],
    [.Mem, .Resh],
    [.Mem, .Tav, .Vav, .Qof]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 30 ∧ verseTotal .Hebrew v1_375 = 3354 := ⟨rfl, rfl⟩

/-- Proverbs 27:8 (Pym 30, 1782). -/
def v1_376 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Nun, .Vav, .Dalet, .Dalet, .Tav],
    [.Mem, .NunFinal],
    [.Qof, .Nun, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Nun, .Vav, .Dalet, .Dalet],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 30 ∧ verseTotal .Hebrew v1_376 = 1782 := ⟨rfl, rfl⟩

/-- Proverbs 27:9 (Pym 29, 3352). -/
def v1_377 : VerseOf .Hebrew := [
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Qof, .Tet, .Resh, .Tav],
    [.Yod, .Shin, .Mem, .Het],
    [.Lamed, .Bet],
    [.Vav, .Mem, .Tav, .Qof],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .Ayin, .Tsadi, .Tav],
    [.Nun, .Pe, .Shin]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 29 ∧ verseTotal .Hebrew v1_377 = 3352 := ⟨rfl, rfl⟩

/-- Proverbs 27:10 (Pym 56, 3162). -/
def v1_378 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .KafFinal],
    [.Vav, .Resh, .Ayin, .He],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Shin, .Kaf, .NunFinal],
    [.Qof, .Resh, .Vav, .Bet],
    [.Mem, .Alef, .Het],
    [.Resh, .Het, .Vav, .Qof]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 56 ∧ verseTotal .Hebrew v1_378 = 3162 := ⟨rfl, rfl⟩

/-- Proverbs 27:11 (Pym 26, 1354). -/
def v1_379 : VerseOf .Hebrew := [
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Het],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .Bet, .He],
    [.Het, .Resh, .Pe, .Yod],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 26 ∧ verseTotal .Hebrew v1_379 = 1354 := ⟨rfl, rfl⟩

/-- Proverbs 27:12 (Pym 28, 2792). -/
def v1_380 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Resh, .Alef, .He],
    [.Resh, .Ayin, .He],
    [.Nun, .Samekh, .Tav, .Resh],
    [.Pe, .Tav, .Alef, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Nun, .Ayin, .Nun, .Shin, .Vav]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 28 ∧ verseTotal .Hebrew v1_380 = 2792 := ⟨rfl, rfl⟩

/-- Proverbs 27:13 (Pym 27, 1050). -/
def v1_381 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Zayin, .Resh],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Nun, .Kaf, .Resh, .Yod, .He],
    [.Het, .Bet, .Lamed, .He, .Vav]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 27 ∧ verseTotal .Hebrew v1_381 = 1050 := ⟨rfl, rfl⟩

/-- Proverbs 27:14 (Pym 35, 2314). -/
def v1_382 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Resh, .KafFinal],
    [.Resh, .Ayin, .He, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Bet, .Qof, .Resh],
    [.He, .Shin, .Kaf, .Yod, .MemFinal],
    [.Qof, .Lamed, .Lamed, .He],
    [.Tav, .Het, .Shin, .Bet],
    [.Lamed, .Vav]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 35 ∧ verseTotal .Hebrew v1_382 = 2314 := ⟨rfl, rfl⟩

/-- Proverbs 27:15 (Pym 31, 2482). -/
def v1_383 : VerseOf .Hebrew := [
    [.Dalet, .Lamed, .PeFinal],
    [.Tet, .Vav, .Resh, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Samekh, .Gimel, .Resh, .Yod, .Resh],
    [.Vav, .Alef, .Shin, .Tav],
    [.Mem, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Tav, .Vav, .He]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 31 ∧ verseTotal .Hebrew v1_383 = 2482 := ⟨rfl, rfl⟩

/-- Proverbs 27:16 (Pym 24, 1492). -/
def v1_384 : VerseOf .Hebrew := [
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.Tsadi, .Pe, .NunFinal],
    [.Resh, .Vav, .Het],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Yod, .Qof, .Resh, .Alef]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 24 ∧ verseTotal .Hebrew v1_384 = 1492 := ⟨rfl, rfl⟩

/-- Proverbs 27:17 (Pym 26, 1262). -/
def v1_385 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Bet, .Resh, .Zayin, .Lamed],
    [.Yod, .Het, .Dalet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Het, .Dalet],
    [.Pe, .Nun, .Yod],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 26 ∧ verseTotal .Hebrew v1_385 = 1262 := ⟨rfl, rfl⟩

/-- Proverbs 27:18 (Pym 28, 1805). -/
def v1_386 : VerseOf .Hebrew := [
    [.Nun, .Tsadi, .Resh],
    [.Tav, .Alef, .Nun, .He],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Pe, .Resh, .Yod, .He],
    [.Vav, .Shin, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Yod, .Kaf, .Bet, .Dalet]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 28 ∧ verseTotal .Hebrew v1_386 = 1805 := ⟨rfl, rfl⟩

/-- Proverbs 27:19 (Pym 26, 732). -/
def v1_387 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Lamed, .Bet],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef, .Dalet, .MemFinal]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 26 ∧ verseTotal .Hebrew v1_387 = 732 := ⟨rfl, rfl⟩

/-- Proverbs 27:20 (Pym 34, 2267). -/
def v1_388 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin, .Nun, .He],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin, .Nun, .He]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 34 ∧ verseTotal .Hebrew v1_388 = 2267 := ⟨rfl, rfl⟩

/-- Proverbs 27:21 (Pym 28, 1424). -/
def v1_389 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Resh, .PeFinal],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Vav, .Resh],
    [.Lamed, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Yod],
    [.Mem, .He, .Lamed, .Lamed, .Vav]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 28 ∧ verseTotal .Hebrew v1_389 = 1424 := ⟨rfl, rfl⟩

/-- Proverbs 27:22 (Pym 49, 4919). -/
def v1_390 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Kaf, .Tav, .Vav, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Vav, .Yod, .Lamed],
    [.Bet, .Mem, .Kaf, .Tav, .Shin],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Resh, .Yod, .Pe, .Vav, .Tav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Vav, .Lamed, .Tav, .Vav]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 49 ∧ verseTotal .Hebrew v1_390 = 4919 := ⟨rfl, rfl⟩

/-- Proverbs 27:23 (Pym 25, 1975). -/
def v1_391 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin],
    [.Pe, .Nun, .Yod],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Shin, .Yod, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Ayin, .Dalet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 25 ∧ verseTotal .Hebrew v1_391 = 1975 := ⟨rfl, rfl⟩

/-- Proverbs 27:24 (Pym 25, 1109). -/
def v1_392 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .NunFinal],
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Zayin, .Resh],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Dalet, .Vav, .Resh]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 25 ∧ verseTotal .Hebrew v1_392 = 1109 := ⟨rfl, rfl⟩

/-- Proverbs 27:25 (Pym 30, 2149). -/
def v1_393 : VerseOf .Hebrew := [
    [.Gimel, .Lamed, .He],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Dalet, .Shin, .Alef],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Shin, .Bet, .Vav, .Tav],
    [.He, .Resh, .Yod, .MemFinal]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 30 ∧ verseTotal .Hebrew v1_393 = 2149 := ⟨rfl, rfl⟩

/-- Proverbs 27:26 (Pym 25, 1863). -/
def v1_394 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Bet, .Vav, .Shin, .KafFinal],
    [.Vav, .Mem, .Het, .Yod, .Resh],
    [.Shin, .Dalet, .He],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 25 ∧ verseTotal .Hebrew v1_394 = 1863 := ⟨rfl, rfl⟩

/-- Proverbs 27:27 (Pym 36, 1715). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Yod],
    [.Het, .Lamed, .Bet],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Het, .Mem, .KafFinal],
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 36 ∧ verseTotal .Hebrew v1_395 = 1715 := ⟨rfl, rfl⟩

/-- Proverbs 28:1 (Pym 29, 1656). -/
def v1_396 : VerseOf .Hebrew := [
    [.Nun, .Samekh, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Resh, .Dalet, .PeFinal],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Pe, .Yod, .Resh],
    [.Yod, .Bet, .Tet, .Het]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 29 ∧ verseTotal .Hebrew v1_396 = 1656 := ⟨rfl, rfl⟩

/-- Proverbs 28:2 (Pym 34, 2060). -/
def v1_397 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Shin, .Ayin],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod, .He],
    [.Vav, .Bet, .Alef, .Dalet, .MemFinal],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 34 ∧ verseTotal .Hebrew v1_397 = 2060 := ⟨rfl, rfl⟩

/-- Proverbs 28:3 (Pym 26, 1807). -/
def v1_398 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Resh],
    [.Resh, .Shin],
    [.Vav, .Ayin, .Shin, .Qof],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Mem, .Tet, .Resh],
    [.Samekh, .Het, .PeFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 26 ∧ verseTotal .Hebrew v1_398 = 1807 := ⟨rfl, rfl⟩

/-- Proverbs 28:4 (Pym 32, 3179). -/
def v1_399 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Bet, .Yod],
    [.Tav, .Vav, .Resh, .He],
    [.Yod, .He, .Lamed, .Lamed, .Vav],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Shin, .Mem, .Resh, .Yod],
    [.Tav, .Vav, .Resh, .He],
    [.Yod, .Tav, .Gimel, .Resh, .Vav],
    [.Bet, .MemFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 32 ∧ verseTotal .Hebrew v1_399 = 3179 := ⟨rfl, rfl⟩
