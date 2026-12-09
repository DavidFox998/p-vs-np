/-!
# The Tapestry — Tanakh 27-Ps, part 4 of 7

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


/-- Psalms 76:7 (Pym 26, 1615). -/
def v3_0 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Ayin, .Resh, .Tav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Resh, .Dalet, .MemFinal],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Vav, .Samekh, .Vav, .Samekh]
  ]
theorem v3_0_pair : verseCount .Hebrew v3_0 = 26 ∧ verseTotal .Hebrew v3_0 = 1615 := ⟨rfl, rfl⟩

/-- Psalms 76:8 (Pym 28, 1588). -/
def v3_1 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Nun, .Vav, .Resh, .Alef],
    [.Alef, .Tav, .He],
    [.Vav, .Mem, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Alef, .Zayin],
    [.Alef, .Pe, .KafFinal]
  ]
theorem v3_1_pair : verseCount .Hebrew v3_1 = 28 ∧ verseTotal .Hebrew v3_1 = 1588 := ⟨rfl, rfl⟩

/-- Psalms 76:9 (Pym 25, 2236). -/
def v3_2 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Shin, .Mem, .Ayin, .Tav],
    [.Dalet, .Yod, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Shin, .Qof, .Tet, .He]
  ]
theorem v3_2_pair : verseCount .Hebrew v3_2 = 25 ∧ verseTotal .Hebrew v3_2 = 2236 := ⟨rfl, rfl⟩

/-- Psalms 76:10 (Pym 32, 1686). -/
def v3_3 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Vav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Kaf, .Lamed],
    [.Ayin, .Nun, .Vav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_3_pair : verseCount .Hebrew v3_3 = 32 ∧ verseTotal .Hebrew v3_3 = 1686 := ⟨rfl, rfl⟩

/-- Psalms 76:11 (Pym 24, 2923). -/
def v3_4 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Mem, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Vav, .Dalet, .KafFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Het, .Mem, .Tav],
    [.Tav, .Het, .Gimel, .Resh]
  ]
theorem v3_4_pair : verseCount .Hebrew v3_4 = 24 ∧ verseTotal .Hebrew v3_4 = 2923 := ⟨rfl, rfl⟩

/-- Psalms 76:12 (Pym 41, 1595). -/
def v3_5 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Resh, .Vav],
    [.Vav, .Shin, .Lamed, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .Vav],
    [.Yod, .Vav, .Bet, .Yod, .Lamed, .Vav],
    [.Shin, .Yod],
    [.Lamed, .Mem, .Vav, .Resh, .Alef]
  ]
theorem v3_5_pair : verseCount .Hebrew v3_5 = 41 ∧ verseTotal .Hebrew v3_5 = 1595 := ⟨rfl, rfl⟩

/-- Psalms 76:13 (Pym 25, 1311). -/
def v3_6 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Tsadi, .Resh],
    [.Resh, .Vav, .Het],
    [.Nun, .Gimel, .Yod, .Dalet, .Yod, .MemFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v3_6_pair : verseCount .Hebrew v3_6 = 25 ∧ verseTotal .Hebrew v3_6 = 1311 := ⟨rfl, rfl⟩

/-- Psalms 77:1 (Pym 22, 1262). -/
def v3_7 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .Tav, .Vav, .NunFinal],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Mem, .Zayin, .Mem, .Vav, .Resh]
  ]
theorem v3_7_pair : verseCount .Hebrew v3_7 = 22 ∧ verseTotal .Hebrew v3_7 = 1262 := ⟨rfl, rfl⟩

/-- Psalms 77:2 (Pym 37, 918). -/
def v3_8 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Ayin, .Qof, .He],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Zayin, .Yod, .NunFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v3_8_pair : verseCount .Hebrew v3_8 = 37 ∧ verseTotal .Hebrew v3_8 = 918 := ⟨rfl, rfl⟩

/-- Psalms 77:3 (Pym 47, 3259). -/
def v3_9 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .Tav, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Dalet, .Resh, .Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Yod, .Lamed, .He],
    [.Nun, .Gimel, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Pe, .Vav, .Gimel],
    [.Mem, .Alef, .Nun, .He],
    [.He, .Nun, .Het, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v3_9_pair : verseCount .Hebrew v3_9 = 47 ∧ verseTotal .Hebrew v3_9 = 3259 := ⟨rfl, rfl⟩

/-- Psalms 77:4 (Pym 34, 1994). -/
def v3_10 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Kaf, .Resh, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .He, .Mem, .Yod, .He],
    [.Alef, .Shin, .Yod, .Het, .He],
    [.Vav, .Tav, .Tav, .Ayin, .Tet, .PeFinal],
    [.Resh, .Vav, .Het, .Yod],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_10_pair : verseCount .Hebrew v3_10 = 34 ∧ verseTotal .Hebrew v3_10 = 1994 := ⟨rfl, rfl⟩

/-- Psalms 77:5 (Pym 26, 2396). -/
def v3_11 : VerseOf .Hebrew := [
    [.Alef, .Het, .Zayin, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Nun, .Pe, .Ayin, .Mem, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Dalet, .Bet, .Resh]
  ]
theorem v3_11_pair : verseCount .Hebrew v3_11 = 26 ∧ verseTotal .Hebrew v3_11 = 2396 := ⟨rfl, rfl⟩

/-- Psalms 77:6 (Pym 23, 1956). -/
def v3_12 : VerseOf .Hebrew := [
    [.Het, .Shin, .Bet, .Tav, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Shin, .Nun, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v3_12_pair : verseCount .Hebrew v3_12 = 23 ∧ verseTotal .Hebrew v3_12 = 1956 := ⟨rfl, rfl⟩

/-- Psalms 77:7 (Pym 36, 1939). -/
def v3_13 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Kaf, .Resh, .He],
    [.Nun, .Gimel, .Yod, .Nun, .Tav, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Alef, .Shin, .Yod, .Het, .He],
    [.Vav, .Yod, .Het, .Pe, .Shin],
    [.Resh, .Vav, .Het, .Yod]
  ]
theorem v3_13_pair : verseCount .Hebrew v3_13 = 36 ∧ verseTotal .Hebrew v3_13 = 1939 := ⟨rfl, rfl⟩

/-- Psalms 77:8 (Pym 31, 1374). -/
def v3_14 : VerseOf .Hebrew := [
    [.He, .Lamed, .Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal],
    [.Yod, .Zayin, .Nun, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Lamed, .Resh, .Tsadi, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v3_14_pair : verseCount .Hebrew v3_14 = 31 ∧ verseTotal .Hebrew v3_14 = 1374 := ⟨rfl, rfl⟩

/-- Psalms 77:9 (Pym 24, 1330). -/
def v3_15 : VerseOf .Hebrew := [
    [.He, .Alef, .Pe, .Samekh],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Gimel, .Mem, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v3_15_pair : verseCount .Hebrew v3_15 = 24 ∧ verseTotal .Hebrew v3_15 = 1330 := ⟨rfl, rfl⟩

/-- Psalms 77:10 (Pym 26, 1581). -/
def v3_16 : VerseOf .Hebrew := [
    [.He, .Shin, .Kaf, .Het],
    [.Het, .Nun, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Qof, .Pe, .TsadiFinal],
    [.Bet, .Alef, .PeFinal],
    [.Resh, .Het, .Mem, .Yod, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_16_pair : verseCount .Hebrew v3_16 = 26 ∧ verseTotal .Hebrew v3_16 = 1581 := ⟨rfl, rfl⟩

/-- Psalms 77:11 (Pym 25, 1749). -/
def v3_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Vav, .Tav, .Yod],
    [.He, .Yod, .Alef],
    [.Shin, .Nun, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v3_17_pair : verseCount .Hebrew v3_17 = 25 ∧ verseTotal .Hebrew v3_17 = 1749 := ⟨rfl, rfl⟩

/-- Psalms 77:12 (Pym 27, 1011). -/
def v3_18 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Kaf, .Yod, .Resh],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod],
    [.Yod, .He],
    [.Kaf, .Yod],
    [.Alef, .Zayin, .Kaf, .Resh, .He],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Pe, .Lamed, .Alef, .KafFinal]
  ]
theorem v3_18_pair : verseCount .Hebrew v3_18 = 27 ∧ verseTotal .Hebrew v3_18 = 1011 := ⟨rfl, rfl⟩

/-- Psalms 77:13 (Pym 28, 1594). -/
def v3_19 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Yod, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .KafFinal],
    [.Vav, .Bet, .Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Yod, .Het, .He]
  ]
theorem v3_19_pair : verseCount .Hebrew v3_19 = 28 ∧ verseTotal .Hebrew v3_19 = 1594 := ⟨rfl, rfl⟩

/-- Psalms 77:14 (Pym 27, 966). -/
def v3_20 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Mem, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v3_20_pair : verseCount .Hebrew v3_20 = 27 ∧ verseTotal .Hebrew v3_20 = 966 := ⟨rfl, rfl⟩

/-- Psalms 77:15 (Pym 25, 1672). -/
def v3_21 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.He, .Alef, .Lamed],
    [.Ayin, .Shin, .He],
    [.Pe, .Lamed, .Alef],
    [.He, .Vav, .Dalet, .Ayin, .Tav],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Zayin, .KafFinal]
  ]
theorem v3_21_pair : verseCount .Hebrew v3_21 = 25 ∧ verseTotal .Hebrew v3_21 = 1672 := ⟨rfl, rfl⟩

/-- Psalms 77:16 (Pym 27, 1350). -/
def v3_22 : VerseOf .Hebrew := [
    [.Gimel, .Alef, .Lamed, .Tav],
    [.Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_22_pair : verseCount .Hebrew v3_22 = 27 ∧ verseTotal .Hebrew v3_22 = 1350 := ⟨rfl, rfl⟩

/-- Psalms 77:17 (Pym 36, 1942). -/
def v3_23 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav, .KafFinal],
    [.Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Alef, .Vav, .KafFinal],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Het, .Yod, .Lamed, .Vav],
    [.Alef, .PeFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav],
    [.Tav, .He, .Mem, .Vav, .Tav]
  ]
theorem v3_23_pair : verseCount .Hebrew v3_23 = 36 ∧ verseTotal .Hebrew v3_23 = 1942 := ⟨rfl, rfl⟩

/-- Psalms 77:18 (Pym 36, 2691). -/
def v3_24 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Mem, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Bet, .Vav, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Nun, .Tav, .Nun, .Vav],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Alef, .PeFinal],
    [.Het, .Tsadi, .Tsadi, .Yod, .KafFinal],
    [.Yod, .Tav, .He, .Lamed, .Kaf, .Vav]
  ]
theorem v3_24_pair : verseCount .Hebrew v3_24 = 36 ∧ verseTotal .Hebrew v3_24 = 2691 := ⟨rfl, rfl⟩

/-- Psalms 77:19 (Pym 38, 3027). -/
def v3_25 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Resh, .Ayin, .Mem, .KafFinal],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.He, .Alef, .Yod, .Resh, .Vav],
    [.Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Tav, .Bet, .Lamed],
    [.Resh, .Gimel, .Zayin, .He],
    [.Vav, .Tav, .Resh, .Ayin, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_25_pair : verseCount .Hebrew v3_25 = 38 ∧ verseTotal .Hebrew v3_25 = 3027 := ⟨rfl, rfl⟩

/-- Psalms 77:20 (Pym 36, 1793). -/
def v3_26 : VerseOf .Hebrew := [
    [.Bet, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Shin, .Bet, .Yod, .Lamed, .Yod, .KafFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Qof, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Dalet, .Ayin, .Vav]
  ]
theorem v3_26_pair : verseCount .Hebrew v3_26 = 36 ∧ verseTotal .Hebrew v3_26 = 1793 := ⟨rfl, rfl⟩

/-- Psalms 77:21 (Pym 22, 1382). -/
def v3_27 : VerseOf .Hebrew := [
    [.Nun, .Het, .Yod, .Tav],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal]
  ]
theorem v3_27_pair : verseCount .Hebrew v3_27 = 22 ∧ verseTotal .Hebrew v3_27 = 1382 := ⟨rfl, rfl⟩

/-- Psalms 78:1 (Pym 38, 2294). -/
def v3_28 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Ayin, .Mem, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.He, .Tet, .Vav],
    [.Alef, .Zayin, .Nun, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod]
  ]
theorem v3_28_pair : verseCount .Hebrew v3_28 = 38 ∧ verseTotal .Hebrew v3_28 = 2294 := ⟨rfl, rfl⟩

/-- Psalms 78:2 (Pym 27, 1716). -/
def v3_29 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Tav, .Het, .He],
    [.Bet, .Mem, .Shin, .Lamed],
    [.Pe, .Yod],
    [.Alef, .Bet, .Yod, .Ayin, .He],
    [.Het, .Yod, .Dalet, .Vav, .Tav],
    [.Mem, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v3_29_pair : verseCount .Hebrew v3_29 = 27 ∧ verseTotal .Hebrew v3_29 = 1716 := ⟨rfl, rfl⟩

/-- Psalms 78:3 (Pym 28, 2050). -/
def v3_30 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Vav, .Nun, .Dalet, .Ayin, .MemFinal],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v3_30_pair : verseCount .Hebrew v3_30 = 28 ∧ verseTotal .Hebrew v3_30 = 2050 := ⟨rfl, rfl⟩

/-- Psalms 78:4 (Pym 57, 3629). -/
def v3_31 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Tav, .He, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Zayin, .Vav, .Zayin, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v3_31_pair : verseCount .Hebrew v3_31 = 57 ∧ verseTotal .Hebrew v3_31 = 3629 := ⟨rfl, rfl⟩

/-- Psalms 78:5 (Pym 54, 4100). -/
def v3_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Dalet, .Vav, .Tav],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Tav, .Vav, .Resh, .He],
    [.Shin, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v3_32_pair : verseCount .Hebrew v3_32 = 54 ∧ verseTotal .Hebrew v3_32 = 4100 := ⟨rfl, rfl⟩

/-- Psalms 78:6 (Pym 41, 1568). -/
def v3_33 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Dalet, .Vav, .Resh],
    [.Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Vav, .Lamed, .Dalet, .Vav],
    [.Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v3_33_pair : verseCount .Hebrew v3_33 = 41 ∧ verseTotal .Hebrew v3_33 = 1568 := ⟨rfl, rfl⟩

/-- Psalms 78:7 (Pym 43, 2116). -/
def v3_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Kaf, .Het, .Vav],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Yod, .Nun, .Tsadi, .Resh, .Vav]
  ]
theorem v3_34_pair : verseCount .Hebrew v3_34 = 43 ∧ verseTotal .Hebrew v3_34 = 2116 := ⟨rfl, rfl⟩

/-- Psalms 78:8 (Pym 52, 2663). -/
def v3_35 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Dalet, .Vav, .Resh],
    [.Samekh, .Vav, .Resh, .Resh],
    [.Vav, .Mem, .Resh, .He],
    [.Dalet, .Vav, .Resh],
    [.Lamed, .Alef],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Alef, .Mem, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed],
    [.Resh, .Vav, .Het, .Vav]
  ]
theorem v3_35_pair : verseCount .Hebrew v3_35 = 52 ∧ verseTotal .Hebrew v3_35 = 2663 := ⟨rfl, rfl⟩

/-- Psalms 78:9 (Pym 31, 2386). -/
def v3_36 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Nun, .Vav, .Shin, .Qof, .Yod],
    [.Resh, .Vav, .Mem, .Yod],
    [.Qof, .Shin, .Tav],
    [.He, .Pe, .Kaf, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Bet]
  ]
theorem v3_36_pair : verseCount .Hebrew v3_36 = 31 ∧ verseTotal .Hebrew v3_36 = 2386 := ⟨rfl, rfl⟩

/-- Psalms 78:10 (Pym 30, 2872). -/
def v3_37 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Vav, .Resh, .Tav, .Vav],
    [.Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav]
  ]
theorem v3_37_pair : verseCount .Hebrew v3_37 = 30 ∧ verseTotal .Hebrew v3_37 = 2872 := ⟨rfl, rfl⟩

/-- Psalms 78:11 (Pym 30, 2248). -/
def v3_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Het, .Vav],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Alef, .MemFinal]
  ]
theorem v3_38_pair : verseCount .Hebrew v3_38 = 30 ∧ verseTotal .Hebrew v3_38 = 2248 := ⟨rfl, rfl⟩

/-- Psalms 78:12 (Pym 29, 2184). -/
def v3_39 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Dalet],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Pe, .Lamed, .Alef],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Dalet, .He],
    [.Tsadi, .Ayin, .NunFinal]
  ]
theorem v3_39_pair : verseCount .Hebrew v3_39 = 29 ∧ verseTotal .Hebrew v3_39 = 2184 := ⟨rfl, rfl⟩

/-- Psalms 78:13 (Pym 24, 878). -/
def v3_40 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Ayin],
    [.Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Yod, .Resh, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Bet],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Nun, .Dalet]
  ]
theorem v3_40_pair : verseCount .Hebrew v3_40 = 24 ∧ verseTotal .Hebrew v3_40 = 878 := ⟨rfl, rfl⟩

/-- Psalms 78:14 (Pym 27, 1028). -/
def v3_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Bet, .Alef, .Vav, .Resh],
    [.Alef, .Shin]
  ]
theorem v3_41_pair : verseCount .Hebrew v3_41 = 27 ∧ verseTotal .Hebrew v3_41 = 1028 := ⟨rfl, rfl⟩

/-- Psalms 78:15 (Pym 26, 2264). -/
def v3_42 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Qof, .Ayin],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Shin, .Qof],
    [.Kaf, .Tav, .He, .Mem, .Vav, .Tav],
    [.Resh, .Bet, .He]
  ]
theorem v3_42_pair : verseCount .Hebrew v3_42 = 26 ∧ verseTotal .Hebrew v3_42 = 2264 := ⟨rfl, rfl⟩

/-- Psalms 78:16 (Pym 29, 1453). -/
def v3_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Nun, .Vav, .Zayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Samekh, .Lamed, .Ayin],
    [.Vav, .Yod, .Vav, .Resh, .Dalet],
    [.Kaf, .Nun, .He, .Resh, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v3_43_pair : verseCount .Hebrew v3_43 = 29 ∧ verseTotal .Hebrew v3_43 = 1453 := ⟨rfl, rfl⟩

/-- Psalms 78:17 (Pym 30, 1291). -/
def v3_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Het, .Tet, .Alef],
    [.Lamed, .Vav],
    [.Lamed, .Mem, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Bet, .Tsadi, .Yod, .He]
  ]
theorem v3_44_pair : verseCount .Hebrew v3_44 = 30 ∧ verseTotal .Hebrew v3_44 = 1291 := ⟨rfl, rfl⟩

/-- Psalms 78:18 (Pym 24, 1151). -/
def v3_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal],
    [.Lamed, .Shin, .Alef, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v3_45_pair : verseCount .Hebrew v3_45 = 24 ∧ verseTotal .Hebrew v3_45 = 1151 := ⟨rfl, rfl⟩

/-- Psalms 78:19 (Pym 36, 1621). -/
def v3_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Yod, .Vav, .Kaf, .Lamed],
    [.Alef, .Lamed],
    [.Lamed, .Ayin, .Resh, .KafFinal],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v3_46_pair : verseCount .Hebrew v3_46 = 36 ∧ verseTotal .Hebrew v3_46 = 1621 := ⟨rfl, rfl⟩

/-- Psalms 78:20 (Pym 53, 2827). -/
def v3_47 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.He, .Kaf, .He],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Yod, .Zayin, .Vav, .Bet, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Yod, .Shin, .Tet, .Pe, .Vav],
    [.He, .Gimel, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Tav, .Tav],
    [.Alef, .MemFinal],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Shin, .Alef, .Resh],
    [.Lamed, .Ayin, .Mem, .Vav]
  ]
theorem v3_47_pair : verseCount .Hebrew v3_47 = 53 ∧ verseTotal .Hebrew v3_47 = 2827 := ⟨rfl, rfl⟩

/-- Psalms 78:21 (Pym 42, 2948). -/
def v3_48 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Ayin, .Bet, .Resh],
    [.Vav, .Alef, .Shin],
    [.Nun, .Shin, .Qof, .He],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .PeFinal],
    [.Ayin, .Lamed, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_48_pair : verseCount .Hebrew v3_48 = 42 ∧ verseTotal .Hebrew v3_48 = 2948 := ⟨rfl, rfl⟩

/-- Psalms 78:22 (Pym 30, 1117). -/
def v3_49 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Tet, .Het, .Vav],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .Vav]
  ]
theorem v3_49_pair : verseCount .Hebrew v3_49 = 30 ∧ verseTotal .Hebrew v3_49 = 1117 := ⟨rfl, rfl⟩

/-- Psalms 78:23 (Pym 25, 2078). -/
def v3_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Dalet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Pe, .Tav, .Het]
  ]
theorem v3_50_pair : verseCount .Hebrew v3_50 = 25 ∧ verseTotal .Hebrew v3_50 = 2078 := ⟨rfl, rfl⟩

/-- Psalms 78:24 (Pym 30, 1620). -/
def v3_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Dalet, .Gimel, .NunFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Vav]
  ]
theorem v3_51_pair : verseCount .Hebrew v3_51 = 30 ∧ verseTotal .Hebrew v3_51 = 1620 := ⟨rfl, rfl⟩

/-- Psalms 78:25 (Pym 29, 1627). -/
def v3_52 : VerseOf .Hebrew := [
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Alef, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Yod, .Dalet, .He],
    [.Shin, .Lamed, .Het],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .Bet, .Ayin]
  ]
theorem v3_52_pair : verseCount .Hebrew v3_52 = 29 ∧ verseTotal .Hebrew v3_52 = 1627 := ⟨rfl, rfl⟩

/-- Psalms 78:26 (Pym 25, 1345). -/
def v3_53 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Ayin],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .He, .Gimel],
    [.Bet, .Ayin, .Zayin, .Vav],
    [.Tav, .Yod, .Mem, .NunFinal]
  ]
theorem v3_53_pair : verseCount .Hebrew v3_53 = 25 ∧ verseTotal .Hebrew v3_53 = 1345 := ⟨rfl, rfl⟩

/-- Psalms 78:27 (Pym 32, 1767). -/
def v3_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Shin, .Alef, .Resh],
    [.Vav, .Kaf, .Het, .Vav, .Lamed],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Vav, .PeFinal],
    [.Kaf, .Nun, .PeFinal]
  ]
theorem v3_54_pair : verseCount .Hebrew v3_54 = 32 ∧ verseTotal .Hebrew v3_54 = 1767 := ⟨rfl, rfl⟩

/-- Psalms 78:28 (Pym 25, 1469). -/
def v3_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Bet, .Qof, .Resh, .Bet],
    [.Mem, .Het, .Nun, .He, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Shin, .Kaf, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v3_55_pair : verseCount .Hebrew v3_55 = 25 ∧ verseTotal .Hebrew v3_55 = 1469 := ⟨rfl, rfl⟩

/-- Psalms 78:29 (Pym 27, 1453). -/
def v3_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .Alef, .Vav, .Tav, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.Lamed, .He, .MemFinal]
  ]
theorem v3_56_pair : verseCount .Hebrew v3_56 = 27 ∧ verseTotal .Hebrew v3_56 = 1453 := ⟨rfl, rfl⟩

/-- Psalms 78:30 (Pym 23, 1439). -/
def v3_57 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Zayin, .Resh, .Vav],
    [.Mem, .Tav, .Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Kaf, .Lamed, .MemFinal],
    [.Bet, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v3_57_pair : verseCount .Hebrew v3_57 = 23 ∧ verseTotal .Hebrew v3_57 = 1439 := ⟨rfl, rfl⟩

/-- Psalms 78:31 (Pym 43, 2114). -/
def v3_58 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Bet, .He, .MemFinal],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Bet, .Mem, .Shin, .Mem, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Het, .Vav, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Kaf, .Resh, .Yod, .Ayin]
  ]
theorem v3_58_pair : verseCount .Hebrew v3_58 = 43 ∧ verseTotal .Hebrew v3_58 = 2114 := ⟨rfl, rfl⟩

/-- Psalms 78:32 (Pym 31, 1298). -/
def v3_59 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Het, .Tet, .Alef, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v3_59_pair : verseCount .Hebrew v3_59 = 31 ∧ verseTotal .Hebrew v3_59 = 1298 := ⟨rfl, rfl⟩

/-- Psalms 78:33 (Pym 24, 1056). -/
def v3_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Bet, .He, .Bet, .Lamed],
    [.Yod, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Nun, .Vav, .Tav, .MemFinal],
    [.Bet, .Bet, .He, .Lamed, .He]
  ]
theorem v3_60_pair : verseCount .Hebrew v3_60 = 24 ∧ verseTotal .Hebrew v3_60 = 1056 := ⟨rfl, rfl⟩

/-- Psalms 78:34 (Pym 24, 1681). -/
def v3_61 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.He, .Resh, .Gimel, .MemFinal],
    [.Vav, .Dalet, .Resh, .Shin, .Vav, .He, .Vav],
    [.Vav, .Shin, .Bet, .Vav],
    [.Vav, .Shin, .Het, .Resh, .Vav],
    [.Alef, .Lamed]
  ]
theorem v3_61_pair : verseCount .Hebrew v3_61 = 24 ∧ verseTotal .Hebrew v3_61 = 1681 := ⟨rfl, rfl⟩

/-- Psalms 78:35 (Pym 29, 978). -/
def v3_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Kaf, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Vav, .Resh, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Gimel, .Alef, .Lamed, .MemFinal]
  ]
theorem v3_62_pair : verseCount .Hebrew v3_62 = 29 ∧ verseTotal .Hebrew v3_62 = 978 := ⟨rfl, rfl⟩

/-- Psalms 78:36 (Pym 26, 1165). -/
def v3_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav, .Vav, .He, .Vav],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Yod, .Kaf, .Zayin, .Bet, .Vav],
    [.Lamed, .Vav]
  ]
theorem v3_63_pair : verseCount .Hebrew v3_63 = 26 ∧ verseTotal .Hebrew v3_63 = 1165 := ⟨rfl, rfl⟩

/-- Psalms 78:37 (Pym 27, 1155). -/
def v3_64 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Alef, .Mem, .Nun, .Vav],
    [.Bet, .Bet, .Resh, .Yod, .Tav, .Vav]
  ]
theorem v3_64_pair : verseCount .Hebrew v3_64 = 27 ∧ verseTotal .Hebrew v3_64 = 1155 := ⟨rfl, rfl⟩

/-- Psalms 78:38 (Pym 49, 2956). -/
def v3_65 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Het, .Yod, .Tav],
    [.Vav, .He, .Resh, .Bet, .He],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Het, .Mem, .Tav, .Vav]
  ]
theorem v3_65_pair : verseCount .Hebrew v3_65 = 49 ∧ verseTotal .Hebrew v3_65 = 2956 := ⟨rfl, rfl⟩

/-- Psalms 78:39 (Pym 27, 1455). -/
def v3_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Resh, .Vav, .Het],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet]
  ]
theorem v3_66_pair : verseCount .Hebrew v3_66 = 27 ∧ verseTotal .Hebrew v3_66 = 1455 := ⟨rfl, rfl⟩

/-- Psalms 78:40 (Pym 29, 1197). -/
def v3_67 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .He],
    [.Yod, .Mem, .Resh, .Vav, .He, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Yod, .Ayin, .Tsadi, .Yod, .Bet, .Vav, .He, .Vav],
    [.Bet, .Yod, .Shin, .Yod, .Mem, .Vav, .NunFinal]
  ]
theorem v3_67_pair : verseCount .Hebrew v3_67 = 29 ∧ verseTotal .Hebrew v3_67 = 1197 := ⟨rfl, rfl⟩

/-- Psalms 78:41 (Pym 27, 1867). -/
def v3_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Lamed],
    [.Vav, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Tav, .Vav, .Vav]
  ]
theorem v3_68_pair : verseCount .Hebrew v3_68 = 27 ∧ verseTotal .Hebrew v3_68 = 1867 := ⟨rfl, rfl⟩

/-- Psalms 78:42 (Pym 25, 1756). -/
def v3_69 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .MemFinal],
    [.Mem, .Nun, .Yod],
    [.Tsadi, .Resh]
  ]
theorem v3_69_pair : verseCount .Hebrew v3_69 = 25 ∧ verseTotal .Hebrew v3_69 = 1756 := ⟨rfl, rfl⟩

/-- Psalms 78:43 (Pym 31, 3115). -/
def v3_70 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Vav, .Pe, .Tav, .Yod, .Vav],
    [.Bet, .Shin, .Dalet, .He],
    [.Tsadi, .Ayin, .NunFinal]
  ]
theorem v3_70_pair : verseCount .Hebrew v3_70 = 31 ∧ verseTotal .Hebrew v3_70 = 3115 := ⟨rfl, rfl⟩

/-- Psalms 78:44 (Pym 29, 1417). -/
def v3_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Lamed, .Dalet, .MemFinal],
    [.Yod, .Alef, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Zayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Shin, .Tav, .Yod, .Vav, .NunFinal]
  ]
theorem v3_71_pair : verseCount .Hebrew v3_71 = 29 ∧ verseTotal .Hebrew v3_71 = 1417 := ⟨rfl, rfl⟩

/-- Psalms 78:45 (Pym 29, 2388). -/
def v3_72 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Bet, .He, .MemFinal],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Resh, .Dalet, .Ayin],
    [.Vav, .Tav, .Shin, .Het, .Yod, .Tav, .MemFinal]
  ]
theorem v3_72_pair : verseCount .Hebrew v3_72 = 29 ∧ verseTotal .Hebrew v3_72 = 2388 := ⟨rfl, rfl⟩

/-- Psalms 78:46 (Pym 25, 1069). -/
def v3_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Het, .Samekh, .Yod, .Lamed],
    [.Yod, .Bet, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Resh, .Bet, .He]
  ]
theorem v3_73_pair : verseCount .Hebrew v3_73 = 25 ∧ verseTotal .Hebrew v3_73 = 1069 := ⟨rfl, rfl⟩

/-- Psalms 78:47 (Pym 24, 1621). -/
def v3_74 : VerseOf .Hebrew := [
    [.Yod, .He, .Resh, .Gimel],
    [.Bet, .Bet, .Resh, .Dalet],
    [.Gimel, .Pe, .Nun, .MemFinal],
    [.Vav, .Shin, .Qof, .Mem, .Vav, .Tav, .MemFinal],
    [.Bet, .Het, .Nun, .Mem, .Lamed]
  ]
theorem v3_74_pair : verseCount .Hebrew v3_74 = 24 ∧ verseTotal .Hebrew v3_74 = 1621 := ⟨rfl, rfl⟩

/-- Psalms 78:48 (Pym 27, 1748). -/
def v3_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.Lamed, .Bet, .Resh, .Dalet],
    [.Bet, .Ayin, .Yod, .Resh, .MemFinal],
    [.Vav, .Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Shin, .Pe, .Yod, .MemFinal]
  ]
theorem v3_75_pair : verseCount .Hebrew v3_75 = 27 ∧ verseTotal .Hebrew v3_75 = 1748 := ⟨rfl, rfl⟩

/-- Psalms 78:49 (Pym 39, 2641). -/
def v3_76 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Bet, .MemFinal],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Ayin, .Bet, .Resh, .He],
    [.Vav, .Zayin, .Ayin, .MemFinal],
    [.Vav, .Tsadi, .Resh, .He],
    [.Mem, .Shin, .Lamed, .Het, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v3_76_pair : verseCount .Hebrew v3_76 = 39 ∧ verseTotal .Hebrew v3_76 = 2641 := ⟨rfl, rfl⟩

/-- Psalms 78:50 (Pym 39, 3052). -/
def v3_77 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Lamed, .Samekh],
    [.Nun, .Tav, .Yod, .Bet],
    [.Lamed, .Alef, .Pe, .Vav],
    [.Lamed, .Alef],
    [.Het, .Shin, .KafFinal],
    [.Mem, .Mem, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Het, .Yod, .Tav, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.He, .Samekh, .Gimel, .Yod, .Resh]
  ]
theorem v3_77_pair : verseCount .Hebrew v3_77 = 39 ∧ verseTotal .Hebrew v3_77 = 3052 := ⟨rfl, rfl⟩

/-- Psalms 78:51 (Pym 32, 1810). -/
def v3_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Alef, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .He, .Lamed, .Yod],
    [.Het, .MemFinal]
  ]
theorem v3_78_pair : verseCount .Hebrew v3_78 = 32 ∧ verseTotal .Hebrew v3_78 = 1810 := ⟨rfl, rfl⟩

/-- Psalms 78:52 (Pym 26, 1079). -/
def v3_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Nun, .He, .Gimel, .MemFinal],
    [.Kaf, .Ayin, .Dalet, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v3_79_pair : verseCount .Hebrew v3_79 = 26 ∧ verseTotal .Hebrew v3_79 = 1079 := ⟨rfl, rfl⟩

/-- Psalms 78:53 (Pym 32, 919). -/
def v3_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Het, .Dalet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .He],
    [.He, .Yod, .MemFinal]
  ]
theorem v3_80_pair : verseCount .Hebrew v3_80 = 32 ∧ verseTotal .Hebrew v3_80 = 919 := ⟨rfl, rfl⟩

/-- Psalms 78:54 (Pym 29, 1439). -/
def v3_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Qof, .Dalet, .Shin, .Vav],
    [.He, .Resh],
    [.Zayin, .He],
    [.Qof, .Nun, .Tav, .He],
    [.Yod, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v3_81_pair : verseCount .Hebrew v3_81 = 29 ∧ verseTotal .Hebrew v3_81 = 1439 := ⟨rfl, rfl⟩

/-- Psalms 78:55 (Pym 50, 2455). -/
def v3_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Resh, .Shin],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Yod, .Lamed, .MemFinal],
    [.Bet, .Het, .Bet, .Lamed],
    [.Nun, .Het, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Kaf, .NunFinal],
    [.Bet, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_82_pair : verseCount .Hebrew v3_82 = 50 ∧ verseTotal .Hebrew v3_82 = 2455 := ⟨rfl, rfl⟩

/-- Psalms 78:56 (Pym 35, 2126). -/
def v3_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Vav, .Yod, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav]
  ]
theorem v3_83_pair : verseCount .Hebrew v3_83 = 35 ∧ verseTotal .Hebrew v3_83 = 2126 := ⟨rfl, rfl⟩

/-- Psalms 78:57 (Pym 30, 1821). -/
def v3_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Gimel, .Vav],
    [.Vav, .Yod, .Bet, .Gimel, .Dalet, .Vav],
    [.Kaf, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Nun, .He, .Pe, .Kaf, .Vav],
    [.Kaf, .Qof, .Shin, .Tav],
    [.Resh, .Mem, .Yod, .He]
  ]
theorem v3_84_pair : verseCount .Hebrew v3_84 = 30 ∧ verseTotal .Hebrew v3_84 = 1821 := ⟨rfl, rfl⟩

/-- Psalms 78:58 (Pym 32, 1114). -/
def v3_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Ayin, .Yod, .Samekh, .Vav, .He, .Vav],
    [.Bet, .Bet, .Mem, .Vav, .Tav, .MemFinal],
    [.Vav, .Bet, .Pe, .Samekh, .Yod, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Qof, .Nun, .Yod, .Alef, .Vav, .He, .Vav]
  ]
theorem v3_85_pair : verseCount .Hebrew v3_85 = 32 ∧ verseTotal .Hebrew v3_85 = 1114 := ⟨rfl, rfl⟩

/-- Psalms 78:59 (Pym 28, 1889). -/
def v3_86 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Ayin, .Bet, .Resh],
    [.Vav, .Yod, .Mem, .Alef, .Samekh],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_86_pair : verseCount .Hebrew v3_86 = 28 ∧ verseTotal .Hebrew v3_86 = 1889 := ⟨rfl, rfl⟩

/-- Psalms 78:60 (Pym 21, 1524). -/
def v3_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Shin],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Shin, .Lamed, .Vav],
    [.Alef, .He, .Lamed],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Alef, .Dalet, .MemFinal]
  ]
theorem v3_87_pair : verseCount .Hebrew v3_87 = 21 ∧ verseTotal .Hebrew v3_87 = 1524 := ⟨rfl, rfl⟩

/-- Psalms 78:61 (Pym 23, 2290). -/
def v3_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Shin, .Bet, .Yod],
    [.Ayin, .Zayin, .Vav],
    [.Vav, .Tav, .Pe, .Alef, .Resh, .Tav, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Tsadi, .Resh]
  ]
theorem v3_88_pair : verseCount .Hebrew v3_88 = 23 ∧ verseTotal .Hebrew v3_88 = 2290 := ⟨rfl, rfl⟩

/-- Psalms 78:62 (Pym 24, 1814). -/
def v3_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.Lamed, .Het, .Resh, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Bet, .Nun, .Het, .Lamed, .Tav, .Vav],
    [.He, .Tav, .Ayin, .Bet, .Resh]
  ]
theorem v3_89_pair : verseCount .Hebrew v3_89 = 24 ∧ verseTotal .Hebrew v3_89 = 1814 := ⟨rfl, rfl⟩

/-- Psalms 78:63 (Pym 27, 1557). -/
def v3_90 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .Resh, .Yod, .Vav],
    [.Alef, .Kaf, .Lamed, .He],
    [.Alef, .Shin],
    [.Vav, .Bet, .Tav, .Vav, .Lamed, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Vav, .Lamed, .Lamed, .Vav]
  ]
theorem v3_90_pair : verseCount .Hebrew v3_90 = 27 ∧ verseTotal .Hebrew v3_90 = 1557 := ⟨rfl, rfl⟩

/-- Psalms 78:64 (Pym 29, 1530). -/
def v3_91 : VerseOf .Hebrew := [
    [.Kaf, .He, .Nun, .Yod, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Kaf, .Yod, .Nun, .He]
  ]
theorem v3_91_pair : verseCount .Hebrew v3_91 = 29 ∧ verseTotal .Hebrew v3_91 = 1530 := ⟨rfl, rfl⟩

/-- Psalms 78:65 (Pym 27, 1738). -/
def v3_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .TsadiFinal],
    [.Kaf, .Yod, .Shin, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh],
    [.Mem, .Tav, .Resh, .Vav, .Nun, .NunFinal],
    [.Mem, .Yod, .Yod, .NunFinal]
  ]
theorem v3_92_pair : verseCount .Hebrew v3_92 = 27 ∧ verseTotal .Hebrew v3_92 = 1738 := ⟨rfl, rfl⟩

/-- Psalms 78:66 (Pym 25, 1967). -/
def v3_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Tsadi, .Resh, .Yod, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Het, .Resh, .Pe, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Vav]
  ]
theorem v3_93_pair : verseCount .Hebrew v3_93 = 25 ∧ verseTotal .Hebrew v3_93 = 1967 := ⟨rfl, rfl⟩

/-- Psalms 78:67 (Pym 28, 1202). -/
def v3_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .Samekh],
    [.Bet, .Alef, .He, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Bet, .Shin, .Bet, .Tet],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh]
  ]
theorem v3_94_pair : verseCount .Hebrew v3_94 = 28 ∧ verseTotal .Hebrew v3_94 = 1202 := ⟨rfl, rfl⟩

/-- Psalms 78:68 (Pym 29, 2239). -/
def v3_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet]
  ]
theorem v3_95_pair : verseCount .Hebrew v3_95 = 29 ∧ verseTotal .Hebrew v3_95 = 2239 := ⟨rfl, rfl⟩

/-- Psalms 78:69 (Pym 29, 1440). -/
def v3_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Kaf, .Mem, .Vav],
    [.Resh, .Mem, .Yod, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin, .Vav],
    [.Kaf, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Samekh, .Dalet, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_96_pair : verseCount .Hebrew v3_96 = 29 ∧ verseTotal .Hebrew v3_96 = 1440 := ⟨rfl, rfl⟩

/-- Psalms 78:70 (Pym 28, 1131). -/
def v3_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Mem, .Mem, .Kaf, .Lamed, .Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v3_97_pair : verseCount .Hebrew v3_97 = 28 ∧ verseTotal .Hebrew v3_97 = 1131 := ⟨rfl, rfl⟩

/-- Psalms 78:71 (Pym 38, 2828). -/
def v3_98 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Het, .Resh],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Resh, .Ayin, .Vav, .Tav],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v3_98_pair : verseCount .Hebrew v3_98 = 38 ∧ verseTotal .Hebrew v3_98 = 2828 := ⟨rfl, rfl⟩

/-- Psalms 78:72 (Pym 28, 1922). -/
def v3_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin, .MemFinal],
    [.Kaf, .Tav, .MemFinal],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Bet, .Tav, .Bet, .Vav, .Nun, .Vav, .Tav],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Yod, .Nun, .Het, .MemFinal]
  ]
theorem v3_99_pair : verseCount .Hebrew v3_99 = 28 ∧ verseTotal .Hebrew v3_99 = 1922 := ⟨rfl, rfl⟩

/-- Psalms 79:1 (Pym 57, 3567). -/
def v3_100 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Yod, .MemFinal]
  ]
theorem v3_100_pair : verseCount .Hebrew v3_100 = 57 ∧ verseTotal .Hebrew v3_100 = 3567 := ⟨rfl, rfl⟩

/-- Psalms 79:2 (Pym 45, 3526). -/
def v3_101 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Het, .Yod, .Tav, .Vav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v3_101_pair : verseCount .Hebrew v3_101 = 45 ∧ verseTotal .Hebrew v3_101 = 3526 := ⟨rfl, rfl⟩

/-- Psalms 79:3 (Pym 31, 2041). -/
def v3_102 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Kaf, .Vav],
    [.Dalet, .Mem, .MemFinal],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Vav, .Bet, .Resh]
  ]
theorem v3_102_pair : verseCount .Hebrew v3_102 = 31 ∧ verseTotal .Hebrew v3_102 = 2041 := ⟨rfl, rfl⟩

/-- Psalms 79:4 (Pym 33, 1715). -/
def v3_103 : VerseOf .Hebrew := [
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Het, .Resh, .Pe, .He],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Gimel],
    [.Vav, .Qof, .Lamed, .Samekh],
    [.Lamed, .Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v3_103_pair : verseCount .Hebrew v3_103 = 33 ∧ verseTotal .Hebrew v3_103 = 1715 := ⟨rfl, rfl⟩

/-- Psalms 79:5 (Pym 30, 2464). -/
def v3_104 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Alef, .Nun, .PeFinal],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Tav, .Bet, .Ayin, .Resh],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Shin],
    [.Qof, .Nun, .Alef, .Tav, .KafFinal]
  ]
theorem v3_104_pair : verseCount .Hebrew v3_104 = 30 ∧ verseTotal .Hebrew v3_104 = 2464 := ⟨rfl, rfl⟩

/-- Psalms 79:6 (Pym 46, 3448). -/
def v3_105 : VerseOf .Hebrew := [
    [.Shin, .Pe, .KafFinal],
    [.Het, .Mem, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef, .Vav]
  ]
theorem v3_105_pair : verseCount .Hebrew v3_105 = 46 ∧ verseTotal .Hebrew v3_105 = 3448 := ⟨rfl, rfl⟩

/-- Psalms 79:7 (Pym 22, 1489). -/
def v3_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Tav],
    [.Nun, .Vav, .He, .Vav],
    [.He, .Shin, .Mem, .Vav]
  ]
theorem v3_106_pair : verseCount .Hebrew v3_106 = 22 ∧ verseTotal .Hebrew v3_106 = 1489 := ⟨rfl, rfl⟩

/-- Psalms 79:8 (Pym 44, 2781). -/
def v3_107 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Vav, .Nun, .Tav],
    [.Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .He, .Resh],
    [.Yod, .Qof, .Dalet, .Mem, .Vav, .Nun, .Vav],
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Dalet, .Lamed, .Vav, .Nun, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v3_107_pair : verseCount .Hebrew v3_107 = 44 ∧ verseTotal .Hebrew v3_107 = 2781 := ⟨rfl, rfl⟩

/-- Psalms 79:9 (Pym 53, 3150). -/
def v3_108 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v3_108_pair : verseCount .Hebrew v3_108 = 53 ∧ verseTotal .Hebrew v3_108 = 3150 := ⟨rfl, rfl⟩

/-- Psalms 79:10 (Pym 54, 2035). -/
def v3_109 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Bet, .Gimel, .Yod, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Nun, .Qof, .Mem, .Tav],
    [.Dalet, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .Shin, .Pe, .Vav, .KafFinal]
  ]
theorem v3_109_pair : verseCount .Hebrew v3_109 = 54 ∧ verseTotal .Hebrew v3_109 = 2035 := ⟨rfl, rfl⟩

/-- Psalms 79:11 (Pym 38, 3305). -/
def v3_110 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Nun, .Qof, .Tav],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Kaf, .Gimel, .Dalet, .Lamed],
    [.Zayin, .Resh, .Vav, .Ayin, .KafFinal],
    [.He, .Vav, .Tav, .Resh],
    [.Bet, .Nun, .Yod],
    [.Tav, .Mem, .Vav, .Tav, .He]
  ]
theorem v3_110_pair : verseCount .Hebrew v3_110 = 38 ∧ verseTotal .Hebrew v3_110 = 3305 := ⟨rfl, rfl⟩

/-- Psalms 79:12 (Pym 40, 3398). -/
def v3_111 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod, .Nun, .Vav],
    [.Shin, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Het, .Yod, .Qof, .MemFinal],
    [.Het, .Resh, .Pe, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Resh, .Pe, .Vav, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v3_111_pair : verseCount .Hebrew v3_111 = 40 ∧ verseTotal .Hebrew v3_111 = 3398 := ⟨rfl, rfl⟩

/-- Psalms 79:13 (Pym 45, 3118). -/
def v3_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .KafFinal],
    [.Nun, .Vav, .Dalet, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Nun, .Samekh, .Pe, .Resh],
    [.Tav, .He, .Lamed, .Tav, .KafFinal]
  ]
theorem v3_112_pair : verseCount .Hebrew v3_112 = 45 ∧ verseTotal .Hebrew v3_112 = 3118 := ⟨rfl, rfl⟩

/-- Psalms 80:1 (Pym 25, 1893). -/
def v3_113 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Alef, .Lamed],
    [.Shin, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Vav, .Tav],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Mem, .Zayin, .Mem, .Vav, .Resh]
  ]
theorem v3_113_pair : verseCount .Hebrew v3_113 = 25 ∧ verseTotal .Hebrew v3_113 = 1893 := ⟨rfl, rfl⟩

/-- Psalms 80:2 (Pym 41, 2040). -/
def v3_114 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Nun, .He, .Gimel],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .Shin, .Bet],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Vav, .Pe, .Yod, .Ayin, .He]
  ]
theorem v3_114_pair : verseCount .Hebrew v3_114 = 41 ∧ verseTotal .Hebrew v3_114 = 2040 := ⟨rfl, rfl⟩

/-- Psalms 80:3 (Pym 46, 3535). -/
def v3_115 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Ayin, .Vav, .Resh, .Resh, .He],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal],
    [.Vav, .Lamed, .Kaf, .He],
    [.Lamed, .Yod, .Shin, .Ayin, .Tav, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v3_115_pair : verseCount .Hebrew v3_115 = 46 ∧ verseTotal .Hebrew v3_115 = 3535 := ⟨rfl, rfl⟩

/-- Psalms 80:4 (Pym 25, 1268). -/
def v3_116 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Vav, .He, .Alef, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Vav, .Shin, .Ayin, .He]
  ]
theorem v3_116_pair : verseCount .Hebrew v3_116 = 25 ∧ verseTotal .Hebrew v3_116 = 1268 := ⟨rfl, rfl⟩

/-- Psalms 80:5 (Pym 31, 2997). -/
def v3_117 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Ayin, .Shin, .Nun, .Tav],
    [.Bet, .Tav, .Pe, .Lamed, .Tav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v3_117_pair : verseCount .Hebrew v3_117 = 31 ∧ verseTotal .Hebrew v3_117 = 2997 := ⟨rfl, rfl⟩

/-- Psalms 80:6 (Pym 29, 2707). -/
def v3_118 : VerseOf .Hebrew := [
    [.He, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Dalet, .Mem, .Ayin, .He],
    [.Vav, .Tav, .Shin, .Qof, .Mem, .Vav],
    [.Bet, .Dalet, .Mem, .Ayin, .Vav, .Tav],
    [.Shin, .Lamed, .Yod, .Shin]
  ]
theorem v3_118_pair : verseCount .Hebrew v3_118 = 29 ∧ verseTotal .Hebrew v3_118 = 2707 := ⟨rfl, rfl⟩

/-- Psalms 80:7 (Pym 32, 1652). -/
def v3_119 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Yod, .Mem, .Nun, .Vav],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Yod, .Lamed, .Ayin, .Gimel, .Vav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v3_119_pair : verseCount .Hebrew v3_119 = 32 ∧ verseTotal .Hebrew v3_119 = 1652 := ⟨rfl, rfl⟩

/-- Psalms 80:8 (Pym 30, 1767). -/
def v3_120 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Vav, .He, .Alef, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Vav, .Shin, .Ayin, .He]
  ]
theorem v3_120_pair : verseCount .Hebrew v3_120 = 30 ∧ verseTotal .Hebrew v3_120 = 1767 := ⟨rfl, rfl⟩

/-- Psalms 80:9 (Pym 26, 2545). -/
def v3_121 : VerseOf .Hebrew := [
    [.Gimel, .Pe, .NunFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Tav, .Samekh, .Yod, .Ayin],
    [.Tav, .Gimel, .Resh, .Shin],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Tav, .Tet, .Ayin, .He]
  ]
theorem v3_121_pair : verseCount .Hebrew v3_121 = 26 ∧ verseTotal .Hebrew v3_121 = 2545 := ⟨rfl, rfl⟩

/-- Psalms 80:10 (Pym 27, 3504). -/
def v3_122 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Yod, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .He],
    [.Vav, .Tav, .Shin, .Resh, .Shin],
    [.Shin, .Resh, .Shin, .Yod, .He],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v3_122_pair : verseCount .Hebrew v3_122 = 27 ∧ verseTotal .Hebrew v3_122 = 3504 := ⟨rfl, rfl⟩

/-- Psalms 80:11 (Pym 22, 936). -/
def v3_123 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Tsadi, .Lamed, .He],
    [.Vav, .Ayin, .Nun, .Pe, .Yod, .He],
    [.Alef, .Resh, .Zayin, .Yod],
    [.Alef, .Lamed]
  ]
theorem v3_123_pair : verseCount .Hebrew v3_123 = 22 ∧ verseTotal .Hebrew v3_123 = 936 := ⟨rfl, rfl⟩

/-- Psalms 80:12 (Pym 27, 2146). -/
def v3_124 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Lamed, .Het],
    [.Qof, .Tsadi, .Yod, .Resh, .He],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Nun, .He, .Resh],
    [.Yod, .Vav, .Nun, .Qof, .Vav, .Tav, .Yod, .He]
  ]
theorem v3_124_pair : verseCount .Hebrew v3_124 = 27 ∧ verseTotal .Hebrew v3_124 = 2146 := ⟨rfl, rfl⟩

/-- Psalms 80:13 (Pym 26, 1841). -/
def v3_125 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Pe, .Resh, .Tsadi, .Tav],
    [.Gimel, .Dalet, .Resh, .Yod, .He],
    [.Vav, .Alef, .Resh, .Vav, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal]
  ]
theorem v3_125_pair : verseCount .Hebrew v3_125 = 26 ∧ verseTotal .Hebrew v3_125 = 1841 := ⟨rfl, rfl⟩

/-- Psalms 80:14 (Pym 27, 1609). -/
def v3_126 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Resh, .Samekh, .Mem, .Nun, .He],
    [.Het, .Zayin, .Yod, .Resh],
    [.Mem, .Yod, .Ayin, .Resh],
    [.Vav, .Zayin, .Yod, .Zayin],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Resh, .Ayin, .Nun, .He]
  ]
theorem v3_126_pair : verseCount .Hebrew v3_126 = 27 ∧ verseTotal .Hebrew v3_126 = 1609 := ⟨rfl, rfl⟩

/-- Psalms 80:15 (Pym 37, 2333). -/
def v3_127 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Bet],
    [.Nun, .Alef],
    [.He, .Bet, .Tet],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .Pe, .Qof, .Dalet],
    [.Gimel, .Pe, .NunFinal],
    [.Zayin, .Alef, .Tav]
  ]
theorem v3_127_pair : verseCount .Hebrew v3_127 = 37 ∧ verseTotal .Hebrew v3_127 = 2333 := ⟨rfl, rfl⟩

/-- Psalms 80:16 (Pym 28, 1590). -/
def v3_128 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .Ayin, .He],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Tav, .He],
    [.Lamed, .KafFinal]
  ]
theorem v3_128_pair : verseCount .Hebrew v3_128 = 28 ∧ verseTotal .Hebrew v3_128 = 1590 := ⟨rfl, rfl⟩

/-- Psalms 80:17 (Pym 26, 1883). -/
def v3_129 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Pe, .He],
    [.Bet, .Alef, .Shin],
    [.Kaf, .Samekh, .Vav, .Het, .He],
    [.Mem, .Gimel, .Ayin, .Resh, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav]
  ]
theorem v3_129_pair : verseCount .Hebrew v3_129 = 26 ∧ verseTotal .Hebrew v3_129 = 1883 := ⟨rfl, rfl⟩

/-- Psalms 80:18 (Pym 29, 1768). -/
def v3_130 : VerseOf .Hebrew := [
    [.Tav, .He, .Yod],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Tav],
    [.Lamed, .KafFinal]
  ]
theorem v3_130_pair : verseCount .Hebrew v3_130 = 29 ∧ verseTotal .Hebrew v3_130 = 1768 := ⟨rfl, rfl⟩

/-- Psalms 80:19 (Pym 24, 1449). -/
def v3_131 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Samekh, .Vav, .Gimel],
    [.Mem, .Mem, .KafFinal],
    [.Tav, .Het, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Shin, .Mem, .KafFinal],
    [.Nun, .Qof, .Resh, .Alef]
  ]
theorem v3_131_pair : verseCount .Hebrew v3_131 = 24 ∧ verseTotal .Hebrew v3_131 = 1449 := ⟨rfl, rfl⟩

/-- Psalms 80:20 (Pym 33, 1787). -/
def v3_132 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.He, .Alef, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Vav, .Shin, .Ayin, .He]
  ]
theorem v3_132_pair : verseCount .Hebrew v3_132 = 33 ∧ verseTotal .Hebrew v3_132 = 1787 := ⟨rfl, rfl⟩

/-- Psalms 81:1 (Pym 16, 1307). -/
def v3_133 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Tav, .Yod, .Tav],
    [.Lamed, .Alef, .Samekh, .PeFinal]
  ]
theorem v3_133_pair : verseCount .Hebrew v3_133 = 16 ∧ verseTotal .Hebrew v3_133 = 1307 := ⟨rfl, rfl⟩

/-- Psalms 81:2 (Pym 31, 1125). -/
def v3_134 : VerseOf .Hebrew := [
    [.He, .Resh, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Vav, .Zayin, .Nun, .Vav],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v3_134_pair : verseCount .Hebrew v3_134 = 31 ∧ verseTotal .Hebrew v3_134 = 1125 := ⟨rfl, rfl⟩

/-- Psalms 81:3 (Pym 26, 2139). -/
def v3_135 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Zayin, .Mem, .Resh, .He],
    [.Vav, .Tav, .Nun, .Vav],
    [.Tav, .PeFinal],
    [.Kaf, .Nun, .Vav, .Resh],
    [.Nun, .Ayin, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Bet, .Lamed]
  ]
theorem v3_135_pair : verseCount .Hebrew v3_135 = 26 ∧ verseTotal .Hebrew v3_135 = 2139 := ⟨rfl, rfl⟩

/-- Psalms 81:4 (Pym 24, 1716). -/
def v3_136 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Het, .Dalet, .Shin],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Kaf, .Samekh, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Het, .Gimel, .Nun, .Vav]
  ]
theorem v3_136_pair : verseCount .Hebrew v3_136 = 24 ∧ verseTotal .Hebrew v3_136 = 1716 := ⟨rfl, rfl⟩

/-- Psalms 81:5 (Pym 26, 1408). -/
def v3_137 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Qof],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v3_137_pair : verseCount .Hebrew v3_137 = 26 ∧ verseTotal .Hebrew v3_137 = 1408 := ⟨rfl, rfl⟩

/-- Psalms 81:6 (Pym 42, 3975). -/
def v3_138 : VerseOf .Hebrew := [
    [.Ayin, .Dalet, .Vav, .Tav],
    [.Bet, .Yod, .He, .Vav, .Samekh, .PeFinal],
    [.Shin, .Mem, .Vav],
    [.Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Pe, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Shin, .Mem, .Ayin]
  ]
theorem v3_138_pair : verseCount .Hebrew v3_138 = 42 ∧ verseTotal .Hebrew v3_138 = 3975 := ⟨rfl, rfl⟩

/-- Psalms 81:7 (Pym 29, 2086). -/
def v3_139 : VerseOf .Hebrew := [
    [.He, .Samekh, .Yod, .Resh, .Vav, .Tav, .Yod],
    [.Mem, .Samekh, .Bet, .Lamed],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Mem, .Dalet, .Vav, .Dalet],
    [.Tav, .Ayin, .Bet, .Resh, .Nun, .He]
  ]
theorem v3_139_pair : verseCount .Hebrew v3_139 = 29 ∧ verseTotal .Hebrew v3_139 = 2086 := ⟨rfl, rfl⟩

/-- Psalms 81:8 (Pym 42, 2849). -/
def v3_140 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Resh, .He],
    [.Qof, .Resh, .Alef, .Tav],
    [.Vav, .Alef, .Het, .Lamed, .Tsadi, .KafFinal],
    [.Alef, .Ayin, .Nun, .KafFinal],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Resh, .Ayin, .MemFinal],
    [.Alef, .Bet, .Het, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_140_pair : verseCount .Hebrew v3_140 = 42 ∧ verseTotal .Hebrew v3_140 = 2849 := ⟨rfl, rfl⟩

/-- Psalms 81:9 (Pym 27, 2080). -/
def v3_141 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Ayin, .Yod, .Dalet, .He],
    [.Bet, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Lamed, .Yod]
  ]
theorem v3_141_pair : verseCount .Hebrew v3_141 = 27 ∧ verseTotal .Hebrew v3_141 = 2080 := ⟨rfl, rfl⟩

/-- Psalms 81:10 (Pym 27, 1808). -/
def v3_142 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Zayin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .Alef, .Lamed],
    [.Nun, .Kaf, .Resh]
  ]
theorem v3_142_pair : verseCount .Hebrew v3_142 = 27 ∧ verseTotal .Hebrew v3_142 = 1808 := ⟨rfl, rfl⟩

/-- Psalms 81:11 (Pym 41, 1463). -/
def v3_143 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Mem, .Ayin, .Lamed, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Het, .Bet],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Lamed, .Alef, .He, .Vav]
  ]
theorem v3_143_pair : verseCount .Hebrew v3_143 = 41 ∧ verseTotal .Hebrew v3_143 = 1463 := ⟨rfl, rfl⟩

/-- Psalms 81:12 (Pym 27, 1369). -/
def v3_144 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Yod]
  ]
theorem v3_144_pair : verseCount .Hebrew v3_144 = 27 ∧ verseTotal .Hebrew v3_144 = 1369 := ⟨rfl, rfl⟩

/-- Psalms 81:13 (Pym 31, 2281). -/
def v3_145 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He, .Vav],
    [.Bet, .Shin, .Resh, .Yod, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Mem, .Vav, .Ayin, .Tsadi, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v3_145_pair : verseCount .Hebrew v3_145 = 31 ∧ verseTotal .Hebrew v3_145 = 2281 := ⟨rfl, rfl⟩

/-- Psalms 81:14 (Pym 25, 1454). -/
def v3_146 : VerseOf .Hebrew := [
    [.Lamed, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .He, .Lamed, .Kaf, .Vav]
  ]
theorem v3_146_pair : verseCount .Hebrew v3_146 = 25 ∧ verseTotal .Hebrew v3_146 = 1454 := ⟨rfl, rfl⟩

/-- Psalms 81:15 (Pym 31, 1152). -/
def v3_147 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Kaf, .Nun, .Yod, .Ayin],
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .Yod]
  ]
theorem v3_147_pair : verseCount .Hebrew v3_147 = 31 ∧ verseTotal .Hebrew v3_147 = 1152 := ⟨rfl, rfl⟩

/-- Psalms 81:16 (Pym 28, 1524). -/
def v3_148 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Kaf, .Het, .Shin, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_148_pair : verseCount .Hebrew v3_148 = 28 ∧ verseTotal .Hebrew v3_148 = 1524 := ⟨rfl, rfl⟩

/-- Psalms 81:17 (Pym 29, 1241). -/
def v3_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Yod, .Lamed, .He, .Vav],
    [.Mem, .Het, .Lamed, .Bet],
    [.Het, .Tet, .He],
    [.Vav, .Mem, .Tsadi, .Vav, .Resh],
    [.Dalet, .Bet, .Shin],
    [.Alef, .Shin, .Bet, .Yod, .Ayin, .KafFinal]
  ]
theorem v3_149_pair : verseCount .Hebrew v3_149 = 29 ∧ verseTotal .Hebrew v3_149 = 1241 := ⟨rfl, rfl⟩

/-- Psalms 82:1 (Pym 36, 1988). -/
def v3_150 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Bet],
    [.Bet, .Ayin, .Dalet, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Pe, .Tet]
  ]
theorem v3_150_pair : verseCount .Hebrew v3_150 = 36 ∧ verseTotal .Hebrew v3_150 = 1988 := ⟨rfl, rfl⟩

/-- Psalms 82:2 (Pym 29, 2993). -/
def v3_151 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Tav, .Shin, .Pe, .Tet, .Vav],
    [.Ayin, .Vav, .Lamed],
    [.Vav, .Pe, .Nun, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Shin, .Alef, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_151_pair : verseCount .Hebrew v3_151 = 29 ∧ verseTotal .Hebrew v3_151 = 2993 := ⟨rfl, rfl⟩

/-- Psalms 82:3 (Pym 23, 1742). -/
def v3_152 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tet, .Vav],
    [.Dalet, .Lamed],
    [.Vav, .Yod, .Tav, .Vav, .MemFinal],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Resh, .Shin],
    [.He, .Tsadi, .Dalet, .Yod, .Qof, .Vav]
  ]
theorem v3_152_pair : verseCount .Hebrew v3_152 = 23 ∧ verseTotal .Hebrew v3_152 = 1742 := ⟨rfl, rfl⟩

/-- Psalms 82:4 (Pym 25, 1049). -/
def v3_153 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Tet, .Vav],
    [.Dalet, .Lamed],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Yod, .Dalet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.He, .Tsadi, .Yod, .Lamed, .Vav]
  ]
theorem v3_153_pair : verseCount .Hebrew v3_153 = 25 ∧ verseTotal .Hebrew v3_153 = 1049 := ⟨rfl, rfl⟩

/-- Psalms 82:5 (Pym 40, 1574). -/
def v3_154 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Bet, .Het, .Shin, .Kaf, .He],
    [.Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Yod, .Mem, .Vav, .Tet, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Vav, .Samekh, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v3_154_pair : verseCount .Hebrew v3_154 = 40 ∧ verseTotal .Hebrew v3_154 = 1574 := ⟨rfl, rfl⟩

/-- Psalms 82:6 (Pym 29, 1583). -/
def v3_155 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Kaf, .Lamed, .Kaf, .MemFinal]
  ]
theorem v3_155_pair : verseCount .Hebrew v3_155 = 29 ∧ verseTotal .Hebrew v3_155 = 1583 := ⟨rfl, rfl⟩

/-- Psalms 82:7 (Pym 27, 2148). -/
def v3_156 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .NunFinal],
    [.Kaf, .Alef, .Dalet, .MemFinal],
    [.Tav, .Mem, .Vav, .Tav, .Vav, .NunFinal],
    [.Vav, .Kaf, .Alef, .Het, .Dalet],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Tav, .Pe, .Lamed, .Vav]
  ]
theorem v3_156_pair : verseCount .Hebrew v3_156 = 27 ∧ verseTotal .Hebrew v3_156 = 2148 := ⟨rfl, rfl⟩

/-- Psalms 82:8 (Pym 34, 1967). -/
def v3_157 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Nun, .Het, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v3_157_pair : verseCount .Hebrew v3_157 = 34 ∧ verseTotal .Hebrew v3_157 = 1967 := ⟨rfl, rfl⟩

/-- Psalms 83:1 (Pym 12, 974). -/
def v3_158 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Alef, .Samekh, .PeFinal]
  ]
theorem v3_158_pair : verseCount .Hebrew v3_158 = 12 ∧ verseTotal .Hebrew v3_158 = 974 := ⟨rfl, rfl⟩

/-- Psalms 83:2 (Pym 27, 2037). -/
def v3_159 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Mem, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Resh, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Qof, .Tet],
    [.Alef, .Lamed]
  ]
theorem v3_159_pair : verseCount .Hebrew v3_159 = 27 ∧ verseTotal .Hebrew v3_159 = 2037 := ⟨rfl, rfl⟩

/-- Psalms 83:3 (Pym 31, 1545). -/
def v3_160 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .He, .Mem, .Yod, .Vav, .NunFinal],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Nun, .Shin, .Alef, .Vav],
    [.Resh, .Alef, .Shin]
  ]
theorem v3_160_pair : verseCount .Hebrew v3_160 = 31 ∧ verseTotal .Hebrew v3_160 = 1545 := ⟨rfl, rfl⟩

/-- Psalms 83:4 (Pym 29, 1584). -/
def v3_161 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Ayin, .Resh, .Yod, .Mem, .Vav],
    [.Samekh, .Vav, .Dalet],
    [.Vav, .Yod, .Tav, .Yod, .Ayin, .Tsadi, .Vav],
    [.Ayin, .Lamed],
    [.Tsadi, .Pe, .Vav, .Nun, .Yod, .KafFinal]
  ]
theorem v3_161_pair : verseCount .Hebrew v3_161 = 29 ∧ verseTotal .Hebrew v3_161 = 1584 := ⟨rfl, rfl⟩

/-- Psalms 83:5 (Pym 35, 1735). -/
def v3_162 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Kaf, .Het, .Yod, .Dalet, .MemFinal],
    [.Mem, .Gimel, .Vav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Shin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v3_162_pair : verseCount .Hebrew v3_162 = 35 ∧ verseTotal .Hebrew v3_162 = 1735 := ⟨rfl, rfl⟩

/-- Psalms 83:6 (Pym 26, 1690). -/
def v3_163 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Vav, .Ayin, .Tsadi, .Vav],
    [.Lamed, .Bet],
    [.Yod, .Het, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .Kaf, .Resh, .Tav, .Vav]
  ]
theorem v3_163_pair : verseCount .Hebrew v3_163 = 26 ∧ verseTotal .Hebrew v3_163 = 1690 := ⟨rfl, rfl⟩

/-- Psalms 83:7 (Pym 27, 917). -/
def v3_164 : VerseOf .Hebrew := [
    [.Alef, .He, .Lamed, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed, .Yod, .MemFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .He, .Gimel, .Resh, .Yod, .MemFinal]
  ]
theorem v3_164_pair : verseCount .Hebrew v3_164 = 27 ∧ verseTotal .Hebrew v3_164 = 917 := ⟨rfl, rfl⟩

/-- Psalms 83:8 (Pym 26, 1991). -/
def v3_165 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Lamed],
    [.Vav, .Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof],
    [.Pe, .Lamed, .Shin, .Tav],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod],
    [.Tsadi, .Vav, .Resh]
  ]
theorem v3_165_pair : verseCount .Hebrew v3_165 = 26 ∧ verseTotal .Hebrew v3_165 = 1991 := ⟨rfl, rfl⟩

/-- Psalms 83:9 (Pym 30, 1327). -/
def v3_166 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Nun, .Lamed, .Vav, .He],
    [.Ayin, .Mem, .MemFinal],
    [.He, .Yod, .Vav],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Tet],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_166_pair : verseCount .Hebrew v3_166 = 30 ∧ verseTotal .Hebrew v3_166 = 1327 := ⟨rfl, rfl⟩

/-- Psalms 83:10 (Pym 31, 1573). -/
def v3_167 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Mem, .Dalet, .Yod, .NunFinal],
    [.Kaf, .Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Kaf, .Yod, .Bet, .Yod, .NunFinal],
    [.Bet, .Nun, .Het, .Lamed],
    [.Qof, .Yod, .Shin, .Vav, .NunFinal]
  ]
theorem v3_167_pair : verseCount .Hebrew v3_167 = 31 ∧ verseTotal .Hebrew v3_167 = 1573 := ⟨rfl, rfl⟩

/-- Psalms 83:11 (Pym 23, 932). -/
def v3_168 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Mem, .Dalet, .Vav],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Dalet, .Alef, .Resh],
    [.He, .Yod, .Vav],
    [.Dalet, .Mem, .NunFinal],
    [.Lamed, .Alef, .Dalet, .Mem, .He]
  ]
theorem v3_168_pair : verseCount .Hebrew v3_168 = 23 ∧ verseTotal .Hebrew v3_168 = 932 := ⟨rfl, rfl⟩

/-- Psalms 83:12 (Pym 40, 1781). -/
def v3_169 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Tav, .Mem, .Vav],
    [.Nun, .Dalet, .Yod, .Bet, .Mem, .Vav],
    [.Kaf, .Ayin, .Resh, .Bet],
    [.Vav, .Kaf, .Zayin, .Alef, .Bet],
    [.Vav, .Kaf, .Zayin, .Bet, .Het],
    [.Vav, .Kaf, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Kaf, .Lamed],
    [.Nun, .Samekh, .Yod, .Kaf, .Mem, .Vav]
  ]
theorem v3_169_pair : verseCount .Hebrew v3_169 = 40 ∧ verseTotal .Hebrew v3_169 = 1781 := ⟨rfl, rfl⟩

/-- Psalms 83:13 (Pym 26, 2343). -/
def v3_170 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.Nun, .Yod, .Resh, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Nun, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v3_170_pair : verseCount .Hebrew v3_170 = 26 ∧ verseTotal .Hebrew v3_170 = 2343 := ⟨rfl, rfl⟩

/-- Psalms 83:14 (Pym 24, 1692). -/
def v3_171 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Shin, .Yod, .Tav, .Mem, .Vav],
    [.Kaf, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Kaf, .Qof, .Shin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Vav, .Het]
  ]
theorem v3_171_pair : verseCount .Hebrew v3_171 = 24 ∧ verseTotal .Hebrew v3_171 = 1692 := ⟨rfl, rfl⟩

/-- Psalms 83:15 (Pym 24, 2040). -/
def v3_172 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin],
    [.Tav, .Bet, .Ayin, .Resh],
    [.Yod, .Ayin, .Resh],
    [.Vav, .Kaf, .Lamed, .He, .Bet, .He],
    [.Tav, .Lamed, .He, .Tet],
    [.He, .Resh, .Yod, .MemFinal]
  ]
theorem v3_172_pair : verseCount .Hebrew v3_172 = 24 ∧ verseTotal .Hebrew v3_172 = 2040 := ⟨rfl, rfl⟩

/-- Psalms 83:16 (Pym 24, 2197). -/
def v3_173 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Tav, .Resh, .Dalet, .Pe, .MemFinal],
    [.Bet, .Samekh, .Ayin, .Resh, .KafFinal],
    [.Vav, .Bet, .Samekh, .Vav, .Pe, .Tav, .KafFinal],
    [.Tav, .Bet, .He, .Lamed, .MemFinal]
  ]
theorem v3_173_pair : verseCount .Hebrew v3_173 = 24 ∧ verseTotal .Hebrew v3_173 = 2197 := ⟨rfl, rfl⟩

/-- Psalms 83:17 (Pym 25, 1252). -/
def v3_174 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Alef],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_174_pair : verseCount .Hebrew v3_174 = 25 ∧ verseTotal .Hebrew v3_174 = 1252 := ⟨rfl, rfl⟩

/-- Psalms 83:18 (Pym 27, 874). -/
def v3_175 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .He, .Lamed, .Vav],
    [.Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet],
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .Vav]
  ]
theorem v3_175_pair : verseCount .Hebrew v3_175 = 27 ∧ verseTotal .Hebrew v3_175 = 874 := ⟨rfl, rfl⟩

/-- Psalms 83:19 (Pym 34, 1586). -/
def v3_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_176_pair : verseCount .Hebrew v3_176 = 34 ∧ verseTotal .Hebrew v3_176 = 1586 := ⟨rfl, rfl⟩

/-- Psalms 84:1 (Pym 24, 1829). -/
def v3_177 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Tav, .Yod, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh]
  ]
theorem v3_177_pair : verseCount .Hebrew v3_177 = 24 ∧ verseTotal .Hebrew v3_177 = 1829 := ⟨rfl, rfl⟩

/-- Psalms 84:2 (Pym 25, 1850). -/
def v3_178 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Dalet, .Yod, .Dalet, .Vav, .Tav],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v3_178_pair : verseCount .Hebrew v3_178 = 25 ∧ verseTotal .Hebrew v3_178 = 1850 := ⟨rfl, rfl⟩

/-- Psalms 84:3 (Pym 45, 2875). -/
def v3_179 : VerseOf .Hebrew := [
    [.Nun, .Kaf, .Samekh, .Pe, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed, .Tav, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Bet, .Shin, .Resh, .Yod],
    [.Yod, .Resh, .Nun, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Het, .Yod]
  ]
theorem v3_179_pair : verseCount .Hebrew v3_179 = 45 ∧ verseTotal .Hebrew v3_179 = 2875 := ⟨rfl, rfl⟩

/-- Psalms 84:4 (Pym 62, 4649). -/
def v3_180 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Mem, .Tsadi, .Alef, .He],
    [.Bet, .Yod, .Tav],
    [.Vav, .Dalet, .Resh, .Vav, .Resh],
    [.Qof, .NunFinal],
    [.Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Tav, .He],
    [.Alef, .Pe, .Resh, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Vav, .Alef, .Lamed, .He, .Yod]
  ]
theorem v3_180_pair : verseCount .Hebrew v3_180 = 62 ∧ verseTotal .Hebrew v3_180 = 4649 := ⟨rfl, rfl⟩

/-- Psalms 84:5 (Pym 25, 1547). -/
def v3_181 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .He, .Lamed, .Lamed, .Vav, .KafFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_181_pair : verseCount .Hebrew v3_181 = 25 ∧ verseTotal .Hebrew v3_181 = 1547 := ⟨rfl, rfl⟩

/-- Psalms 84:6 (Pym 24, 1309). -/
def v3_182 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Vav, .Zayin],
    [.Lamed, .Vav],
    [.Bet, .KafFinal],
    [.Mem, .Samekh, .Lamed, .Vav, .Tav],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal]
  ]
theorem v3_182_pair : verseCount .Hebrew v3_182 = 24 ∧ verseTotal .Hebrew v3_182 = 1309 := ⟨rfl, rfl⟩

/-- Psalms 84:7 (Pym 38, 2445). -/
def v3_183 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Yod],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Bet, .Kaf, .Alef],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Yod, .Shin, .Yod, .Tav, .Vav, .He, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Resh, .Kaf, .Vav, .Tav],
    [.Yod, .Ayin, .Tet, .He],
    [.Mem, .Vav, .Resh, .He]
  ]
theorem v3_183_pair : verseCount .Hebrew v3_183 = 38 ∧ verseTotal .Hebrew v3_183 = 2445 := ⟨rfl, rfl⟩

/-- Psalms 84:8 (Pym 29, 724). -/
def v3_184 : VerseOf .Hebrew := [
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Mem, .Het, .Yod, .Lamed],
    [.Alef, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v3_184_pair : verseCount .Hebrew v3_184 = 29 ∧ verseTotal .Hebrew v3_184 = 724 := ⟨rfl, rfl⟩

/-- Psalms 84:9 (Pym 40, 2347). -/
def v3_185 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Ayin, .He],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_185_pair : verseCount .Hebrew v3_185 = 40 ∧ verseTotal .Hebrew v3_185 = 2347 := ⟨rfl, rfl⟩

/-- Psalms 84:10 (Pym 25, 981). -/
def v3_186 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Nun, .Nun, .Vav],
    [.Resh, .Alef, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Tet],
    [.Pe, .Nun, .Yod],
    [.Mem, .Shin, .Yod, .Het, .KafFinal]
  ]
theorem v3_186_pair : verseCount .Hebrew v3_186 = 25 ∧ verseTotal .Hebrew v3_186 = 981 := ⟨rfl, rfl⟩

/-- Psalms 84:11 (Pym 49, 3163). -/
def v3_187 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Mem, .Alef, .Lamed, .PeFinal],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.He, .Samekh, .Tav, .Vav, .Pe, .PeFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Dalet, .Vav, .Resh],
    [.Bet, .Alef, .He, .Lamed, .Yod],
    [.Resh, .Shin, .Ayin]
  ]
theorem v3_187_pair : verseCount .Hebrew v3_187 = 49 ∧ verseTotal .Hebrew v3_187 = 3163 := ⟨rfl, rfl⟩

/-- Psalms 84:12 (Pym 52, 2308). -/
def v3_188 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Shin],
    [.Vav, .Mem, .Gimel, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .NunFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Nun, .Ayin],
    [.Tet, .Vav, .Bet],
    [.Lamed, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v3_188_pair : verseCount .Hebrew v3_188 = 52 ∧ verseTotal .Hebrew v3_188 = 2308 := ⟨rfl, rfl⟩

/-- Psalms 84:13 (Pym 21, 1122). -/
def v3_189 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Tet, .Het],
    [.Bet, .KafFinal]
  ]
theorem v3_189_pair : verseCount .Hebrew v3_189 = 21 ∧ verseTotal .Hebrew v3_189 = 1122 := ⟨rfl, rfl⟩

/-- Psalms 85:1 (Pym 17, 911). -/
def v3_190 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh]
  ]
theorem v3_190_pair : verseCount .Hebrew v3_190 = 17 ∧ verseTotal .Hebrew v3_190 = 911 := ⟨rfl, rfl⟩

/-- Psalms 85:2 (Pym 23, 2629). -/
def v3_191 : VerseOf .Hebrew := [
    [.Resh, .Tsadi, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v3_191_pair : verseCount .Hebrew v3_191 = 23 ∧ verseTotal .Hebrew v3_191 = 2629 := ⟨rfl, rfl⟩

/-- Psalms 85:3 (Pym 24, 2100). -/
def v3_192 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Samekh, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_192_pair : verseCount .Hebrew v3_192 = 24 ∧ verseTotal .Hebrew v3_192 = 2100 := ⟨rfl, rfl⟩

/-- Psalms 85:4 (Pym 25, 2411). -/
def v3_193 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh, .Tav, .KafFinal],
    [.He, .Shin, .Yod, .Bet, .Vav, .Tav],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .KafFinal]
  ]
theorem v3_193_pair : verseCount .Hebrew v3_193 = 25 ∧ verseTotal .Hebrew v3_193 = 2411 := ⟨rfl, rfl⟩

/-- Psalms 85:5 (Pym 26, 1473). -/
def v3_194 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Vav, .He, .Pe, .Resh],
    [.Kaf, .Ayin, .Samekh, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav]
  ]
theorem v3_194_pair : verseCount .Hebrew v3_194 = 26 ∧ verseTotal .Hebrew v3_194 = 1473 := ⟨rfl, rfl⟩

/-- Psalms 85:6 (Pym 26, 2075). -/
def v3_195 : VerseOf .Hebrew := [
    [.He, .Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Alef, .Nun, .PeFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Mem, .Shin, .KafFinal],
    [.Alef, .Pe, .KafFinal],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v3_195_pair : verseCount .Hebrew v3_195 = 26 ∧ verseTotal .Hebrew v3_195 = 2075 := ⟨rfl, rfl⟩

/-- Psalms 85:7 (Pym 26, 2146). -/
def v3_196 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.Tav, .Shin, .Vav, .Bet],
    [.Tav, .Het, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v3_196_pair : verseCount .Hebrew v3_196 = 26 ∧ verseTotal .Hebrew v3_196 = 2146 := ⟨rfl, rfl⟩

/-- Psalms 85:8 (Pym 24, 1722). -/
def v3_197 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Yod, .Shin, .Ayin, .KafFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav]
  ]
theorem v3_197_pair : verseCount .Hebrew v3_197 = 24 ∧ verseTotal .Hebrew v3_197 = 1722 := ⟨rfl, rfl⟩

/-- Psalms 85:9 (Pym 55, 2149). -/
def v3_198 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Mem, .Ayin, .He],
    [.Mem, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.He, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Kaf, .Samekh, .Lamed, .He]
  ]
theorem v3_198_pair : verseCount .Hebrew v3_198 = 55 ∧ verseTotal .Hebrew v3_198 = 2149 := ⟨rfl, rfl⟩

/-- Psalms 85:10 (Pym 30, 1753). -/
def v3_199 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Qof, .Resh, .Vav, .Bet],
    [.Lamed, .Yod, .Resh, .Alef, .Yod, .Vav],
    [.Yod, .Shin, .Ayin, .Vav],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Bet, .Alef, .Resh, .Tsadi, .Nun, .Vav]
  ]
theorem v3_199_pair : verseCount .Hebrew v3_199 = 30 ∧ verseTotal .Hebrew v3_199 = 1753 := ⟨rfl, rfl⟩

/-- Psalms 85:11 (Pym 24, 1990). -/
def v3_200 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Nun, .Pe, .Gimel, .Shin, .Vav],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.Nun, .Shin, .Qof, .Vav]
  ]
theorem v3_200_pair : verseCount .Hebrew v3_200 = 24 ∧ verseTotal .Hebrew v3_200 = 1990 := ⟨rfl, rfl⟩

/-- Psalms 85:12 (Pym 24, 2470). -/
def v3_201 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Tsadi, .Mem, .Het],
    [.Vav, .Tsadi, .Dalet, .Qof],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Shin, .Qof, .PeFinal]
  ]
theorem v3_201_pair : verseCount .Hebrew v3_201 = 24 ∧ verseTotal .Hebrew v3_201 = 2470 := ⟨rfl, rfl⟩

/-- Psalms 85:13 (Pym 27, 1807). -/
def v3_202 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tav, .NunFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Resh, .Tsadi, .Nun, .Vav],
    [.Tav, .Tav, .NunFinal],
    [.Yod, .Bet, .Vav, .Lamed, .He]
  ]
theorem v3_202_pair : verseCount .Hebrew v3_202 = 27 ∧ verseTotal .Hebrew v3_202 = 1807 := ⟨rfl, rfl⟩

/-- Psalms 85:14 (Pym 25, 1251). -/
def v3_203 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Yod, .He, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .Dalet, .Resh, .KafFinal],
    [.Pe, .Ayin, .Mem, .Yod, .Vav]
  ]
theorem v3_203_pair : verseCount .Hebrew v3_203 = 25 ∧ verseTotal .Hebrew v3_203 = 1251 := ⟨rfl, rfl⟩

/-- Psalms 86:1 (Pym 37, 1158). -/
def v3_204 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.He, .Tet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v3_204_pair : verseCount .Hebrew v3_204 = 37 ∧ verseTotal .Hebrew v3_204 = 1158 := ⟨rfl, rfl⟩

/-- Psalms 86:2 (Pym 41, 2178). -/
def v3_205 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Shin, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Bet, .Vav, .Tet, .Het],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v3_205_pair : verseCount .Hebrew v3_205 = 41 ∧ verseTotal .Hebrew v3_205 = 2178 := ⟨rfl, rfl⟩

/-- Psalms 86:3 (Pym 24, 687). -/
def v3_206 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Qof, .Resh, .Alef],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v3_206_pair : verseCount .Hebrew v3_206 = 24 ∧ verseTotal .Hebrew v3_206 = 687 := ⟨rfl, rfl⟩

/-- Psalms 86:4 (Pym 27, 1772). -/
def v3_207 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het],
    [.Nun, .Pe, .Shin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Shin, .Alef]
  ]
theorem v3_207_pair : verseCount .Hebrew v3_207 = 27 ∧ verseTotal .Hebrew v3_207 = 1772 := ⟨rfl, rfl⟩

/-- Psalms 86:5 (Pym 30, 1313). -/
def v3_208 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tet, .Vav, .Bet],
    [.Vav, .Samekh, .Lamed, .Het],
    [.Vav, .Resh, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .Resh, .Alef, .Yod, .KafFinal]
  ]
theorem v3_208_pair : verseCount .Hebrew v3_208 = 30 ∧ verseTotal .Hebrew v3_208 = 1313 := ⟨rfl, rfl⟩

/-- Psalms 86:6 (Pym 34, 2520). -/
def v3_209 : VerseOf .Hebrew := [
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Vav, .Tav, .Yod]
  ]
theorem v3_209_pair : verseCount .Hebrew v3_209 = 34 ∧ verseTotal .Hebrew v3_209 = 2520 := ⟨rfl, rfl⟩

/-- Psalms 86:7 (Pym 20, 1690). -/
def v3_210 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .Tav, .Yod],
    [.Alef, .Qof, .Resh, .Alef, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Nun, .Nun, .Yod]
  ]
theorem v3_210_pair : verseCount .Hebrew v3_210 = 20 ∧ verseTotal .Hebrew v3_210 = 1690 := ⟨rfl, rfl⟩

/-- Psalms 86:8 (Pym 27, 827). -/
def v3_211 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Ayin, .Shin, .Yod, .KafFinal]
  ]
theorem v3_211_pair : verseCount .Hebrew v3_211 = 27 ∧ verseTotal .Hebrew v3_211 = 827 := ⟨rfl, rfl⟩

/-- Psalms 86:9 (Pym 44, 2844). -/
def v3_212 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Yod, .Bet, .Vav, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Yod, .Kaf, .Bet, .Dalet, .Vav],
    [.Lamed, .Shin, .Mem, .KafFinal]
  ]
theorem v3_212_pair : verseCount .Hebrew v3_212 = 44 ∧ verseTotal .Hebrew v3_212 = 2844 := ⟨rfl, rfl⟩

/-- Psalms 86:10 (Pym 31, 1975). -/
def v3_213 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Tav, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .KafFinal]
  ]
theorem v3_213_pair : verseCount .Hebrew v3_213 = 31 ∧ verseTotal .Hebrew v3_213 = 1975 := ⟨rfl, rfl⟩

/-- Psalms 86:11 (Pym 37, 1732). -/
def v3_214 : VerseOf .Hebrew := [
    [.He, .Vav, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Alef, .He, .Lamed, .KafFinal],
    [.Bet, .Alef, .Mem, .Tav, .KafFinal],
    [.Yod, .Het, .Dalet],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v3_214_pair : verseCount .Hebrew v3_214 = 37 ∧ verseTotal .Hebrew v3_214 = 1732 := ⟨rfl, rfl⟩

/-- Psalms 86:12 (Pym 33, 812). -/
def v3_215 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Vav, .Alef, .Kaf, .Bet, .Dalet, .He],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_215_pair : verseCount .Hebrew v3_215 = 33 ∧ verseTotal .Hebrew v3_215 = 812 := ⟨rfl, rfl⟩

/-- Psalms 86:13 (Pym 32, 2446). -/
def v3_216 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .He, .Tsadi, .Lamed, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Shin, .Alef, .Vav, .Lamed],
    [.Tav, .Het, .Tav, .Yod, .He]
  ]
theorem v3_216_pair : verseCount .Hebrew v3_216 = 32 ∧ verseTotal .Hebrew v3_216 = 2446 := ⟨rfl, rfl⟩

/-- Psalms 86:14 (Pym 45, 2681). -/
def v3_217 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Qof, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Ayin, .Dalet, .Tav],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Qof, .Shin, .Vav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Vav, .KafFinal],
    [.Lamed, .Nun, .Gimel, .Dalet, .MemFinal]
  ]
theorem v3_217_pair : verseCount .Hebrew v3_217 = 45 ∧ verseTotal .Hebrew v3_217 = 2681 := ⟨rfl, rfl⟩

/-- Psalms 86:15 (Pym 36, 1961). -/
def v3_218 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Vav, .Het, .Nun, .Vav, .NunFinal],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav]
  ]
theorem v3_218_pair : verseCount .Hebrew v3_218 = 36 ∧ verseTotal .Hebrew v3_218 = 1961 := ⟨rfl, rfl⟩

/-- Psalms 86:16 (Pym 36, 1923). -/
def v3_219 : VerseOf .Hebrew := [
    [.Pe, .Nun, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Het, .Nun, .Nun, .Yod],
    [.Tav, .Nun, .He],
    [.Ayin, .Zayin, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v3_219_pair : verseCount .Hebrew v3_219 = 36 ∧ verseTotal .Hebrew v3_219 = 1923 := ⟨rfl, rfl⟩

/-- Psalms 86:17 (Pym 50, 3625). -/
def v3_220 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Vav, .Tav],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Shin, .Nun, .Alef, .Yod],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Nun, .Het, .Mem, .Tav, .Nun, .Yod]
  ]
theorem v3_220_pair : verseCount .Hebrew v3_220 = 50 ∧ verseTotal .Hebrew v3_220 = 3625 := ⟨rfl, rfl⟩

/-- Psalms 87:1 (Pym 29, 2510). -/
def v3_221 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Shin, .Yod, .Resh],
    [.Yod, .Samekh, .Vav, .Dalet, .Tav, .Vav],
    [.Bet, .He, .Resh, .Resh, .Yod],
    [.Qof, .Dalet, .Shin]
  ]
theorem v3_221_pair : verseCount .Hebrew v3_221 = 29 ∧ verseTotal .Hebrew v3_221 = 2510 := ⟨rfl, rfl⟩

/-- Psalms 87:2 (Pym 28, 1858). -/
def v3_222 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v3_222_pair : verseCount .Hebrew v3_222 = 28 ∧ verseTotal .Hebrew v3_222 = 1858 := ⟨rfl, rfl⟩

/-- Psalms 87:3 (Pym 24, 1216). -/
def v3_223 : VerseOf .Hebrew := [
    [.Nun, .Kaf, .Bet, .Dalet, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Bet, .KafFinal],
    [.Ayin, .Yod, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_223_pair : verseCount .Hebrew v3_223 = 24 ∧ verseTotal .Hebrew v3_223 = 1216 := ⟨rfl, rfl⟩

/-- Psalms 87:4 (Pym 40, 2613). -/
def v3_224 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Kaf, .Yod, .Resh],
    [.Resh, .He, .Bet],
    [.Vav, .Bet, .Bet, .Lamed],
    [.Lamed, .Yod, .Dalet, .Ayin, .Yod],
    [.He, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Ayin, .MemFinal],
    [.Kaf, .Vav, .Shin],
    [.Zayin, .He],
    [.Yod, .Lamed, .Dalet],
    [.Shin, .MemFinal]
  ]
theorem v3_224_pair : verseCount .Hebrew v3_224 = 40 ∧ verseTotal .Hebrew v3_224 = 2613 := ⟨rfl, rfl⟩

/-- Psalms 87:5 (Pym 37, 1447). -/
def v3_225 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Lamed, .Dalet],
    [.Bet, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Kaf, .Vav, .Nun, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v3_225_pair : verseCount .Hebrew v3_225 = 37 ∧ verseTotal .Hebrew v3_225 = 1447 := ⟨rfl, rfl⟩

/-- Psalms 87:6 (Pym 27, 1457). -/
def v3_226 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Bet, .Kaf, .Tav, .Vav, .Bet],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Zayin, .He],
    [.Yod, .Lamed, .Dalet],
    [.Shin, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_226_pair : verseCount .Hebrew v3_226 = 27 ∧ verseTotal .Hebrew v3_226 = 1457 := ⟨rfl, rfl⟩

/-- Psalms 87:7 (Pym 20, 946). -/
def v3_227 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .KafFinal]
  ]
theorem v3_227_pair : verseCount .Hebrew v3_227 = 20 ∧ verseTotal .Hebrew v3_227 = 946 := ⟨rfl, rfl⟩

/-- Psalms 88:1 (Pym 47, 3321). -/
def v3_228 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Tav],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .He, .Yod, .Mem, .NunFinal],
    [.He, .Alef, .Zayin, .Resh, .Het, .Yod]
  ]
theorem v3_228_pair : verseCount .Hebrew v3_228 = 47 ∧ verseTotal .Hebrew v3_228 = 3321 := ⟨rfl, rfl⟩

/-- Psalms 88:2 (Pym 31, 1748). -/
def v3_229 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Tsadi, .Ayin, .Qof, .Tav, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Nun, .Gimel, .Dalet, .KafFinal]
  ]
theorem v3_229_pair : verseCount .Hebrew v3_229 = 31 ∧ verseTotal .Hebrew v3_229 = 1748 := ⟨rfl, rfl⟩

/-- Psalms 88:3 (Pym 26, 2306). -/
def v3_230 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.He, .Tet, .He],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Lamed, .Resh, .Nun, .Tav, .Yod]
  ]
theorem v3_230_pair : verseCount .Hebrew v3_230 = 26 ∧ verseTotal .Hebrew v3_230 = 2306 := ⟨rfl, rfl⟩

/-- Psalms 88:4 (Pym 29, 2020). -/
def v3_231 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Bet, .Ayin, .He],
    [.Bet, .Resh, .Ayin, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Het, .Yod, .Yod],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Yod, .Ayin, .Vav]
  ]
theorem v3_231_pair : verseCount .Hebrew v3_231 = 29 ∧ verseTotal .Hebrew v3_231 = 2020 := ⟨rfl, rfl⟩

/-- Psalms 88:5 (Pym 31, 2080). -/
def v3_232 : VerseOf .Hebrew := [
    [.Nun, .Het, .Shin, .Bet, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Gimel, .Bet, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Lamed]
  ]
theorem v3_232_pair : verseCount .Hebrew v3_232 = 31 ∧ verseTotal .Hebrew v3_232 = 2080 := ⟨rfl, rfl⟩

/-- Psalms 88:6 (Pym 50, 3383). -/
def v3_233 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Tav, .Yod, .MemFinal],
    [.Het, .Pe, .Shin, .Yod],
    [.Kaf, .Mem, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Shin, .Kaf, .Bet, .Yod],
    [.Qof, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .He, .Mem, .He],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Nun, .Gimel, .Zayin, .Resh, .Vav]
  ]
theorem v3_233_pair : verseCount .Hebrew v3_233 = 50 ∧ verseTotal .Hebrew v3_233 = 3383 := ⟨rfl, rfl⟩

/-- Psalms 88:7 (Pym 27, 3182). -/
def v3_234 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Nun, .Yod],
    [.Bet, .Bet, .Vav, .Resh],
    [.Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.Bet, .Mem, .Het, .Shin, .Kaf, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Lamed, .Vav, .Tav]
  ]
theorem v3_234_pair : verseCount .Hebrew v3_234 = 27 ∧ verseTotal .Hebrew v3_234 = 3182 := ⟨rfl, rfl⟩

/-- Psalms 88:8 (Pym 27, 1956). -/
def v3_235 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod],
    [.Samekh, .Mem, .Kaf, .He],
    [.Het, .Mem, .Tav, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Shin, .Bet, .Resh, .Yod, .KafFinal],
    [.Ayin, .Nun, .Yod, .Tav],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_235_pair : verseCount .Hebrew v3_235 = 27 ∧ verseTotal .Hebrew v3_235 = 1956 := ⟨rfl, rfl⟩

/-- Psalms 88:9 (Pym 36, 2887). -/
def v3_236 : VerseOf .Hebrew := [
    [.He, .Resh, .Het, .Qof, .Tav],
    [.Mem, .Yod, .Dalet, .Ayin, .Yod],
    [.Mem, .Mem, .Nun, .Yod],
    [.Shin, .Tav, .Nun, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Lamed, .Mem, .Vav],
    [.Kaf, .Lamed, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tsadi, .Alef]
  ]
theorem v3_236_pair : verseCount .Hebrew v3_236 = 36 ∧ verseTotal .Hebrew v3_236 = 2887 := ⟨rfl, rfl⟩

/-- Psalms 88:10 (Pym 42, 2145). -/
def v3_237 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Dalet, .Alef, .Bet, .He],
    [.Mem, .Nun, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Shin, .Tet, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Pe, .Yod]
  ]
theorem v3_237_pair : verseCount .Hebrew v3_237 = 42 ∧ verseTotal .Hebrew v3_237 = 2145 := ⟨rfl, rfl⟩

/-- Psalms 88:11 (Pym 33, 2086). -/
def v3_238 : VerseOf .Hebrew := [
    [.He, .Lamed, .Mem, .Tav, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Pe, .Lamed, .Alef],
    [.Alef, .MemFinal],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_238_pair : verseCount .Hebrew v3_238 = 33 ∧ verseTotal .Hebrew v3_238 = 2086 := ⟨rfl, rfl⟩

/-- Psalms 88:12 (Pym 25, 1333). -/
def v3_239 : VerseOf .Hebrew := [
    [.He, .Yod, .Samekh, .Pe, .Resh],
    [.Bet, .Qof, .Bet, .Resh],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Bet, .Alef, .Bet, .Dalet, .Vav, .NunFinal]
  ]
theorem v3_239_pair : verseCount .Hebrew v3_239 = 25 ∧ verseTotal .Hebrew v3_239 = 1333 := ⟨rfl, rfl⟩

/-- Psalms 88:13 (Pym 27, 1834). -/
def v3_240 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .Dalet, .Ayin],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Pe, .Lamed, .Alef, .KafFinal],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Shin, .Yod, .He]
  ]
theorem v3_240_pair : verseCount .Hebrew v3_240 = 27 ∧ verseTotal .Hebrew v3_240 = 1834 := ⟨rfl, rfl⟩

/-- Psalms 88:14 (Pym 32, 2734). -/
def v3_241 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Vav, .Bet, .Bet, .Qof, .Resh],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Tav, .Qof, .Dalet, .Mem, .KafFinal]
  ]
theorem v3_241_pair : verseCount .Hebrew v3_241 = 32 ∧ verseTotal .Hebrew v3_241 = 2734 := ⟨rfl, rfl⟩

/-- Psalms 88:15 (Pym 28, 2376). -/
def v3_242 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Zayin, .Nun, .Het],
    [.Nun, .Pe, .Shin, .Yod],
    [.Tav, .Samekh, .Tav, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v3_242_pair : verseCount .Hebrew v3_242 = 28 ∧ verseTotal .Hebrew v3_242 = 2376 := ⟨rfl, rfl⟩

/-- Psalms 88:16 (Pym 28, 1610). -/
def v3_243 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Gimel, .Vav, .Ayin],
    [.Mem, .Nun, .Ayin, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Mem, .Yod, .KafFinal],
    [.Alef, .Pe, .Vav, .Nun, .He]
  ]
theorem v3_243_pair : verseCount .Hebrew v3_243 = 28 ∧ verseTotal .Hebrew v3_243 = 1610 := ⟨rfl, rfl⟩

/-- Psalms 88:17 (Pym 26, 2186). -/
def v3_244 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Het, .Resh, .Vav, .Nun, .Yod, .KafFinal],
    [.Bet, .Ayin, .Vav, .Tav, .Yod, .KafFinal],
    [.Tsadi, .Mem, .Tav, .Vav, .Tav, .Nun, .Yod]
  ]
theorem v3_244_pair : verseCount .Hebrew v3_244 = 26 ∧ verseTotal .Hebrew v3_244 = 2186 := ⟨rfl, rfl⟩

/-- Psalms 88:18 (Pym 26, 682). -/
def v3_245 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Vav, .Nun, .Yod],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .Yod, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Het, .Dalet]
  ]
theorem v3_245_pair : verseCount .Hebrew v3_245 = 26 ∧ verseTotal .Hebrew v3_245 = 682 := ⟨rfl, rfl⟩

/-- Psalms 88:19 (Pym 24, 1639). -/
def v3_246 : VerseOf .Hebrew := [
    [.He, .Resh, .Het, .Qof, .Tav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .He, .Bet],
    [.Vav, .Resh, .Ayin],
    [.Mem, .Yod, .Dalet, .Ayin, .Yod],
    [.Mem, .Het, .Shin, .KafFinal]
  ]
theorem v3_246_pair : verseCount .Hebrew v3_246 = 24 ∧ verseTotal .Hebrew v3_246 = 1639 := ⟨rfl, rfl⟩

/-- Psalms 89:1 (Pym 16, 1122). -/
def v3_247 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Alef, .Yod, .Tav, .NunFinal],
    [.He, .Alef, .Zayin, .Resh, .Het, .Yod]
  ]
theorem v3_247_pair : verseCount .Hebrew v3_247 = 16 ∧ verseTotal .Hebrew v3_247 = 1122 := ⟨rfl, rfl⟩

/-- Psalms 89:2 (Pym 37, 1914). -/
def v3_248 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Alef, .Vav, .Dalet, .Yod, .Ayin],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Bet, .Pe, .Yod]
  ]
theorem v3_248_pair : verseCount .Hebrew v3_248 = 37 ∧ verseTotal .Hebrew v3_248 = 1914 := ⟨rfl, rfl⟩

/-- Psalms 89:3 (Pym 34, 2390). -/
def v3_249 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet],
    [.Yod, .Bet, .Nun, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .NunFinal],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v3_249_pair : verseCount .Hebrew v3_249 = 34 ∧ verseTotal .Hebrew v3_249 = 2390 := ⟨rfl, rfl⟩

/-- Psalms 89:4 (Pym 28, 2464). -/
def v3_250 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Tav, .Yod],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Bet, .Het, .Yod, .Resh, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod]
  ]
theorem v3_250_pair : verseCount .Hebrew v3_250 = 28 ∧ verseTotal .Hebrew v3_250 = 2464 := ⟨rfl, rfl⟩

/-- Psalms 89:5 (Pym 34, 1722). -/
def v3_251 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Kaf, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Vav, .Resh],
    [.Kaf, .Samekh, .Alef, .KafFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_251_pair : verseCount .Hebrew v3_251 = 34 ∧ verseTotal .Hebrew v3_251 = 1722 := ⟨rfl, rfl⟩

/-- Psalms 89:6 (Pym 34, 1768). -/
def v3_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Dalet, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Pe, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .PeFinal],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Bet, .Qof, .He, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v3_252_pair : verseCount .Hebrew v3_252 = 34 ∧ verseTotal .Hebrew v3_252 = 1768 := ⟨rfl, rfl⟩

/-- Psalms 89:7 (Pym 34, 1106). -/
def v3_253 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Bet, .Shin, .Het, .Qof],
    [.Yod, .Ayin, .Resh, .KafFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .MemFinal]
  ]
theorem v3_253_pair : verseCount .Hebrew v3_253 = 34 ∧ verseTotal .Hebrew v3_253 = 1106 := ⟨rfl, rfl⟩

/-- Psalms 89:8 (Pym 33, 1677). -/
def v3_254 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Nun, .Ayin, .Resh, .TsadiFinal],
    [.Bet, .Samekh, .Vav, .Dalet],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Resh, .Bet, .He],
    [.Vav, .Nun, .Vav, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v3_254_pair : verseCount .Hebrew v3_254 = 33 ∧ verseTotal .Hebrew v3_254 = 1677 := ⟨rfl, rfl⟩

/-- Psalms 89:9 (Pym 40, 1883). -/
def v3_255 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Het, .Samekh, .Yod, .NunFinal],
    [.Yod, .He],
    [.Vav, .Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v3_255_pair : verseCount .Hebrew v3_255 = 40 ∧ verseTotal .Hebrew v3_255 = 1883 := ⟨rfl, rfl⟩

/-- Psalms 89:10 (Pym 31, 2763). -/
def v3_256 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Gimel, .Alef, .Vav, .Tav],
    [.He, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Alef],
    [.Gimel, .Lamed, .Yod, .Vav],
    [.Alef, .Tav, .He],
    [.Tav, .Shin, .Bet, .Het, .MemFinal]
  ]
theorem v3_256_pair : verseCount .Hebrew v3_256 = 31 ∧ verseTotal .Hebrew v3_256 = 2763 := ⟨rfl, rfl⟩

/-- Psalms 89:11 (Pym 32, 2244). -/
def v3_257 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Dalet, .Kaf, .Alef, .Tav],
    [.Kaf, .Het, .Lamed, .Lamed],
    [.Resh, .He, .Bet],
    [.Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Ayin, .Zayin, .KafFinal],
    [.Pe, .Zayin, .Resh, .Tav],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal]
  ]
theorem v3_257_pair : verseCount .Hebrew v3_257 = 32 ∧ verseTotal .Hebrew v3_257 = 2244 := ⟨rfl, rfl⟩

/-- Psalms 89:12 (Pym 29, 2296). -/
def v3_258 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .PeFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Mem, .Lamed, .Alef, .He],
    [.Alef, .Tav, .He],
    [.Yod, .Samekh, .Dalet, .Tav, .MemFinal]
  ]
theorem v3_258_pair : verseCount .Hebrew v3_258 = 29 ∧ verseTotal .Hebrew v3_258 = 2296 := ⟨rfl, rfl⟩

/-- Psalms 89:13 (Pym 36, 2987). -/
def v3_259 : VerseOf .Hebrew := [
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Yod, .NunFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Resh, .Alef, .Tav, .MemFinal],
    [.Tav, .Bet, .Vav, .Resh],
    [.Vav, .Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Yod, .Resh, .Nun, .Nun, .Vav]
  ]
theorem v3_259_pair : verseCount .Hebrew v3_259 = 36 ∧ verseTotal .Hebrew v3_259 = 2987 := ⟨rfl, rfl⟩

/-- Psalms 89:14 (Pym 28, 1946). -/
def v3_260 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Ayin, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .He],
    [.Tav, .Ayin, .Zayin],
    [.Yod, .Dalet, .KafFinal],
    [.Tav, .Resh, .Vav, .MemFinal],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v3_260_pair : verseCount .Hebrew v3_260 = 28 ∧ verseTotal .Hebrew v3_260 = 1946 := ⟨rfl, rfl⟩

/-- Psalms 89:15 (Pym 32, 1685). -/
def v3_261 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Samekh, .Alef, .KafFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Yod, .Qof, .Dalet, .Mem, .Vav],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v3_261_pair : verseCount .Hebrew v3_261 = 32 ∧ verseTotal .Hebrew v3_261 = 1685 := ⟨rfl, rfl⟩

/-- Psalms 89:16 (Pym 35, 1923). -/
def v3_262 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Vav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Lamed, .Kaf, .Vav, .NunFinal]
  ]
theorem v3_262_pair : verseCount .Hebrew v3_262 = 35 ∧ verseTotal .Hebrew v3_262 = 1923 := ⟨rfl, rfl⟩

/-- Psalms 89:17 (Pym 28, 1466). -/
def v3_263 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Yod, .Gimel, .Yod, .Lamed, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Yod, .Resh, .Vav, .Mem, .Vav]
  ]
theorem v3_263_pair : verseCount .Hebrew v3_263 = 28 ∧ verseTotal .Hebrew v3_263 = 1466 := ⟨rfl, rfl⟩

/-- Psalms 89:18 (Pym 29, 3064). -/
def v3_264 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Ayin, .Zayin, .Mem, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Resh, .Tsadi, .Nun, .KafFinal],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Nun, .Nun, .Vav]
  ]
theorem v3_264_pair : verseCount .Hebrew v3_264 = 29 ∧ verseTotal .Hebrew v3_264 = 3064 := ⟨rfl, rfl⟩

/-- Psalms 89:19 (Pym 28, 1368). -/
def v3_265 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Gimel, .Nun, .Nun, .Vav],
    [.Vav, .Lamed, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Kaf, .Nun, .Vav]
  ]
theorem v3_265_pair : verseCount .Hebrew v3_265 = 28 ∧ verseTotal .Hebrew v3_265 = 1368 := ⟨rfl, rfl⟩

/-- Psalms 89:20 (Pym 51, 3827). -/
def v3_266 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Bet, .Het, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Het, .Samekh, .Yod, .Dalet, .Yod, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Yod, .Tav, .Yod],
    [.Ayin, .Zayin, .Resh],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh],
    [.He, .Resh, .Yod, .Mem, .Vav, .Tav, .Yod],
    [.Bet, .Het, .Vav, .Resh],
    [.Mem, .Ayin, .MemFinal]
  ]
theorem v3_266_pair : verseCount .Hebrew v3_266 = 51 ∧ verseTotal .Hebrew v3_266 = 3827 := ⟨rfl, rfl⟩

/-- Psalms 89:21 (Pym 26, 2211). -/
def v3_267 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Mem, .Shin, .Het, .Tav, .Yod, .Vav]
  ]
theorem v3_267_pair : verseCount .Hebrew v3_267 = 26 ∧ verseTotal .Hebrew v3_267 = 2211 := ⟨rfl, rfl⟩

/-- Psalms 89:22 (Pym 26, 2078). -/
def v3_268 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Yod],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Alef, .PeFinal],
    [.Zayin, .Resh, .Vav, .Ayin, .Yod],
    [.Tav, .Alef, .Mem, .Tsadi, .Nun, .Vav]
  ]
theorem v3_268_pair : verseCount .Hebrew v3_268 = 26 ∧ verseTotal .Hebrew v3_268 = 2078 := ⟨rfl, rfl⟩

/-- Psalms 89:23 (Pym 25, 755). -/
def v3_269 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Alef, .Vav, .Yod, .Bet],
    [.Bet, .Vav],
    [.Vav, .Bet, .NunFinal],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .Nun, .Vav]
  ]
theorem v3_269_pair : verseCount .Hebrew v3_269 = 25 ∧ verseTotal .Hebrew v3_269 = 755 := ⟨rfl, rfl⟩

/-- Psalms 89:24 (Pym 26, 1837). -/
def v3_270 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Vav, .Tav, .Yod],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Tsadi, .Resh, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Yod, .Vav],
    [.Alef, .Gimel, .Vav, .PeFinal]
  ]
theorem v3_270_pair : verseCount .Hebrew v3_270 = 26 ∧ verseTotal .Hebrew v3_270 = 1837 := ⟨rfl, rfl⟩

/-- Psalms 89:25 (Pym 28, 2077). -/
def v3_271 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Vav, .Nun, .Tav, .Yod],
    [.Vav, .Het, .Samekh, .Dalet, .Yod],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Bet, .Shin, .Mem, .Yod],
    [.Tav, .Resh, .Vav, .MemFinal],
    [.Qof, .Resh, .Nun, .Vav]
  ]
theorem v3_271_pair : verseCount .Hebrew v3_271 = 28 ∧ verseTotal .Hebrew v3_271 = 2077 := ⟨rfl, rfl⟩

/-- Psalms 89:26 (Pym 23, 1613). -/
def v3_272 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Bet, .Yod, .MemFinal],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Bet, .Nun, .He, .Resh, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v3_272_pair : verseCount .Hebrew v3_272 = 23 ∧ verseTotal .Hebrew v3_272 = 1613 := ⟨rfl, rfl⟩

/-- Psalms 89:27 (Pym 28, 1941). -/
def v3_273 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .Qof, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Yod]
  ]
theorem v3_273_pair : verseCount .Hebrew v3_273 = 28 ∧ verseTotal .Hebrew v3_273 = 1941 := ⟨rfl, rfl⟩

/-- Psalms 89:28 (Pym 27, 1419). -/
def v3_274 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Tav, .Nun, .He, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v3_274_pair : verseCount .Hebrew v3_274 = 27 ∧ verseTotal .Hebrew v3_274 = 1419 := ⟨rfl, rfl⟩

/-- Psalms 89:29 (Pym 29, 2046). -/
def v3_275 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Shin, .Mem, .Vav, .Resh],
    [.Lamed, .Vav],
    [.Het, .Samekh, .Dalet, .Yod],
    [.Vav, .Bet, .Resh, .Yod, .Tav, .Yod],
    [.Nun, .Alef, .Mem, .Nun, .Tav],
    [.Lamed, .Vav]
  ]
theorem v3_275_pair : verseCount .Hebrew v3_275 = 29 ∧ verseTotal .Hebrew v3_275 = 2046 := ⟨rfl, rfl⟩

/-- Psalms 89:30 (Pym 25, 1706). -/
def v3_276 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Lamed, .Ayin, .Dalet],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Kaf, .Samekh, .Alef, .Vav],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v3_276_pair : verseCount .Hebrew v3_276 = 25 ∧ verseTotal .Hebrew v3_276 = 1706 := ⟨rfl, rfl⟩

/-- Psalms 89:31 (Pym 30, 1814). -/
def v3_277 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Vav, .Bet, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Kaf, .Vav, .NunFinal]
  ]
theorem v3_277_pair : verseCount .Hebrew v3_277 = 30 ∧ verseTotal .Hebrew v3_277 = 1814 := ⟨rfl, rfl⟩

/-- Psalms 89:32 (Pym 24, 1782). -/
def v3_278 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Qof, .Tav, .Yod],
    [.Yod, .Het, .Lamed, .Lamed, .Vav],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Resh, .Vav]
  ]
theorem v3_278_pair : verseCount .Hebrew v3_278 = 24 ∧ verseTotal .Hebrew v3_278 = 1782 := ⟨rfl, rfl⟩

/-- Psalms 89:33 (Pym 25, 1750). -/
def v3_279 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Bet, .Shin, .Bet, .Tet],
    [.Pe, .Shin, .Ayin, .MemFinal],
    [.Vav, .Bet, .Nun, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Vav, .Nun, .MemFinal]
  ]
theorem v3_279_pair : verseCount .Hebrew v3_279 = 25 ∧ verseTotal .Hebrew v3_279 = 1750 := ⟨rfl, rfl⟩

/-- Psalms 89:34 (Pym 29, 1713). -/
def v3_280 : VerseOf .Hebrew := [
    [.Vav, .Het, .Samekh, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Yod, .Resh],
    [.Mem, .Ayin, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Qof, .Resh],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .Tav, .Yod]
  ]
theorem v3_280_pair : verseCount .Hebrew v3_280 = 29 ∧ verseTotal .Hebrew v3_280 = 1713 := ⟨rfl, rfl⟩

/-- Psalms 89:35 (Pym 26, 2042). -/
def v3_281 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Het, .Lamed, .Lamed],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Vav, .Mem, .Vav, .Tsadi, .Alef],
    [.Shin, .Pe, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Nun, .He]
  ]
theorem v3_281_pair : verseCount .Hebrew v3_281 = 26 ∧ verseTotal .Hebrew v3_281 = 2042 := ⟨rfl, rfl⟩

/-- Psalms 89:36 (Pym 24, 1772). -/
def v3_282 : VerseOf .Hebrew := [
    [.Alef, .Het, .Tav],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Bet, .Qof, .Dalet, .Shin, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Kaf, .Zayin, .Bet]
  ]
theorem v3_282_pair : verseCount .Hebrew v3_282 = 24 ∧ verseTotal .Hebrew v3_282 = 1772 := ⟨rfl, rfl⟩

/-- Psalms 89:37 (Pym 26, 1309). -/
def v3_283 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Kaf, .Samekh, .Alef, .Vav],
    [.Kaf, .Shin, .Mem, .Shin],
    [.Nun, .Gimel, .Dalet, .Yod]
  ]
theorem v3_283_pair : verseCount .Hebrew v3_283 = 26 ∧ verseTotal .Hebrew v3_283 = 1309 := ⟨rfl, rfl⟩

/-- Psalms 89:38 (Pym 26, 1196). -/
def v3_284 : VerseOf .Hebrew := [
    [.Kaf, .Yod, .Resh, .Het],
    [.Yod, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Shin, .Het, .Qof],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_284_pair : verseCount .Hebrew v3_284 = 26 ∧ verseTotal .Hebrew v3_284 = 1196 := ⟨rfl, rfl⟩

/-- Psalms 89:39 (Pym 26, 2949). -/
def v3_285 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Zayin, .Nun, .Het, .Tav],
    [.Vav, .Tav, .Mem, .Alef, .Samekh],
    [.He, .Tav, .Ayin, .Bet, .Resh, .Tav],
    [.Ayin, .MemFinal],
    [.Mem, .Shin, .Yod, .Het, .KafFinal]
  ]
theorem v3_285_pair : verseCount .Hebrew v3_285 = 26 ∧ verseTotal .Hebrew v3_285 = 2949 := ⟨rfl, rfl⟩

/-- Psalms 89:40 (Pym 25, 2416). -/
def v3_286 : VerseOf .Hebrew := [
    [.Nun, .Alef, .Resh, .Tav, .He],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Het, .Lamed, .Lamed, .Tav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Zayin, .Resh, .Vav]
  ]
theorem v3_286_pair : verseCount .Hebrew v3_286 = 25 ∧ verseTotal .Hebrew v3_286 = 2416 := ⟨rfl, rfl⟩

/-- Psalms 89:41 (Pym 25, 2984). -/
def v3_287 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Tsadi, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Dalet, .Resh, .Tav, .Yod, .Vav],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .Vav],
    [.Mem, .Het, .Tav, .He]
  ]
theorem v3_287_pair : verseCount .Hebrew v3_287 = 25 ∧ verseTotal .Hebrew v3_287 = 2984 := ⟨rfl, rfl⟩

/-- Psalms 89:42 (Pym 26, 1656). -/
def v3_288 : VerseOf .Hebrew := [
    [.Shin, .Samekh, .He, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Yod, .He],
    [.Het, .Resh, .Pe, .He],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod, .Vav]
  ]
theorem v3_288_pair : verseCount .Hebrew v3_288 = 26 ∧ verseTotal .Hebrew v3_288 = 1656 := ⟨rfl, rfl⟩

/-- Psalms 89:43 (Pym 27, 1915). -/
def v3_289 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Tsadi, .Resh, .Yod, .Vav],
    [.He, .Shin, .Mem, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v3_289_pair : verseCount .Hebrew v3_289 = 27 ∧ verseTotal .Hebrew v3_289 = 1915 := ⟨rfl, rfl⟩

/-- Psalms 89:44 (Pym 28, 2028). -/
def v3_290 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Tav, .Shin, .Yod, .Bet],
    [.Tsadi, .Vav, .Resh],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Qof, .Yod, .Mem, .Tav, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v3_290_pair : verseCount .Hebrew v3_290 = 28 ∧ verseTotal .Hebrew v3_290 = 2028 := ⟨rfl, rfl⟩

/-- Psalms 89:45 (Pym 23, 2029). -/
def v3_291 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Tav],
    [.Mem, .Tet, .He, .Resh, .Vav],
    [.Vav, .Kaf, .Samekh, .Alef, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Gimel, .Resh, .Tav, .He]
  ]
theorem v3_291_pair : verseCount .Hebrew v3_291 = 23 ∧ verseTotal .Hebrew v3_291 = 2029 := ⟨rfl, rfl⟩

/-- Psalms 89:46 (Pym 30, 2035). -/
def v3_292 : VerseOf .Hebrew := [
    [.He, .Qof, .Tsadi, .Resh, .Tav],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Lamed, .Vav, .Mem, .Yod, .Vav],
    [.He, .Ayin, .Tet, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Vav, .Shin, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_292_pair : verseCount .Hebrew v3_292 = 30 ∧ verseTotal .Hebrew v3_292 = 2035 := ⟨rfl, rfl⟩

/-- Psalms 89:47 (Pym 29, 2890). -/
def v3_293 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Samekh, .Tav, .Resh],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Tav, .Bet, .Ayin, .Resh],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Shin],
    [.Het, .Mem, .Tav, .KafFinal]
  ]
theorem v3_293_pair : verseCount .Hebrew v3_293 = 29 ∧ verseTotal .Hebrew v3_293 = 2890 := ⟨rfl, rfl⟩

/-- Psalms 89:48 (Pym 30, 1587). -/
def v3_294 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .He],
    [.Het, .Lamed, .Dalet],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Shin, .Vav, .Alef],
    [.Bet, .Resh, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v3_294_pair : verseCount .Hebrew v3_294 = 30 ∧ verseTotal .Hebrew v3_294 = 1587 := ⟨rfl, rfl⟩

/-- Psalms 89:49 (Pym 37, 1998). -/
def v3_295 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Yod, .Het, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Samekh, .Lamed, .He]
  ]
theorem v3_295_pair : verseCount .Hebrew v3_295 = 37 ∧ verseTotal .Hebrew v3_295 = 1998 := ⟨rfl, rfl⟩

/-- Psalms 89:50 (Pym 35, 2174). -/
def v3_296 : VerseOf .Hebrew := [
    [.Alef, .Yod, .He],
    [.Het, .Samekh, .Dalet, .Yod, .KafFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal]
  ]
theorem v3_296_pair : verseCount .Hebrew v3_296 = 35 ∧ verseTotal .Hebrew v3_296 = 2174 := ⟨rfl, rfl⟩

/-- Psalms 89:51 (Pym 35, 2389). -/
def v3_297 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Het, .Resh, .Pe, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Shin, .Alef, .Tav, .Yod],
    [.Bet, .Het, .Yod, .Qof, .Yod],
    [.Kaf, .Lamed],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v3_297_pair : verseCount .Hebrew v3_297 = 35 ∧ verseTotal .Hebrew v3_297 = 2389 := ⟨rfl, rfl⟩

/-- Psalms 89:52 (Pym 34, 2621). -/
def v3_298 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Het, .Resh, .Pe, .Vav],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Resh, .Pe, .Vav],
    [.Ayin, .Qof, .Bet, .Vav, .Tav],
    [.Mem, .Shin, .Yod, .Het, .KafFinal]
  ]
theorem v3_298_pair : verseCount .Hebrew v3_298 = 34 ∧ verseTotal .Hebrew v3_298 = 2621 := ⟨rfl, rfl⟩

/-- Psalms 89:53 (Pym 20, 618). -/
def v3_299 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Mem, .NunFinal],
    [.Vav, .Alef, .Mem, .NunFinal]
  ]
theorem v3_299_pair : verseCount .Hebrew v3_299 = 20 ∧ verseTotal .Hebrew v3_299 = 618 := ⟨rfl, rfl⟩

/-- Psalms 90:1 (Pym 41, 2856). -/
def v3_300 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed, .He],
    [.Lamed, .Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav, .He],
    [.He, .Yod, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v3_300_pair : verseCount .Hebrew v3_300 = 41 ∧ verseTotal .Hebrew v3_300 = 2856 := ⟨rfl, rfl⟩

/-- Psalms 90:2 (Pym 42, 2614). -/
def v3_301 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Vav, .Tav, .Het, .Vav, .Lamed, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Bet, .Lamed],
    [.Vav, .Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed]
  ]
theorem v3_301_pair : verseCount .Hebrew v3_301 = 42 ∧ verseTotal .Hebrew v3_301 = 2614 := ⟨rfl, rfl⟩

/-- Psalms 90:3 (Pym 27, 2226). -/
def v3_302 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Bet],
    [.Alef, .Nun, .Vav, .Shin],
    [.Ayin, .Dalet],
    [.Dalet, .Kaf, .Alef],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v3_302_pair : verseCount .Hebrew v3_302 = 27 ∧ verseTotal .Hebrew v3_302 = 2226 := ⟨rfl, rfl⟩

/-- Psalms 90:4 (Pym 42, 2203). -/
def v3_303 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed, .PeFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Vav, .Alef, .Shin, .Mem, .Vav, .Resh, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v3_303_pair : verseCount .Hebrew v3_303 = 42 ∧ verseTotal .Hebrew v3_303 = 2203 := ⟨rfl, rfl⟩

/-- Psalms 90:5 (Pym 25, 1833). -/
def v3_304 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Mem, .Tav, .MemFinal],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Kaf, .Het, .Tsadi, .Yod, .Resh],
    [.Yod, .Het, .Lamed, .PeFinal]
  ]
theorem v3_304_pair : verseCount .Hebrew v3_304 = 25 ∧ verseTotal .Hebrew v3_304 = 1833 := ⟨rfl, rfl⟩

/-- Psalms 90:6 (Pym 25, 1364). -/
def v3_305 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Qof, .Resh],
    [.Yod, .Tsadi, .Yod, .TsadiFinal],
    [.Vav, .Het, .Lamed, .PeFinal],
    [.Lamed, .Ayin, .Resh, .Bet],
    [.Yod, .Mem, .Vav, .Lamed, .Lamed],
    [.Vav, .Yod, .Bet, .Shin]
  ]
theorem v3_305_pair : verseCount .Hebrew v3_305 = 25 ∧ verseTotal .Hebrew v3_305 = 1364 := ⟨rfl, rfl⟩

/-- Psalms 90:7 (Pym 23, 868). -/
def v3_306 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Alef, .Pe, .KafFinal],
    [.Vav, .Bet, .Het, .Mem, .Tav, .KafFinal],
    [.Nun, .Bet, .He, .Lamed, .Nun, .Vav]
  ]
theorem v3_306_pair : verseCount .Hebrew v3_306 = 23 ∧ verseTotal .Hebrew v3_306 = 868 := ⟨rfl, rfl⟩

/-- Psalms 90:8 (Pym 28, 2032). -/
def v3_307 : VerseOf .Hebrew := [
    [.Shin, .Tav],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Nun, .Gimel, .Dalet, .KafFinal],
    [.Ayin, .Lamed, .Mem, .Nun, .Vav],
    [.Lamed, .Mem, .Alef, .Vav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v3_307_pair : verseCount .Hebrew v3_307 = 28 ∧ verseTotal .Hebrew v3_307 = 2032 := ⟨rfl, rfl⟩

/-- Psalms 90:9 (Pym 34, 1637). -/
def v3_308 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Pe, .Nun, .Vav],
    [.Bet, .Ayin, .Bet, .Resh, .Tav, .KafFinal],
    [.Kaf, .Lamed, .Yod, .Nun, .Vav],
    [.Shin, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Mem, .Vav],
    [.He, .Gimel, .He]
  ]
theorem v3_308_pair : verseCount .Hebrew v3_308 = 34 ∧ verseTotal .Hebrew v3_308 = 1637 := ⟨rfl, rfl⟩

/-- Psalms 90:10 (Pym 63, 4192). -/
def v3_309 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .He, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Tav],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Resh, .He, .Bet, .MemFinal],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Alef, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Gimel, .Zayin],
    [.Het, .Yod, .Shin],
    [.Vav, .Nun, .Ayin, .Pe, .He]
  ]
theorem v3_309_pair : verseCount .Hebrew v3_309 = 63 ∧ verseTotal .Hebrew v3_309 = 4192 := ⟨rfl, rfl⟩

/-- Psalms 90:11 (Pym 23, 1667). -/
def v3_310 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Ayin, .Zayin],
    [.Alef, .Pe, .KafFinal],
    [.Vav, .Kaf, .Yod, .Resh, .Alef, .Tav, .KafFinal],
    [.Ayin, .Bet, .Resh, .Tav, .KafFinal]
  ]
theorem v3_310_pair : verseCount .Hebrew v3_310 = 23 ∧ verseTotal .Hebrew v3_310 = 1667 := ⟨rfl, rfl⟩

/-- Psalms 90:12 (Pym 27, 963). -/
def v3_311 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.He, .Vav, .Dalet, .Ayin],
    [.Vav, .Nun, .Bet, .Alef],
    [.Lamed, .Bet, .Bet],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v3_311_pair : verseCount .Hebrew v3_311 = 27 ∧ verseTotal .Hebrew v3_311 = 963 := ⟨rfl, rfl⟩

/-- Psalms 90:13 (Pym 25, 1178). -/
def v3_312 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Vav, .He, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal]
  ]
theorem v3_312_pair : verseCount .Hebrew v3_312 = 25 ∧ verseTotal .Hebrew v3_312 = 1178 := ⟨rfl, rfl⟩

/-- Psalms 90:14 (Pym 33, 1762). -/
def v3_313 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Nun, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Nun, .Resh, .Nun, .Nun, .He],
    [.Vav, .Nun, .Shin, .Mem, .Het, .He],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v3_313_pair : verseCount .Hebrew v3_313 = 33 ∧ verseTotal .Hebrew v3_313 = 1762 := ⟨rfl, rfl⟩

/-- Psalms 90:15 (Pym 28, 2764). -/
def v3_314 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het, .Nun, .Vav],
    [.Kaf, .Yod, .Mem, .Vav, .Tav],
    [.Ayin, .Nun, .Yod, .Tav, .Nun, .Vav],
    [.Shin, .Nun, .Vav, .Tav],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Resh, .Ayin, .He]
  ]
theorem v3_314_pair : verseCount .Hebrew v3_314 = 28 ∧ verseTotal .Hebrew v3_314 = 2764 := ⟨rfl, rfl⟩

/-- Psalms 90:16 (Pym 27, 995). -/
def v3_315 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Pe, .Ayin, .Lamed, .KafFinal],
    [.Vav, .He, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v3_315_pair : verseCount .Hebrew v3_315 = 27 ∧ verseTotal .Hebrew v3_315 = 995 := ⟨rfl, rfl⟩

/-- Psalms 90:17 (Pym 58, 1960). -/
def v3_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Nun, .Vav],
    [.Kaf, .Vav, .Nun, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Nun, .Vav],
    [.Kaf, .Vav, .Nun, .Nun, .He, .Vav]
  ]
theorem v3_316_pair : verseCount .Hebrew v3_316 = 58 ∧ verseTotal .Hebrew v3_316 = 1960 := ⟨rfl, rfl⟩

/-- Psalms 91:1 (Pym 24, 2122). -/
def v3_317 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Bet, .Tsadi, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Tav, .Lamed, .Vav, .Nun, .NunFinal]
  ]
theorem v3_317_pair : verseCount .Hebrew v3_317 = 24 ∧ verseTotal .Hebrew v3_317 = 2122 := ⟨rfl, rfl⟩

/-- Psalms 91:2 (Pym 29, 1045). -/
def v3_318 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Het, .Samekh, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Dalet, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tet, .Het],
    [.Bet, .Vav]
  ]
theorem v3_318_pair : verseCount .Hebrew v3_318 = 29 ∧ verseTotal .Hebrew v3_318 = 1045 := ⟨rfl, rfl⟩

/-- Psalms 91:3 (Pym 25, 1409). -/
def v3_319 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Mem, .Pe, .Het],
    [.Yod, .Qof, .Vav, .Shin],
    [.Mem, .Dalet, .Bet, .Resh],
    [.He, .Vav, .Vav, .Tav]
  ]
theorem v3_319_pair : verseCount .Hebrew v3_319 = 25 ∧ verseTotal .Hebrew v3_319 = 1409 := ⟨rfl, rfl⟩

/-- Psalms 91:4 (Pym 36, 3075). -/
def v3_320 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Bet, .Resh, .Tav, .Vav],
    [.Yod, .Samekh, .KafFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .Vav],
    [.Tav, .Het, .Samekh, .He],
    [.Tsadi, .Nun, .He],
    [.Vav, .Samekh, .Het, .Resh, .He],
    [.Alef, .Mem, .Tav, .Vav]
  ]
theorem v3_320_pair : verseCount .Hebrew v3_320 = 36 ∧ verseTotal .Hebrew v3_320 = 3075 := ⟨rfl, rfl⟩

/-- Psalms 91:5 (Pym 25, 1249). -/
def v3_321 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Pe, .Het, .Dalet],
    [.Lamed, .Yod, .Lamed, .He],
    [.Mem, .Het, .TsadiFinal],
    [.Yod, .Ayin, .Vav, .PeFinal],
    [.Yod, .Vav, .Mem, .MemFinal]
  ]
theorem v3_321_pair : verseCount .Hebrew v3_321 = 25 ∧ verseTotal .Hebrew v3_321 = 1249 := ⟨rfl, rfl⟩

/-- Psalms 91:6 (Pym 25, 1240). -/
def v3_322 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Pe, .Lamed],
    [.Yod, .He, .Lamed, .KafFinal],
    [.Mem, .Qof, .Tet, .Bet],
    [.Yod, .Shin, .Vav, .Dalet],
    [.Tsadi, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v3_322_pair : verseCount .Hebrew v3_322 = 25 ∧ verseTotal .Hebrew v3_322 = 1240 := ⟨rfl, rfl⟩

/-- Psalms 91:7 (Pym 30, 1175). -/
def v3_323 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Lamed],
    [.Mem, .Tsadi, .Dalet, .KafFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Resh, .Bet, .Bet, .He],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Shin]
  ]
theorem v3_323_pair : verseCount .Hebrew v3_323 = 30 ∧ verseTotal .Hebrew v3_323 = 1175 := ⟨rfl, rfl⟩

/-- Psalms 91:8 (Pym 26, 2885). -/
def v3_324 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Tav, .Bet, .Yod, .Tet],
    [.Vav, .Shin, .Lamed, .Mem, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v3_324_pair : verseCount .Hebrew v3_324 = 26 ∧ verseTotal .Hebrew v3_324 = 2885 := ⟨rfl, rfl⟩

/-- Psalms 91:9 (Pym 26, 1672). -/
def v3_325 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Samekh, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Shin, .Mem, .Tav],
    [.Mem, .Ayin, .Vav, .Nun, .KafFinal]
  ]
theorem v3_325_pair : verseCount .Hebrew v3_325 = 26 ∧ verseTotal .Hebrew v3_325 = 1672 := ⟨rfl, rfl⟩

/-- Psalms 91:10 (Pym 28, 1353). -/
def v3_326 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Nun, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Nun, .Gimel, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet],
    [.Bet, .Alef, .He, .Lamed, .KafFinal]
  ]
theorem v3_326_pair : verseCount .Hebrew v3_326 = 28 ∧ verseTotal .Hebrew v3_326 = 1353 := ⟨rfl, rfl⟩

/-- Psalms 91:11 (Pym 27, 1194). -/
def v3_327 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.Yod, .Tsadi, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal]
  ]
theorem v3_327_pair : verseCount .Hebrew v3_327 = 27 ∧ verseTotal .Hebrew v3_327 = 1194 := ⟨rfl, rfl⟩

/-- Psalms 91:12 (Pym 25, 1558). -/
def v3_328 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav, .Nun, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Gimel, .PeFinal],
    [.Bet, .Alef, .Bet, .NunFinal],
    [.Resh, .Gimel, .Lamed, .KafFinal]
  ]
theorem v3_328_pair : verseCount .Hebrew v3_328 = 25 ∧ verseTotal .Hebrew v3_328 = 1558 := ⟨rfl, rfl⟩

/-- Psalms 91:13 (Pym 26, 3124). -/
def v3_329 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Shin, .Het, .Lamed],
    [.Vav, .Pe, .Tav, .NunFinal],
    [.Tav, .Dalet, .Resh, .KafFinal],
    [.Tav, .Resh, .Mem, .Samekh],
    [.Kaf, .Pe, .Yod, .Resh],
    [.Vav, .Tav, .Nun, .Yod, .NunFinal]
  ]
theorem v3_329_pair : verseCount .Hebrew v3_329 = 26 ∧ verseTotal .Hebrew v3_329 = 3124 := ⟨rfl, rfl⟩

/-- Psalms 91:14 (Pym 28, 1368). -/
def v3_330 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Yod],
    [.Het, .Shin, .Qof],
    [.Vav, .Alef, .Pe, .Lamed, .Tet, .He, .Vav],
    [.Alef, .Shin, .Gimel, .Bet, .He, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Shin, .Mem, .Yod]
  ]
theorem v3_330_pair : verseCount .Hebrew v3_330 = 28 ∧ verseTotal .Hebrew v3_330 = 1368 := ⟨rfl, rfl⟩

/-- Psalms 91:15 (Pym 36, 1187). -/
def v3_331 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Resh, .Alef, .Nun, .Yod],
    [.Vav, .Alef, .Ayin, .Nun, .He, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Tsadi, .Resh, .He],
    [.Alef, .Het, .Lamed, .Tsadi, .He, .Vav],
    [.Vav, .Alef, .Kaf, .Bet, .Dalet, .He, .Vav]
  ]
theorem v3_331_pair : verseCount .Hebrew v3_331 = 36 ∧ verseTotal .Hebrew v3_331 = 1187 := ⟨rfl, rfl⟩

/-- Psalms 91:16 (Pym 27, 1732). -/
def v3_332 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Bet, .Yod, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Resh, .Alef, .He, .Vav],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .Yod]
  ]
theorem v3_332_pair : verseCount .Hebrew v3_332 = 27 ∧ verseTotal .Hebrew v3_332 = 1732 := ⟨rfl, rfl⟩

/-- Psalms 92:1 (Pym 16, 1596). -/
def v3_333 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Shin, .Yod, .Resh],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav]
  ]
theorem v3_333_pair : verseCount .Hebrew v3_333 = 16 ∧ verseTotal .Hebrew v3_333 = 1596 := ⟨rfl, rfl⟩

/-- Psalms 92:2 (Pym 27, 1357). -/
def v3_334 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Zayin, .Mem, .Resh],
    [.Lamed, .Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v3_334_pair : verseCount .Hebrew v3_334 = 27 ∧ verseTotal .Hebrew v3_334 = 1357 := ⟨rfl, rfl⟩

/-- Psalms 92:3 (Pym 26, 1449). -/
def v3_335 : VerseOf .Hebrew := [
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Bet, .Bet, .Qof, .Resh],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .Vav, .Tav]
  ]
theorem v3_335_pair : verseCount .Hebrew v3_335 = 26 ∧ verseTotal .Hebrew v3_335 = 1449 := ⟨rfl, rfl⟩

/-- Psalms 92:4 (Pym 27, 1346). -/
def v3_336 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Shin, .Vav, .Resh],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Nun, .Bet, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.He, .Gimel, .Yod, .Vav, .NunFinal],
    [.Bet, .Kaf, .Nun, .Vav, .Resh]
  ]
theorem v3_336_pair : verseCount .Hebrew v3_336 = 27 ∧ verseTotal .Hebrew v3_336 = 1346 := ⟨rfl, rfl⟩

/-- Psalms 92:5 (Pym 30, 1833). -/
def v3_337 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Het, .Tav, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Ayin, .Lamed, .KafFinal],
    [.Bet, .Mem, .Ayin, .Shin, .Yod],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Alef, .Resh, .Nun, .NunFinal]
  ]
theorem v3_337_pair : verseCount .Hebrew v3_337 = 30 ∧ verseTotal .Hebrew v3_337 = 1833 := ⟨rfl, rfl⟩

/-- Psalms 92:6 (Pym 29, 1595). -/
def v3_338 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Mem, .Qof, .Vav],
    [.Mem, .Het, .Shin, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v3_338_pair : verseCount .Hebrew v3_338 = 29 ∧ verseTotal .Hebrew v3_338 = 1595 := ⟨rfl, rfl⟩

/-- Psalms 92:7 (Pym 27, 1736). -/
def v3_339 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Zayin, .Alef, .Tav]
  ]
theorem v3_339_pair : verseCount .Hebrew v3_339 = 27 ∧ verseTotal .Hebrew v3_339 = 1736 := ⟨rfl, rfl⟩

/-- Psalms 92:8 (Pym 41, 2434). -/
def v3_340 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Resh, .Het],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Ayin, .Shin, .Bet],
    [.Vav, .Yod, .Tsadi, .Yod, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Lamed, .He, .Shin, .Mem, .Dalet, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet]
  ]
theorem v3_340_pair : verseCount .Hebrew v3_340 = 41 ∧ verseTotal .Hebrew v3_340 = 2434 := ⟨rfl, rfl⟩

/-- Psalms 92:9 (Pym 16, 894). -/
def v3_341 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_341_pair : verseCount .Hebrew v3_341 = 16 ∧ verseTotal .Hebrew v3_341 = 894 := ⟨rfl, rfl⟩

/-- Psalms 92:10 (Pym 44, 1312). -/
def v3_342 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Yod, .Tav, .Pe, .Resh, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v3_342_pair : verseCount .Hebrew v3_342 = 44 ∧ verseTotal .Hebrew v3_342 = 1312 := ⟨rfl, rfl⟩

/-- Psalms 92:11 (Pym 25, 2481). -/
def v3_343 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .MemFinal],
    [.Kaf, .Resh, .Alef, .Yod, .MemFinal],
    [.Qof, .Resh, .Nun, .Yod],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Resh, .Ayin, .Nun, .NunFinal]
  ]
theorem v3_343_pair : verseCount .Hebrew v3_343 = 25 ∧ verseTotal .Hebrew v3_343 = 2481 := ⟨rfl, rfl⟩

/-- Psalms 92:12 (Pym 36, 2670). -/
def v3_344 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Tet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Shin, .Vav, .Resh, .Yod],
    [.Bet, .Qof, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Tav, .Shin, .Mem, .Ayin, .Nun, .He],
    [.Alef, .Zayin, .Nun, .Yod]
  ]
theorem v3_344_pair : verseCount .Hebrew v3_344 = 36 ∧ verseTotal .Hebrew v3_344 = 2670 := ⟨rfl, rfl⟩

/-- Psalms 92:13 (Pym 26, 1848). -/
def v3_345 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Kaf, .Tav, .Mem, .Resh],
    [.Yod, .Pe, .Resh, .Het],
    [.Kaf, .Alef, .Resh, .Zayin],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Yod, .Shin, .Gimel, .He]
  ]
theorem v3_345_pair : verseCount .Hebrew v3_345 = 26 ∧ verseTotal .Hebrew v3_345 = 1848 := ⟨rfl, rfl⟩

/-- Psalms 92:14 (Pym 32, 2348). -/
def v3_346 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Vav, .Lamed, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Pe, .Resh, .Yod, .Het, .Vav]
  ]
theorem v3_346_pair : verseCount .Hebrew v3_346 = 32 ∧ verseTotal .Hebrew v3_346 = 2348 := ⟨rfl, rfl⟩

/-- Psalms 92:15 (Pym 30, 1384). -/
def v3_347 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Nun, .Vav, .Bet, .Vav, .NunFinal],
    [.Bet, .Shin, .Yod, .Bet, .He],
    [.Dalet, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Resh, .Ayin, .Nun, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v3_347_pair : verseCount .Hebrew v3_347 = 30 ∧ verseTotal .Hebrew v3_347 = 1384 := ⟨rfl, rfl⟩

/-- Psalms 92:16 (Pym 27, 1474). -/
def v3_348 : VerseOf .Hebrew := [
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .Tav, .He],
    [.Bet, .Vav]
  ]
theorem v3_348_pair : verseCount .Hebrew v3_348 = 27 ∧ verseTotal .Hebrew v3_348 = 1474 := ⟨rfl, rfl⟩

/-- Psalms 93:1 (Pym 43, 3382). -/
def v3_349 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Shin],
    [.Lamed, .Bet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin],
    [.He, .Tav, .Alef, .Zayin, .Resh],
    [.Alef, .PeFinal],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Lamed],
    [.Tav, .Mem, .Vav, .Tet]
  ]
theorem v3_349_pair : verseCount .Hebrew v3_349 = 43 ∧ verseTotal .Hebrew v3_349 = 3382 := ⟨rfl, rfl⟩

/-- Psalms 93:2 (Pym 19, 867). -/
def v3_350 : VerseOf .Hebrew := [
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Samekh, .Alef, .KafFinal],
    [.Mem, .Alef, .Zayin],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Tav, .He]
  ]
theorem v3_350_pair : verseCount .Hebrew v3_350 = 19 ∧ verseTotal .Hebrew v3_350 = 867 := ⟨rfl, rfl⟩

/-- Psalms 93:3 (Pym 39, 3290). -/
def v3_351 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Alef, .Vav],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Shin, .Alef, .Vav],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Dalet, .Kaf, .Yod, .MemFinal]
  ]
theorem v3_351_pair : verseCount .Hebrew v3_351 = 39 ∧ verseTotal .Hebrew v3_351 = 3290 := ⟨rfl, rfl⟩

/-- Psalms 93:4 (Pym 38, 2314). -/
def v3_352 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Lamed, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Dalet, .Yod, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Bet, .Resh, .Yod],
    [.Yod, .MemFinal],
    [.Alef, .Dalet, .Yod, .Resh],
    [.Bet, .Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_352_pair : verseCount .Hebrew v3_352 = 38 ∧ verseTotal .Hebrew v3_352 = 2314 := ⟨rfl, rfl⟩

/-- Psalms 93:5 (Pym 37, 2001). -/
def v3_353 : VerseOf .Hebrew := [
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Nun, .Alef, .Mem, .Nun, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Nun, .Alef, .Vav, .He],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v3_353_pair : verseCount .Hebrew v3_353 = 37 ∧ verseTotal .Hebrew v3_353 = 2001 := ⟨rfl, rfl⟩

/-- Psalms 94:1 (Pym 23, 1451). -/
def v3_354 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Nun, .Qof, .Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Nun, .Qof, .Mem, .Vav, .Tav],
    [.He, .Vav, .Pe, .Yod, .Ayin]
  ]
theorem v3_354_pair : verseCount .Hebrew v3_354 = 23 ∧ verseTotal .Hebrew v3_354 = 1451 := ⟨rfl, rfl⟩

/-- Psalms 94:2 (Pym 24, 1581). -/
def v3_355 : VerseOf .Hebrew := [
    [.He, .Nun, .Shin, .Alef],
    [.Shin, .Pe, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Shin, .Bet],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Gimel, .Alef, .Yod, .MemFinal]
  ]
theorem v3_355_pair : verseCount .Hebrew v3_355 = 24 ∧ verseTotal .Hebrew v3_355 = 1581 := ⟨rfl, rfl⟩

/-- Psalms 94:3 (Pym 29, 2437). -/
def v3_356 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Zayin, .Vav]
  ]
theorem v3_356_pair : verseCount .Hebrew v3_356 = 29 ∧ verseTotal .Hebrew v3_356 = 2437 := ⟨rfl, rfl⟩

/-- Psalms 94:4 (Pym 28, 1844). -/
def v3_357 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Yod, .Ayin, .Vav],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Tav, .Qof],
    [.Yod, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v3_357_pair : verseCount .Hebrew v3_357 = 28 ∧ verseTotal .Hebrew v3_357 = 1844 := ⟨rfl, rfl⟩

/-- Psalms 94:5 (Pym 22, 847). -/
def v3_358 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Kaf, .Alef, .Vav],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Yod, .Ayin, .Nun, .Vav]
  ]
theorem v3_358_pair : verseCount .Hebrew v3_358 = 22 ∧ verseTotal .Hebrew v3_358 = 847 := ⟨rfl, rfl⟩

/-- Psalms 94:6 (Pym 25, 1385). -/
def v3_359 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Gimel, .Resh],
    [.Yod, .He, .Resh, .Gimel, .Vav],
    [.Vav, .Yod, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Tsadi, .Het, .Vav]
  ]
theorem v3_359_pair : verseCount .Hebrew v3_359 = 25 ∧ verseTotal .Hebrew v3_359 = 1385 := ⟨rfl, rfl⟩

/-- Psalms 94:7 (Pym 29, 862). -/
def v3_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v3_360_pair : verseCount .Hebrew v3_360 = 29 ∧ verseTotal .Hebrew v3_360 = 862 := ⟨rfl, rfl⟩

/-- Psalms 94:8 (Pym 28, 1894). -/
def v3_361 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Nun, .Vav],
    [.Bet, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Mem, .Tav, .Yod],
    [.Tav, .Shin, .Kaf, .Yod, .Lamed, .Vav]
  ]
theorem v3_361_pair : verseCount .Hebrew v3_361 = 28 ∧ verseTotal .Hebrew v3_361 = 1894 := ⟨rfl, rfl⟩

/-- Psalms 94:9 (Pym 29, 1186). -/
def v3_362 : VerseOf .Hebrew := [
    [.He, .Nun, .Tet, .Ayin],
    [.Alef, .Zayin, .NunFinal],
    [.He, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .MemFinal],
    [.Yod, .Tsadi, .Resh],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Tet]
  ]
theorem v3_362_pair : verseCount .Hebrew v3_362 = 29 ∧ verseTotal .Hebrew v3_362 = 1186 := ⟨rfl, rfl⟩

/-- Psalms 94:10 (Pym 27, 1062). -/
def v3_363 : VerseOf .Hebrew := [
    [.He, .Yod, .Samekh, .Resh],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Yod, .Het],
    [.He, .Mem, .Lamed, .Mem, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v3_363_pair : verseCount .Hebrew v3_363 = 27 ∧ verseTotal .Hebrew v3_363 = 1062 := ⟨rfl, rfl⟩

/-- Psalms 94:11 (Pym 24, 1028). -/
def v3_364 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .He],
    [.He, .Bet, .Lamed]
  ]
theorem v3_364_pair : verseCount .Hebrew v3_364 = 24 ∧ verseTotal .Hebrew v3_364 = 1028 := ⟨rfl, rfl⟩

/-- Psalms 94:12 (Pym 32, 3565). -/
def v3_365 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Gimel, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Yod, .Samekh, .Resh, .Nun, .Vav],
    [.Yod, .He],
    [.Vav, .Mem, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Tav, .Lamed, .Mem, .Dalet, .Nun, .Vav]
  ]
theorem v3_365_pair : verseCount .Hebrew v3_365 = 32 ∧ verseTotal .Hebrew v3_365 = 3565 := ⟨rfl, rfl⟩

/-- Psalms 94:13 (Pym 27, 2477). -/
def v3_366 : VerseOf .Hebrew := [
    [.Lamed, .He, .Shin, .Qof, .Yod, .Tet],
    [.Lamed, .Vav],
    [.Mem, .Yod, .Mem, .Yod],
    [.Resh, .Ayin],
    [.Ayin, .Dalet],
    [.Yod, .Kaf, .Resh, .He],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Shin, .Het, .Tav]
  ]
theorem v3_366_pair : verseCount .Hebrew v3_366 = 27 ∧ verseTotal .Hebrew v3_366 = 2477 := ⟨rfl, rfl⟩

/-- Psalms 94:14 (Pym 26, 1142). -/
def v3_367 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet]
  ]
theorem v3_367_pair : verseCount .Hebrew v3_367 = 26 ∧ verseTotal .Hebrew v3_367 = 1142 := ⟨rfl, rfl⟩

/-- Psalms 94:15 (Pym 29, 1878). -/
def v3_368 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Dalet],
    [.Tsadi, .Dalet, .Qof],
    [.Yod, .Shin, .Vav, .Bet],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet]
  ]
theorem v3_368_pair : verseCount .Hebrew v3_368 = 29 ∧ verseTotal .Hebrew v3_368 = 1878 := ⟨rfl, rfl⟩

/-- Psalms 94:16 (Pym 33, 1675). -/
def v3_369 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Lamed, .Yod],
    [.Ayin, .MemFinal],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Lamed, .Yod],
    [.Ayin, .MemFinal],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v3_369_pair : verseCount .Hebrew v3_369 = 33 ∧ verseTotal .Hebrew v3_369 = 1675 := ⟨rfl, rfl⟩

/-- Psalms 94:17 (Pym 31, 1833). -/
def v3_370 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .Tav, .He],
    [.Lamed, .Yod],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Shin, .Kaf, .Nun, .He],
    [.Dalet, .Vav, .Mem, .He],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v3_370_pair : verseCount .Hebrew v3_370 = 31 ∧ verseTotal .Hebrew v3_370 = 1833 := ⟨rfl, rfl⟩

/-- Psalms 94:18 (Pym 28, 1311). -/
def v3_371 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Mem, .Tet, .He],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Ayin, .Dalet, .Nun, .Yod]
  ]
theorem v3_371_pair : verseCount .Hebrew v3_371 = 28 ∧ verseTotal .Hebrew v3_371 = 1311 := ⟨rfl, rfl⟩

/-- Psalms 94:19 (Pym 30, 2908). -/
def v3_372 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet],
    [.Shin, .Resh, .Ayin, .Pe, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Tav, .Nun, .Het, .Vav, .Mem, .Yod, .KafFinal],
    [.Yod, .Shin, .Ayin, .Shin, .Ayin, .Vav],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v3_372_pair : verseCount .Hebrew v3_372 = 30 ∧ verseTotal .Hebrew v3_372 = 2908 := ⟨rfl, rfl⟩

/-- Psalms 94:20 (Pym 24, 1401). -/
def v3_373 : VerseOf .Hebrew := [
    [.He, .Yod, .Het, .Bet, .Resh, .KafFinal],
    [.Kaf, .Samekh, .Alef],
    [.He, .Vav, .Vav, .Tav],
    [.Yod, .Tsadi, .Resh],
    [.Ayin, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Het, .Qof]
  ]
theorem v3_373_pair : verseCount .Hebrew v3_373 = 24 ∧ verseTotal .Hebrew v3_373 = 1401 := ⟨rfl, rfl⟩

/-- Psalms 94:21 (Pym 26, 1569). -/
def v3_374 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Vav, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Yod, .Resh, .Shin, .Yod, .Ayin, .Vav]
  ]
theorem v3_374_pair : verseCount .Hebrew v3_374 = 26 ∧ verseTotal .Hebrew v3_374 = 1569 := ⟨rfl, rfl⟩

/-- Psalms 94:22 (Pym 28, 968). -/
def v3_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Gimel, .Bet],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.Mem, .Het, .Samekh, .Yod]
  ]
theorem v3_375_pair : verseCount .Hebrew v3_375 = 28 ∧ verseTotal .Hebrew v3_375 = 968 := ⟨rfl, rfl⟩

/-- Psalms 94:23 (Pym 43, 2997). -/
def v3_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Nun, .MemFinal],
    [.Vav, .Bet, .Resh, .Ayin, .Tav, .MemFinal],
    [.Yod, .Tsadi, .Mem, .Yod, .Tav, .MemFinal],
    [.Yod, .Tsadi, .Mem, .Yod, .Tav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v3_376_pair : verseCount .Hebrew v3_376 = 43 ∧ verseTotal .Hebrew v3_376 = 2997 := ⟨rfl, rfl⟩

/-- Psalms 95:1 (Pym 27, 1564). -/
def v3_377 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Nun, .Resh, .Nun, .Nun, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Nun, .Resh, .Yod, .Ayin, .He],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.Yod, .Shin, .Ayin, .Nun, .Vav]
  ]
theorem v3_377_pair : verseCount .Hebrew v3_377 = 27 ∧ verseTotal .Hebrew v3_377 = 1564 := ⟨rfl, rfl⟩

/-- Psalms 95:2 (Pym 26, 1783). -/
def v3_378 : VerseOf .Hebrew := [
    [.Nun, .Qof, .Dalet, .Mem, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Tav, .Vav, .Dalet, .He],
    [.Bet, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Nun, .Resh, .Yod, .Ayin],
    [.Lamed, .Vav]
  ]
theorem v3_378_pair : verseCount .Hebrew v3_378 = 26 ∧ verseTotal .Hebrew v3_378 = 1783 := ⟨rfl, rfl⟩

/-- Psalms 95:3 (Pym 29, 505). -/
def v3_379 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v3_379_pair : verseCount .Hebrew v3_379 = 29 ∧ verseTotal .Hebrew v3_379 = 505 := ⟨rfl, rfl⟩

/-- Psalms 95:4 (Pym 28, 2431). -/
def v3_380 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Het, .Qof, .Resh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Vav, .Ayin, .Pe, .Vav, .Tav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v3_380_pair : verseCount .Hebrew v3_380 = 28 ∧ verseTotal .Hebrew v3_380 = 2431 := ⟨rfl, rfl⟩

/-- Psalms 95:5 (Pym 29, 2045). -/
def v3_381 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.He, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Yod, .Bet, .Shin, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Yod, .Tsadi, .Resh, .Vav]
  ]
theorem v3_381_pair : verseCount .Hebrew v3_381 = 29 ∧ verseTotal .Hebrew v3_381 = 2045 := ⟨rfl, rfl⟩

/-- Psalms 95:6 (Pym 32, 2028). -/
def v3_382 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav],
    [.Nun, .Shin, .Tav, .Het, .Vav, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Ayin, .He],
    [.Nun, .Bet, .Resh, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Nun, .Vav]
  ]
theorem v3_382_pair : verseCount .Hebrew v3_382 = 32 ∧ verseTotal .Hebrew v3_382 = 2028 := ⟨rfl, rfl⟩

/-- Psalms 95:7 (Pym 47, 2324). -/
def v3_383 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .MemFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .Vav],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .MemFinal],
    [.Bet, .Qof, .Lamed, .Vav],
    [.Tav, .Shin, .Mem, .Ayin, .Vav]
  ]
theorem v3_383_pair : verseCount .Hebrew v3_383 = 47 ∧ verseTotal .Hebrew v3_383 = 2324 := ⟨rfl, rfl⟩

/-- Psalms 95:8 (Pym 29, 1637). -/
def v3_384 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Qof, .Shin, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Kaf, .Mem, .Resh, .Yod, .Bet, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Mem, .Samekh, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v3_384_pair : verseCount .Hebrew v3_384 = 29 ∧ verseTotal .Hebrew v3_384 = 1637 := ⟨rfl, rfl⟩

/-- Psalms 95:9 (Pym 30, 1722). -/
def v3_385 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Nun, .Samekh, .Vav, .Nun, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Het, .Nun, .Vav, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Resh, .Alef, .Vav],
    [.Pe, .Ayin, .Lamed, .Yod]
  ]
theorem v3_385_pair : verseCount .Hebrew v3_385 = 30 ∧ verseTotal .Hebrew v3_385 = 1722 := ⟨rfl, rfl⟩

/-- Psalms 95:10 (Pym 44, 2328). -/
def v3_386 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Qof, .Vav, .Tet],
    [.Bet, .Dalet, .Vav, .Resh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Ayin, .MemFinal],
    [.Tav, .Ayin, .Yod],
    [.Lamed, .Bet, .Bet],
    [.He, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod]
  ]
theorem v3_386_pair : verseCount .Hebrew v3_386 = 44 ∧ verseTotal .Hebrew v3_386 = 2328 := ⟨rfl, rfl⟩

/-- Psalms 95:11 (Pym 28, 2081). -/
def v3_387 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Bet, .Alef, .Pe, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Vav, .Het, .Tav, .Yod]
  ]
theorem v3_387_pair : verseCount .Hebrew v3_387 = 28 ∧ verseTotal .Hebrew v3_387 = 2081 := ⟨rfl, rfl⟩

/-- Psalms 96:1 (Pym 30, 2312). -/
def v3_388 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Yod, .Resh],
    [.Het, .Dalet, .Shin],
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_388_pair : verseCount .Hebrew v3_388 = 30 ∧ verseTotal .Hebrew v3_388 = 2312 := ⟨rfl, rfl⟩

/-- Psalms 96:2 (Pym 34, 2628). -/
def v3_389 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Shin, .Mem, .Vav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Vav]
  ]
theorem v3_389_pair : verseCount .Hebrew v3_389 = 34 ∧ verseTotal .Hebrew v3_389 = 2628 := ⟨rfl, rfl⟩

/-- Psalms 96:3 (Pym 30, 1245). -/
def v3_390 : VerseOf .Hebrew := [
    [.Samekh, .Pe, .Resh, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v3_390_pair : verseCount .Hebrew v3_390 = 30 ∧ verseTotal .Hebrew v3_390 = 1245 := ⟨rfl, rfl⟩

/-- Psalms 96:4 (Pym 34, 760). -/
def v3_391 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Lamed, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Nun, .Vav, .Resh, .Alef],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v3_391_pair : verseCount .Hebrew v3_391 = 34 ∧ verseTotal .Hebrew v3_391 = 760 := ⟨rfl, rfl⟩

/-- Psalms 96:5 (Pym 31, 1209). -/
def v3_392 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v3_392_pair : verseCount .Hebrew v3_392 = 31 ∧ verseTotal .Hebrew v3_392 = 1209 := ⟨rfl, rfl⟩

/-- Psalms 96:6 (Pym 26, 2022). -/
def v3_393 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet],
    [.Vav, .He, .Dalet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Ayin, .Zayin],
    [.Vav, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Bet, .Mem, .Qof, .Dalet, .Shin, .Vav]
  ]
theorem v3_393_pair : verseCount .Hebrew v3_393 = 26 ∧ verseTotal .Hebrew v3_393 = 2022 := ⟨rfl, rfl⟩

/-- Psalms 96:7 (Pym 33, 1247). -/
def v3_394 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Ayin, .Zayin]
  ]
theorem v3_394_pair : verseCount .Hebrew v3_394 = 33 ∧ verseTotal .Hebrew v3_394 = 1247 := ⟨rfl, rfl⟩

/-- Psalms 96:8 (Pym 34, 1622). -/
def v3_395 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Shin, .Mem, .Vav],
    [.Shin, .Alef, .Vav],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.Lamed, .Het, .Tsadi, .Resh, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v3_395_pair : verseCount .Hebrew v3_395 = 34 ∧ verseTotal .Hebrew v3_395 = 1622 := ⟨rfl, rfl⟩

/-- Psalms 96:9 (Pym 34, 2382). -/
def v3_396 : VerseOf .Hebrew := [
    [.He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .He, .Dalet, .Resh, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Het, .Yod, .Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_396_pair : verseCount .Hebrew v3_396 = 34 ∧ verseTotal .Hebrew v3_396 = 2382 := ⟨rfl, rfl⟩

/-- Psalms 96:10 (Pym 46, 2736). -/
def v3_397 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .PeFinal],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Lamed],
    [.Tav, .Mem, .Vav, .Tet],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v3_397_pair : verseCount .Hebrew v3_397 = 46 ∧ verseTotal .Hebrew v3_397 = 2736 := ⟨rfl, rfl⟩

/-- Psalms 96:11 (Pym 30, 1952). -/
def v3_398 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Gimel, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Vav]
  ]
theorem v3_398_pair : verseCount .Hebrew v3_398 = 30 ∧ verseTotal .Hebrew v3_398 = 1952 := ⟨rfl, rfl⟩

/-- Psalms 96:12 (Pym 30, 1820). -/
def v3_399 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Lamed, .Zayin],
    [.Shin, .Dalet, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Alef, .Zayin],
    [.Yod, .Resh, .Nun, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.Yod, .Ayin, .Resh]
  ]
theorem v3_399_pair : verseCount .Hebrew v3_399 = 30 ∧ verseTotal .Hebrew v3_399 = 1820 := ⟨rfl, rfl⟩
