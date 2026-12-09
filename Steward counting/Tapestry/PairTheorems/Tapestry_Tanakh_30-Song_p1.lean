/-!
# The Tapestry — Tanakh 30-Song, part 1 of 1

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


/-- Song of Songs 1:1 (Pym 17, 1981). -/
def v0_0 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Shin, .Yod, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Lamed, .Mem, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 17 ∧ verseTotal .Hebrew v0_0 = 1981 := ⟨rfl, rfl⟩

/-- Song of Songs 1:2 (Pym 31, 1722). -/
def v0_1 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Qof, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .Yod, .Qof, .Vav, .Tav],
    [.Pe, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Dalet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Yod, .Yod, .NunFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 31 ∧ verseTotal .Hebrew v0_1 = 1722 := ⟨rfl, rfl⟩

/-- Song of Songs 1:3 (Pym 38, 2941). -/
def v0_2 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Yod, .Het],
    [.Shin, .Mem, .Nun, .Yod, .KafFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Shin, .Mem, .NunFinal],
    [.Tav, .Vav, .Resh, .Qof],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Lamed, .Mem, .Vav, .Tav],
    [.Alef, .He, .Bet, .Vav, .KafFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 38 ∧ verseTotal .Hebrew v0_2 = 2941 := ⟨rfl, rfl⟩

/-- Song of Songs 1:4 (Pym 68, 3014). -/
def v0_3 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Nun, .Resh, .Vav, .Tsadi, .He],
    [.He, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Dalet, .Resh, .Yod, .Vav],
    [.Nun, .Gimel, .Yod, .Lamed, .He],
    [.Vav, .Nun, .Shin, .Mem, .Het, .He],
    [.Bet, .KafFinal],
    [.Nun, .Zayin, .Kaf, .Yod, .Resh, .He],
    [.Dalet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Yod, .Yod, .NunFinal],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .He, .Bet, .Vav, .KafFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 68 ∧ verseTotal .Hebrew v0_3 = 3014 := ⟨rfl, rfl⟩

/-- Song of Songs 1:5 (Pym 42, 3153). -/
def v0_4 : VerseOf .Hebrew := [
    [.Shin, .Het, .Vav, .Resh, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Nun, .Alef, .Vav, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Alef, .He, .Lamed, .Yod],
    [.Qof, .Dalet, .Resh],
    [.Kaf, .Yod, .Resh, .Yod, .Ayin, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 42 ∧ verseTotal .Hebrew v0_4 = 3153 := ⟨rfl, rfl⟩

/-- Song of Songs 1:6 (Pym 71, 7046). -/
def v0_5 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Resh, .Alef, .Vav, .Nun, .Yod],
    [.Shin, .Alef, .Nun, .Yod],
    [.Shin, .Het, .Resh, .Het, .Resh, .Tav],
    [.Shin, .Shin, .Zayin, .Pe, .Tav, .Nun, .Yod],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Nun, .Yod],
    [.Alef, .Mem, .Yod],
    [.Nun, .Het, .Resh, .Vav],
    [.Bet, .Yod],
    [.Shin, .Mem, .Nun, .Yod],
    [.Nun, .Tet, .Resh, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Kaf, .Resh, .Mem, .Yod],
    [.Shin, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Resh, .Tav, .Yod]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 71 ∧ verseTotal .Hebrew v0_5 = 7046 := ⟨rfl, rfl⟩

/-- Song of Songs 1:7 (Pym 63, 3750). -/
def v0_6 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Yod],
    [.Shin, .Alef, .He, .Bet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Yod, .Kaf, .He],
    [.Tav, .Resh, .Ayin, .He],
    [.Alef, .Yod, .Kaf, .He],
    [.Tav, .Resh, .Bet, .Yod, .TsadiFinal],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .He, .Yod, .He],
    [.Kaf, .Ayin, .Tet, .Yod, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Dalet, .Resh, .Yod],
    [.Het, .Bet, .Resh, .Yod, .KafFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 63 ∧ verseTotal .Hebrew v0_6 = 3750 := ⟨rfl, rfl⟩

/-- Song of Songs 1:8 (Pym 58, 3964). -/
def v0_7 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin, .Yod],
    [.Lamed, .KafFinal],
    [.He, .Yod, .Pe, .He],
    [.Bet, .Nun, .Shin, .Yod, .MemFinal],
    [.Tsadi, .Alef, .Yod],
    [.Lamed, .KafFinal],
    [.Bet, .Ayin, .Qof, .Bet, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Resh, .Ayin, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Yod, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 58 ∧ verseTotal .Hebrew v0_7 = 3964 := ⟨rfl, rfl⟩

/-- Song of Songs 1:9 (Pym 25, 2323). -/
def v0_8 : VerseOf .Hebrew := [
    [.Lamed, .Samekh, .Samekh, .Tav, .Yod],
    [.Bet, .Resh, .Kaf, .Bet, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Dalet, .Mem, .Yod, .Tav, .Yod, .KafFinal],
    [.Resh, .Ayin, .Yod, .Tav, .Yod]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 25 ∧ verseTotal .Hebrew v0_8 = 2323 := ⟨rfl, rfl⟩

/-- Song of Songs 1:10 (Pym 26, 1383). -/
def v0_9 : VerseOf .Hebrew := [
    [.Nun, .Alef, .Vav, .Vav],
    [.Lamed, .Het, .Yod, .Yod, .KafFinal],
    [.Bet, .Tav, .Resh, .Yod, .MemFinal],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Bet, .Het, .Resh, .Vav, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 26 ∧ verseTotal .Hebrew v0_9 = 1383 := ⟨rfl, rfl⟩

/-- Song of Songs 1:11 (Pym 24, 1940). -/
def v0_10 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .Yod],
    [.Zayin, .He, .Bet],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Qof, .Dalet, .Vav, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 24 ∧ verseTotal .Hebrew v0_10 = 1940 := ⟨rfl, rfl⟩

/-- Song of Songs 1:12 (Pym 23, 1567). -/
def v0_11 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Shin, .He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Mem, .Samekh, .Bet, .Vav],
    [.Nun, .Resh, .Dalet, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Resh, .Yod, .Het, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 23 ∧ verseTotal .Hebrew v0_11 = 1567 := ⟨rfl, rfl⟩

/-- Song of Songs 1:13 (Pym 23, 1281). -/
def v0_12 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Vav, .Resh],
    [.He, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Lamed, .Yod, .NunFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 23 ∧ verseTotal .Hebrew v0_12 = 1281 := ⟨rfl, rfl⟩

/-- Song of Songs 1:14 (Pym 25, 1139). -/
def v0_13 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Kaf, .Lamed],
    [.He, .Kaf, .Pe, .Resh],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Kaf, .Resh, .Mem, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Gimel, .Dalet, .Yod]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 25 ∧ verseTotal .Hebrew v0_13 = 1139 := ⟨rfl, rfl⟩

/-- Song of Songs 1:15 (Pym 27, 1306). -/
def v0_14 : VerseOf .Hebrew := [
    [.He, .Nun, .KafFinal],
    [.Yod, .Pe, .He],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.He, .Nun, .KafFinal],
    [.Yod, .Pe, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 27 ∧ verseTotal .Hebrew v0_14 = 1306 := ⟨rfl, rfl⟩

/-- Song of Songs 1:16 (Pym 28, 1527). -/
def v0_15 : VerseOf .Hebrew := [
    [.He, .Nun, .KafFinal],
    [.Yod, .Pe, .He],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Alef, .PeFinal],
    [.Nun, .Ayin, .Yod, .MemFinal],
    [.Alef, .PeFinal],
    [.Ayin, .Resh, .Shin, .Nun, .Vav],
    [.Resh, .Ayin, .Nun, .Nun, .He]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 28 ∧ verseTotal .Hebrew v0_15 = 1527 := ⟨rfl, rfl⟩

/-- Song of Songs 1:17 (Pym 26, 2373). -/
def v0_16 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Tav],
    [.Bet, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Resh, .Het, .Yod, .Tet, .Nun, .Vav],
    [.Bet, .Resh, .Vav, .Tav, .Yod, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 26 ∧ verseTotal .Hebrew v0_16 = 2373 := ⟨rfl, rfl⟩

/-- Song of Songs 2:1 (Pym 24, 2473). -/
def v0_17 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Het, .Bet, .Tsadi, .Lamed, .Tav],
    [.He, .Shin, .Resh, .Vav, .NunFinal],
    [.Shin, .Vav, .Shin, .Nun, .Tav],
    [.He, .Ayin, .Mem, .Qof, .Yod, .MemFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 24 ∧ verseTotal .Hebrew v0_17 = 2473 := ⟨rfl, rfl⟩

/-- Song of Songs 2:2 (Pym 30, 2105). -/
def v0_18 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Vav, .Shin, .Nun, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Het, .Vav, .Het, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.He, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 30 ∧ verseTotal .Hebrew v0_18 = 2105 := ⟨rfl, rfl⟩

/-- Song of Songs 2:3 (Pym 55, 3468). -/
def v0_19 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Pe, .Vav, .Het],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.He, .Yod, .Ayin, .Resh],
    [.Kaf, .NunFinal],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Lamed, .Vav],
    [.Het, .Mem, .Dalet, .Tav, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .Yod],
    [.Vav, .Pe, .Resh, .Yod, .Vav],
    [.Mem, .Tav, .Vav, .Qof],
    [.Lamed, .Het, .Kaf, .Yod]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 55 ∧ verseTotal .Hebrew v0_19 = 3468 := ⟨rfl, rfl⟩

/-- Song of Songs 2:4 (Pym 27, 768). -/
def v0_20 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Yod, .Yod, .NunFinal],
    [.Vav, .Dalet, .Gimel, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .He, .Bet, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 27 ∧ verseTotal .Hebrew v0_20 = 768 := ⟨rfl, rfl⟩

/-- Song of Songs 2:5 (Pym 39, 2649). -/
def v0_21 : VerseOf .Hebrew := [
    [.Samekh, .Mem, .Kaf, .Vav, .Nun, .Yod],
    [.Bet, .Alef, .Shin, .Yod, .Shin, .Vav, .Tav],
    [.Resh, .Pe, .Dalet, .Vav, .Nun, .Yod],
    [.Bet, .Tav, .Pe, .Vav, .Het, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Vav, .Lamed, .Tav],
    [.Alef, .He, .Bet, .He],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 39 ∧ verseTotal .Hebrew v0_21 = 2649 := ⟨rfl, rfl⟩

/-- Song of Songs 2:6 (Pym 25, 2418). -/
def v0_22 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Tav, .Het, .Tav],
    [.Lamed, .Resh, .Alef, .Shin, .Yod],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Tav, .Het, .Bet, .Qof, .Nun, .Yod]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 25 ∧ verseTotal .Hebrew v0_22 = 2418 := ⟨rfl, rfl⟩

/-- Song of Songs 2:7 (Pym 68, 6590). -/
def v0_23 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Vav],
    [.Bet, .Alef, .Yod, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Ayin, .Vav, .Resh, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Bet, .He],
    [.Ayin, .Dalet],
    [.Shin, .Tav, .Het, .Pe, .TsadiFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 68 ∧ verseTotal .Hebrew v0_23 = 6590 := ⟨rfl, rfl⟩

/-- Song of Songs 2:8 (Pym 37, 1568). -/
def v0_24 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.He, .Nun, .He],
    [.Zayin, .He],
    [.Bet, .Alef],
    [.Mem, .Dalet, .Lamed, .Gimel],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Mem, .Qof, .Pe, .TsadiFinal],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 37 ∧ verseTotal .Hebrew v0_24 = 1568 := ⟨rfl, rfl⟩

/-- Song of Songs 2:9 (Pym 66, 3154). -/
def v0_25 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Mem, .He],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Tsadi, .Bet, .Yod],
    [.Alef, .Vav],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.He, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Zayin, .He],
    [.Ayin, .Vav, .Mem, .Dalet],
    [.Alef, .Het, .Resh],
    [.Kaf, .Tav, .Lamed, .Nun, .Vav],
    [.Mem, .Shin, .Gimel, .Yod, .Het],
    [.Mem, .NunFinal],
    [.He, .Het, .Lamed, .Nun, .Vav, .Tav],
    [.Mem, .Tsadi, .Yod, .TsadiFinal],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .Kaf, .Yod, .MemFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 66 ∧ verseTotal .Hebrew v0_25 = 3154 := ⟨rfl, rfl⟩

/-- Song of Songs 2:10 (Pym 34, 1948). -/
def v0_26 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Qof, .Vav, .Mem, .Yod],
    [.Lamed, .KafFinal],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Yod, .Pe, .Tav, .Yod],
    [.Vav, .Lamed, .Kaf, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 34 ∧ verseTotal .Hebrew v0_26 = 1948 := ⟨rfl, rfl⟩

/-- Song of Songs 2:11 (Pym 24, 1390). -/
def v0_27 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Samekh, .Tav, .Vav],
    [.Ayin, .Bet, .Resh],
    [.He, .Gimel, .Shin, .MemFinal],
    [.Het, .Lamed, .PeFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Vav]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 24 ∧ verseTotal .Hebrew v0_27 = 1390 := ⟨rfl, rfl⟩

/-- Song of Songs 2:12 (Pym 43, 3177). -/
def v0_28 : VerseOf .Hebrew := [
    [.He, .Nun, .Tsadi, .Nun, .Yod, .MemFinal],
    [.Nun, .Resh, .Alef, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Tav],
    [.He, .Zayin, .Mem, .Yod, .Resh],
    [.He, .Gimel, .Yod, .Ayin],
    [.Vav, .Qof, .Vav, .Lamed],
    [.He, .Tav, .Vav, .Resh],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Bet, .Alef, .Resh, .Tsadi, .Nun, .Vav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 43 ∧ verseTotal .Hebrew v0_28 = 3177 := ⟨rfl, rfl⟩

/-- Song of Songs 2:13 (Pym 53, 3375). -/
def v0_29 : VerseOf .Hebrew := [
    [.He, .Tav, .Alef, .Nun, .He],
    [.Het, .Nun, .Tet, .He],
    [.Pe, .Gimel, .Yod, .He],
    [.Vav, .He, .Gimel, .Pe, .Nun, .Yod, .MemFinal],
    [.Samekh, .Mem, .Dalet, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Resh, .Yod, .Het],
    [.Qof, .Vav, .Mem, .Yod],
    [.Lamed, .Kaf, .Yod],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Yod, .Pe, .Tav, .Yod],
    [.Vav, .Lamed, .Kaf, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 53 ∧ verseTotal .Hebrew v0_29 = 3375 := ⟨rfl, rfl⟩

/-- Song of Songs 2:14 (Pym 70, 4386). -/
def v0_30 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Nun, .Tav, .Yod],
    [.Bet, .Het, .Gimel, .Vav, .Yod],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Bet, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Dalet, .Resh, .Gimel, .He],
    [.He, .Resh, .Alef, .Yod, .Nun, .Yod],
    [.Alef, .Tav],
    [.Mem, .Resh, .Alef, .Yod, .KafFinal],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Mem, .Resh, .Alef, .Yod, .KafFinal],
    [.Nun, .Alef, .Vav, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 70 ∧ verseTotal .Hebrew v0_30 = 4386 := ⟨rfl, rfl⟩

/-- Song of Songs 2:15 (Pym 46, 2305). -/
def v0_31 : VerseOf .Hebrew := [
    [.Alef, .Het, .Zayin, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Shin, .Vav, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Shin, .Vav, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Qof, .Tet, .Nun, .Yod, .MemFinal],
    [.Mem, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Nun, .Vav],
    [.Samekh, .Mem, .Dalet, .Resh]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 46 ∧ verseTotal .Hebrew v0_31 = 2305 := ⟨rfl, rfl⟩

/-- Song of Songs 2:16 (Pym 23, 1155). -/
def v0_32 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Bet, .Shin, .Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 23 ∧ verseTotal .Hebrew v0_32 = 1155 := ⟨rfl, rfl⟩

/-- Song of Songs 2:17 (Pym 56, 2583). -/
def v0_33 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Shin, .Yod, .Pe, .Vav, .Het],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Vav],
    [.He, .Tsadi, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Samekh, .Bet],
    [.Dalet, .Mem, .He],
    [.Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Tsadi, .Bet, .Yod],
    [.Alef, .Vav],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.He, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Bet, .Tav, .Resh]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 56 ∧ verseTotal .Hebrew v0_33 = 2583 := ⟨rfl, rfl⟩

/-- Song of Songs 3:1 (Pym 44, 4318). -/
def v0_34 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.Bet, .Qof, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .He, .Bet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Qof, .Shin, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod, .Vav]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 44 ∧ verseTotal .Hebrew v0_34 = 4318 := ⟨rfl, rfl⟩

/-- Song of Songs 3:2 (Pym 62, 4613). -/
def v0_35 : VerseOf .Hebrew := [
    [.Alef, .Qof, .Vav, .Mem, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Samekh, .Vav, .Bet, .Bet, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Bet, .Shin, .Vav, .Qof, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Alef, .Bet, .Qof, .Shin, .He],
    [.Alef, .Tav],
    [.Shin, .Alef, .He, .Bet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Qof, .Shin, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod, .Vav]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 62 ∧ verseTotal .Hebrew v0_35 = 4613 := ⟨rfl, rfl⟩

/-- Song of Songs 3:3 (Pym 38, 2998). -/
def v0_36 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Alef, .Vav, .Nun, .Yod],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Samekh, .Bet, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Tav],
    [.Shin, .Alef, .He, .Bet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 38 ∧ verseTotal .Hebrew v0_36 = 2998 := ⟨rfl, rfl⟩

/-- Song of Songs 3:4 (Pym 75, 6253). -/
def v0_37 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Shin, .Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Mem, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .He, .Bet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Het, .Zayin, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Pe, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .He, .Bet, .Yod, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Mem, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Het, .Dalet, .Resh],
    [.He, .Vav, .Resh, .Tav, .Yod]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 75 ∧ verseTotal .Hebrew v0_37 = 6253 := ⟨rfl, rfl⟩

/-- Song of Songs 3:5 (Pym 68, 6590). -/
def v0_38 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Vav],
    [.Bet, .Alef, .Yod, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Ayin, .Vav, .Resh, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Bet, .He],
    [.Ayin, .Dalet],
    [.Shin, .Tav, .Het, .Pe, .TsadiFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 68 ∧ verseTotal .Hebrew v0_38 = 6590 := ⟨rfl, rfl⟩

/-- Song of Songs 3:6 (Pym 50, 4343). -/
def v0_39 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Tav, .Yod, .Mem, .Resh, .Vav, .Tav],
    [.Ayin, .Shin, .NunFinal],
    [.Mem, .Qof, .Tet, .Resh, .Tav],
    [.Mem, .Vav, .Resh],
    [.Vav, .Lamed, .Bet, .Vav, .Nun, .He],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Bet, .Qof, .Tav],
    [.Resh, .Vav, .Kaf, .Lamed]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 50 ∧ verseTotal .Hebrew v0_39 = 4343 := ⟨rfl, rfl⟩

/-- Song of Songs 3:7 (Pym 38, 3030). -/
def v0_40 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Mem, .Tet, .Tav, .Vav],
    [.Shin, .Lamed, .Shin, .Lamed, .Mem, .He],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .He],
    [.Mem, .Gimel, .Bet, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 38 ∧ verseTotal .Hebrew v0_40 = 3030 := ⟨rfl, rfl⟩

/-- Song of Songs 3:8 (Pym 43, 2046). -/
def v0_41 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.Alef, .Het, .Zayin, .Yod],
    [.Het, .Resh, .Bet],
    [.Mem, .Lamed, .Mem, .Dalet, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Yod, .Shin],
    [.Het, .Resh, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Kaf, .Vav],
    [.Mem, .Pe, .Het, .Dalet],
    [.Bet, .Lamed, .Yod, .Lamed, .Vav, .Tav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 43 ∧ verseTotal .Hebrew v0_41 = 2046 := ⟨rfl, rfl⟩

/-- Song of Songs 3:9 (Pym 29, 1581). -/
def v0_42 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Resh, .Yod, .Vav, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Ayin, .Tsadi, .Yod],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 29 ∧ verseTotal .Hebrew v0_42 = 1581 := ⟨rfl, rfl⟩

/-- Song of Songs 3:10 (Pym 54, 3852). -/
def v0_43 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .Vav],
    [.Ayin, .Shin, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Resh, .Pe, .Yod, .Dalet, .Tav, .Vav],
    [.Zayin, .He, .Bet],
    [.Mem, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Tav, .Vav, .Kaf, .Vav],
    [.Resh, .Tsadi, .Vav, .PeFinal],
    [.Alef, .He, .Bet, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 54 ∧ verseTotal .Hebrew v0_43 = 3852 := ⟨rfl, rfl⟩

/-- Song of Songs 3:11 (Pym 63, 4234). -/
def v0_44 : VerseOf .Hebrew := [
    [.Tsadi, .Alef, .Yod, .Nun, .He],
    [.Vav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Ayin, .Tet, .Resh, .He],
    [.Shin, .Ayin, .Tet, .Resh, .He],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Het, .Tav, .Nun, .Tav, .Vav],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Het, .Tav],
    [.Lamed, .Bet, .Vav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 63 ∧ verseTotal .Hebrew v0_44 = 4234 := ⟨rfl, rfl⟩

/-- Song of Songs 4:1 (Pym 61, 4009). -/
def v0_45 : VerseOf .Hebrew := [
    [.He, .Nun, .KafFinal],
    [.Yod, .Pe, .He],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.He, .Nun, .KafFinal],
    [.Yod, .Pe, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Bet, .Ayin, .Dalet],
    [.Lamed, .Tsadi, .Mem, .Tav, .KafFinal],
    [.Shin, .Ayin, .Resh, .KafFinal],
    [.Kaf, .Ayin, .Dalet, .Resh],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Shin, .Gimel, .Lamed, .Shin, .Vav],
    [.Mem, .He, .Resh],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 61 ∧ verseTotal .Hebrew v0_45 = 4009 := ⟨rfl, rfl⟩

/-- Song of Songs 4:2 (Pym 48, 3843). -/
def v0_46 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Yod, .KafFinal],
    [.Kaf, .Ayin, .Dalet, .Resh],
    [.He, .Qof, .Tsadi, .Vav, .Bet, .Vav, .Tav],
    [.Shin, .Ayin, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Resh, .Het, .Tsadi, .He],
    [.Shin, .Kaf, .Lamed, .MemFinal],
    [.Mem, .Tav, .Alef, .Yod, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .Kaf, .Lamed, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 48 ∧ verseTotal .Hebrew v0_46 = 3843 := ⟨rfl, rfl⟩

/-- Song of Songs 4:3 (Pym 47, 3817). -/
def v0_47 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Vav, .Tet],
    [.He, .Shin, .Nun, .Yod],
    [.Shin, .Pe, .Tav, .Tav, .Yod, .KafFinal],
    [.Vav, .Mem, .Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Nun, .Alef, .Vav, .He],
    [.Kaf, .Pe, .Lamed, .Het],
    [.He, .Resh, .Mem, .Vav, .NunFinal],
    [.Resh, .Qof, .Tav, .KafFinal],
    [.Mem, .Bet, .Ayin, .Dalet],
    [.Lamed, .Tsadi, .Mem, .Tav, .KafFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 47 ∧ verseTotal .Hebrew v0_47 = 3817 := ⟨rfl, rfl⟩

/-- Song of Songs 4:4 (Pym 53, 2898). -/
def v0_48 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Gimel, .Dalet, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Bet, .Nun, .Vav, .Yod],
    [.Lamed, .Tav, .Lamed, .Pe, .Yod, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.He, .Mem, .Gimel, .NunFinal],
    [.Tav, .Lamed, .Vav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Lamed, .Tet, .Yod],
    [.He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 53 ∧ verseTotal .Hebrew v0_48 = 2898 := ⟨rfl, rfl⟩

/-- Song of Songs 4:5 (Pym 38, 3077). -/
def v0_49 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Yod],
    [.Shin, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Shin, .Nun, .Yod],
    [.Ayin, .Pe, .Resh, .Yod, .MemFinal],
    [.Tav, .Alef, .Vav, .Mem, .Yod],
    [.Tsadi, .Bet, .Yod, .He],
    [.He, .Resh, .Vav, .Ayin, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 38 ∧ verseTotal .Hebrew v0_49 = 3077 := ⟨rfl, rfl⟩

/-- Song of Songs 4:6 (Pym 47, 2054). -/
def v0_50 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Shin, .Yod, .Pe, .Vav, .Het],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Vav],
    [.He, .Tsadi, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Lamed, .Yod],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Mem, .Vav, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.He, .Lamed, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 47 ∧ verseTotal .Hebrew v0_50 = 2054 := ⟨rfl, rfl⟩

/-- Song of Songs 4:7 (Pym 20, 1030). -/
def v0_51 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .KafFinal],
    [.Yod, .Pe, .He],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Vav, .Mem, .Vav, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .KafFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 20 ∧ verseTotal .Hebrew v0_51 = 1030 := ⟨rfl, rfl⟩

/-- Song of Songs 4:8 (Pym 74, 6634). -/
def v0_52 : VerseOf .Hebrew := [
    [.Alef, .Tav, .Yod],
    [.Mem, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Kaf, .Lamed, .He],
    [.Alef, .Tav, .Yod],
    [.Mem, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef, .Yod],
    [.Tav, .Shin, .Vav, .Resh, .Yod],
    [.Mem, .Resh, .Alef, .Shin],
    [.Alef, .Mem, .Nun, .He],
    [.Mem, .Resh, .Alef, .Shin],
    [.Shin, .Nun, .Yod, .Resh],
    [.Vav, .Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Mem, .Mem, .Ayin, .Nun, .Vav, .Tav],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Mem, .He, .Resh, .Resh, .Yod],
    [.Nun, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 74 ∧ verseTotal .Hebrew v0_52 = 6634 := ⟨rfl, rfl⟩

/-- Song of Songs 4:9 (Pym 44, 2338). -/
def v0_53 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Bet, .Tav, .Nun, .Yod],
    [.Alef, .Het, .Tav, .Yod],
    [.Kaf, .Lamed, .He],
    [.Lamed, .Bet, .Bet, .Tav, .Yod, .Nun, .Yod],
    [.Bet, .Alef, .Het, .Dalet],
    [.Mem, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Alef, .Het, .Dalet],
    [.Ayin, .Nun, .Qof],
    [.Mem, .Tsadi, .Vav, .Resh, .Nun, .Yod, .KafFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 44 ∧ verseTotal .Hebrew v0_53 = 2338 := ⟨rfl, rfl⟩

/-- Song of Songs 4:10 (Pym 46, 1989). -/
def v0_54 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Pe, .Vav],
    [.Dalet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Het, .Tav, .Yod],
    [.Kaf, .Lamed, .He],
    [.Mem, .He],
    [.Tet, .Bet, .Vav],
    [.Dalet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Yod, .Yod, .NunFinal],
    [.Vav, .Resh, .Yod, .Het],
    [.Shin, .Mem, .Nun, .Yod, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 46 ∧ verseTotal .Hebrew v0_54 = 1989 := ⟨rfl, rfl⟩

/-- Song of Songs 4:11 (Pym 52, 5311). -/
def v0_55 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Tav],
    [.Tav, .Tet, .Pe, .Nun, .He],
    [.Shin, .Pe, .Tav, .Vav, .Tav, .Yod, .KafFinal],
    [.Kaf, .Lamed, .He],
    [.Dalet, .Bet, .Shin],
    [.Vav, .Het, .Lamed, .Bet],
    [.Tav, .Het, .Tav],
    [.Lamed, .Shin, .Vav, .Nun, .KafFinal],
    [.Vav, .Resh, .Yod, .Het],
    [.Shin, .Lamed, .Mem, .Tav, .Yod, .KafFinal],
    [.Kaf, .Resh, .Yod, .Het],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 52 ∧ verseTotal .Hebrew v0_55 = 5311 := ⟨rfl, rfl⟩

/-- Song of Songs 4:12 (Pym 27, 1496). -/
def v0_56 : VerseOf .Hebrew := [
    [.Gimel, .NunFinal],
    [.Nun, .Ayin, .Vav, .Lamed],
    [.Alef, .Het, .Tav, .Yod],
    [.Kaf, .Lamed, .He],
    [.Gimel, .Lamed],
    [.Nun, .Ayin, .Vav, .Lamed],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Het, .Tav, .Vav, .MemFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 27 ∧ verseTotal .Hebrew v0_56 = 1496 := ⟨rfl, rfl⟩

/-- Song of Songs 4:13 (Pym 37, 2319). -/
def v0_57 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het, .Yod, .KafFinal],
    [.Pe, .Resh, .Dalet, .Samekh],
    [.Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Pe, .Resh, .Yod],
    [.Mem, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Resh, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 37 ∧ verseTotal .Hebrew v0_57 = 2319 := ⟨rfl, rfl⟩

/-- Song of Songs 4:14 (Pym 50, 3121). -/
def v0_58 : VerseOf .Hebrew := [
    [.Nun, .Resh, .Dalet],
    [.Vav, .Kaf, .Resh, .Kaf, .MemFinal],
    [.Qof, .Nun, .He],
    [.Vav, .Qof, .Nun, .Mem, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.Lamed, .Bet, .Vav, .Nun, .He],
    [.Mem, .Resh],
    [.Vav, .Alef, .He, .Lamed, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 50 ∧ verseTotal .Hebrew v0_58 = 3121 := ⟨rfl, rfl⟩

/-- Song of Songs 4:15 (Pym 31, 1005). -/
def v0_59 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Gimel, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Nun, .Zayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 31 ∧ verseTotal .Hebrew v0_59 = 1005 := ⟨rfl, rfl⟩

/-- Song of Songs 4:16 (Pym 58, 2170). -/
def v0_60 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .Yod],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Bet, .Vav, .Alef, .Yod],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.He, .Pe, .Yod, .Het, .Yod],
    [.Gimel, .Nun, .Yod],
    [.Yod, .Zayin, .Lamed, .Vav],
    [.Bet, .Shin, .Mem, .Yod, .Vav],
    [.Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Gimel, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Pe, .Resh, .Yod],
    [.Mem, .Gimel, .Dalet, .Yod, .Vav]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 58 ∧ verseTotal .Hebrew v0_60 = 2170 := ⟨rfl, rfl⟩

/-- Song of Songs 5:1 (Pym 81, 6535). -/
def v0_61 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Tav, .Yod],
    [.Lamed, .Gimel, .Nun, .Yod],
    [.Alef, .Het, .Tav, .Yod],
    [.Kaf, .Lamed, .He],
    [.Alef, .Resh, .Yod, .Tav, .Yod],
    [.Mem, .Vav, .Resh, .Yod],
    [.Ayin, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Yod, .Ayin, .Resh, .Yod],
    [.Ayin, .MemFinal],
    [.Dalet, .Bet, .Shin, .Yod],
    [.Shin, .Tav, .Yod, .Tav, .Yod],
    [.Yod, .Yod, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Het, .Lamed, .Bet, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Shin, .Tav, .Vav],
    [.Vav, .Shin, .Kaf, .Resh, .Vav],
    [.Dalet, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 81 ∧ verseTotal .Hebrew v0_61 = 6535 := ⟨rfl, rfl⟩

/-- Song of Songs 5:2 (Pym 74, 6065). -/
def v0_62 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .Shin, .Nun, .He],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Ayin, .Resh],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Dalet, .Vav, .Pe, .Qof],
    [.Pe, .Tav, .Het, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Het, .Tav, .Yod],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Yod, .Vav, .Nun, .Tav, .Yod],
    [.Tav, .Mem, .Tav, .Yod],
    [.Shin, .Resh, .Alef, .Shin, .Yod],
    [.Nun, .Mem, .Lamed, .Alef],
    [.Tet, .Lamed],
    [.Qof, .Vav, .Tsadi, .Vav, .Tav, .Yod],
    [.Resh, .Samekh, .Yod, .Samekh, .Yod],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 74 ∧ verseTotal .Hebrew v0_62 = 6065 := ⟨rfl, rfl⟩

/-- Song of Songs 5:3 (Pym 44, 4112). -/
def v0_63 : VerseOf .Hebrew := [
    [.Pe, .Shin, .Tet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Tav, .Nun, .Tav, .Yod],
    [.Alef, .Yod, .Kaf, .Kaf, .He],
    [.Alef, .Lamed, .Bet, .Shin, .Nun, .He],
    [.Resh, .Het, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Yod, .Kaf, .Kaf, .He],
    [.Alef, .Tet, .Nun, .Pe, .MemFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 44 ∧ verseTotal .Hebrew v0_63 = 4112 := ⟨rfl, rfl⟩

/-- Song of Songs 5:4 (Pym 26, 978). -/
def v0_64 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh],
    [.Vav, .Mem, .Ayin, .Yod],
    [.He, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 26 ∧ verseTotal .Hebrew v0_64 = 978 := ⟨rfl, rfl⟩

/-- Song of Songs 5:5 (Pym 52, 3508). -/
def v0_65 : VerseOf .Hebrew := [
    [.Qof, .Mem, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Pe, .Tav, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet, .Yod],
    [.Vav, .Yod, .Dalet, .Yod],
    [.Nun, .Tet, .Pe, .Vav],
    [.Mem, .Vav, .Resh],
    [.Vav, .Alef, .Tsadi, .Bet, .Ayin, .Tav, .Yod],
    [.Mem, .Vav, .Resh],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Vav, .Tav],
    [.He, .Mem, .Nun, .Ayin, .Vav, .Lamed]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 52 ∧ verseTotal .Hebrew v0_65 = 3508 := ⟨rfl, rfl⟩

/-- Song of Songs 5:6 (Pym 67, 4569). -/
def v0_66 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet, .Yod],
    [.Vav, .Dalet, .Vav, .Dalet, .Yod],
    [.Het, .Mem, .Qof],
    [.Ayin, .Bet, .Resh],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Tsadi, .Alef, .He],
    [.Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Qof, .Shin, .Tav, .Yod, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod, .He, .Vav],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Nun, .Yod]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 67 ∧ verseTotal .Hebrew v0_66 = 4569 := ⟨rfl, rfl⟩

/-- Song of Songs 5:7 (Pym 56, 3729). -/
def v0_67 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Alef, .Nun, .Yod],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Samekh, .Bet, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Kaf, .Vav, .Nun, .Yod],
    [.Pe, .Tsadi, .Ayin, .Vav, .Nun, .Yod],
    [.Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Resh, .Dalet, .Yod, .Dalet, .Yod],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Het, .Mem, .Vav, .Tav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 56 ∧ verseTotal .Hebrew v0_67 = 3729 := ⟨rfl, rfl⟩

/-- Song of Songs 5:8 (Pym 54, 4617). -/
def v0_68 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Mem, .He],
    [.Tav, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Het, .Vav, .Lamed, .Tav],
    [.Alef, .He, .Bet, .He],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 54 ∧ verseTotal .Hebrew v0_68 = 4617 := ⟨rfl, rfl⟩

/-- Song of Songs 5:9 (Pym 40, 1946). -/
def v0_69 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Dalet, .Vav, .Dalet, .KafFinal],
    [.Mem, .Dalet, .Vav, .Dalet],
    [.He, .Yod, .Pe, .He],
    [.Bet, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .He],
    [.Dalet, .Vav, .Dalet, .KafFinal],
    [.Mem, .Dalet, .Vav, .Dalet],
    [.Shin, .Kaf, .Kaf, .He],
    [.He, .Shin, .Bet, .Ayin, .Tav, .Nun, .Vav]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 40 ∧ verseTotal .Hebrew v0_69 = 1946 := ⟨rfl, rfl⟩

/-- Song of Songs 5:10 (Pym 20, 471). -/
def v0_70 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Tsadi, .Het],
    [.Vav, .Alef, .Dalet, .Vav, .MemFinal],
    [.Dalet, .Gimel, .Vav, .Lamed],
    [.Mem, .Resh, .Bet, .Bet, .He]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 20 ∧ verseTotal .Hebrew v0_70 = 471 := ⟨rfl, rfl⟩

/-- Song of Songs 5:11 (Pym 32, 3794). -/
def v0_71 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Vav],
    [.Kaf, .Tav, .MemFinal],
    [.Pe, .Zayin],
    [.Qof, .Vav, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Tav, .Lamed, .Tav, .Lamed, .Yod, .MemFinal],
    [.Shin, .Het, .Resh, .Vav, .Tav],
    [.Kaf, .Ayin, .Vav, .Resh, .Bet]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 32 ∧ verseTotal .Hebrew v0_71 = 3794 := ⟨rfl, rfl⟩

/-- Song of Songs 5:12 (Pym 41, 2708). -/
def v0_72 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Het, .Tsadi, .Vav, .Tav],
    [.Bet, .Het, .Lamed, .Bet],
    [.Yod, .Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Alef, .Tav]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 41 ∧ verseTotal .Hebrew v0_72 = 2708 := ⟨rfl, rfl⟩

/-- Song of Songs 5:13 (Pym 50, 4952). -/
def v0_73 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Yod, .Vav],
    [.Kaf, .Ayin, .Resh, .Vav, .Gimel, .Tav],
    [.He, .Bet, .Shin, .MemFinal],
    [.Mem, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Mem, .Resh, .Qof, .Het, .Yod, .MemFinal],
    [.Shin, .Pe, .Tav, .Vav, .Tav, .Yod, .Vav],
    [.Shin, .Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Nun, .Tet, .Pe, .Vav, .Tav],
    [.Mem, .Vav, .Resh],
    [.Ayin, .Bet, .Resh]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 50 ∧ verseTotal .Hebrew v0_73 = 4952 := ⟨rfl, rfl⟩

/-- Song of Songs 5:14 (Pym 44, 3766). -/
def v0_74 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .Vav],
    [.Gimel, .Lamed, .Yod, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Mem, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Bet, .Tav, .Resh, .Shin, .Yod, .Shin],
    [.Mem, .Ayin, .Yod, .Vav],
    [.Ayin, .Shin, .Tav],
    [.Shin, .NunFinal],
    [.Mem, .Ayin, .Lamed, .Pe, .Tav],
    [.Samekh, .Pe, .Yod, .Resh, .Yod, .MemFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 44 ∧ verseTotal .Hebrew v0_74 = 3766 := ⟨rfl, rfl⟩

/-- Song of Songs 5:15 (Pym 47, 2472). -/
def v0_75 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Qof, .Yod, .Vav],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.Shin, .Shin],
    [.Mem, .Yod, .Samekh, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Pe, .Zayin],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Kaf, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Kaf, .Alef, .Resh, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 47 ∧ verseTotal .Hebrew v0_75 = 2472 := ⟨rfl, rfl⟩

/-- Song of Songs 5:16 (Pym 41, 2246). -/
def v0_76 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Vav],
    [.Mem, .Mem, .Tav, .Qof, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Vav],
    [.Mem, .Het, .Mem, .Dalet, .Yod, .MemFinal],
    [.Zayin, .He],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Vav, .Zayin, .He],
    [.Resh, .Ayin, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 41 ∧ verseTotal .Hebrew v0_76 = 2246 := ⟨rfl, rfl⟩

/-- Song of Songs 6:1 (Pym 39, 1516). -/
def v0_77 : VerseOf .Hebrew := [
    [.Alef, .Nun, .He],
    [.He, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet, .KafFinal],
    [.He, .Yod, .Pe, .He],
    [.Bet, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Nun, .He],
    [.Pe, .Nun, .He],
    [.Dalet, .Vav, .Dalet, .KafFinal],
    [.Vav, .Nun, .Bet, .Qof, .Shin, .Nun, .Vav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 39 ∧ verseTotal .Hebrew v0_77 = 1516 := ⟨rfl, rfl⟩

/-- Song of Songs 6:2 (Pym 43, 3081). -/
def v0_78 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Lamed, .Gimel, .Nun, .Vav],
    [.Lamed, .Ayin, .Resh, .Vav, .Gimel, .Vav, .Tav],
    [.He, .Bet, .Shin, .MemFinal],
    [.Lamed, .Resh, .Ayin, .Vav, .Tav],
    [.Bet, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Qof, .Tet],
    [.Shin, .Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 43 ∧ verseTotal .Hebrew v0_78 = 3081 := ⟨rfl, rfl⟩

/-- Song of Songs 6:3 (Pym 26, 1173). -/
def v0_79 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet, .Yod],
    [.Vav, .Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.Bet, .Shin, .Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 26 ∧ verseTotal .Hebrew v0_79 = 1173 := ⟨rfl, rfl⟩

/-- Song of Songs 6:4 (Pym 37, 3138). -/
def v0_80 : VerseOf .Hebrew := [
    [.Yod, .Pe, .He],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Kaf, .Tav, .Resh, .Tsadi, .He],
    [.Nun, .Alef, .Vav, .He],
    [.Kaf, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Yod, .Mem, .He],
    [.Kaf, .Nun, .Dalet, .Gimel, .Lamed, .Vav, .Tav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 37 ∧ verseTotal .Hebrew v0_80 = 3138 := ⟨rfl, rfl⟩

/-- Song of Songs 6:5 (Pym 49, 2828). -/
def v0_81 : VerseOf .Hebrew := [
    [.He, .Samekh, .Bet, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Mem, .Nun, .Gimel, .Dalet, .Yod],
    [.Shin, .He, .MemFinal],
    [.He, .Resh, .He, .Yod, .Bet, .Nun, .Yod],
    [.Shin, .Ayin, .Resh, .KafFinal],
    [.Kaf, .Ayin, .Dalet, .Resh],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Shin, .Gimel, .Lamed, .Shin, .Vav],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 49 ∧ verseTotal .Hebrew v0_81 = 2828 := ⟨rfl, rfl⟩

/-- Song of Songs 6:6 (Pym 47, 3527). -/
def v0_82 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Yod, .KafFinal],
    [.Kaf, .Ayin, .Dalet, .Resh],
    [.He, .Resh, .Het, .Lamed, .Yod, .MemFinal],
    [.Shin, .Ayin, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Resh, .Het, .Tsadi, .He],
    [.Shin, .Kaf, .Lamed, .MemFinal],
    [.Mem, .Tav, .Alef, .Yod, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .Kaf, .Lamed, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 47 ∧ verseTotal .Hebrew v0_82 = 3527 := ⟨rfl, rfl⟩

/-- Song of Songs 6:7 (Pym 22, 1855). -/
def v0_83 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Lamed, .Het],
    [.He, .Resh, .Mem, .Vav, .NunFinal],
    [.Resh, .Qof, .Tav, .KafFinal],
    [.Mem, .Bet, .Ayin, .Dalet],
    [.Lamed, .Tsadi, .Mem, .Tav, .KafFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 22 ∧ verseTotal .Hebrew v0_83 = 1855 := ⟨rfl, rfl⟩

/-- Song of Songs 6:8 (Pym 38, 3108). -/
def v0_84 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Mem, .Vav, .Tav],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 38 ∧ verseTotal .Hebrew v0_84 = 3108 := ⟨rfl, rfl⟩

/-- Song of Songs 6:9 (Pym 73, 5225). -/
def v0_85 : VerseOf .Hebrew := [
    [.Alef, .Het, .Tav],
    [.He, .Yod, .Alef],
    [.Yod, .Vav, .Nun, .Tav, .Yod],
    [.Tav, .Mem, .Tav, .Yod],
    [.Alef, .Het, .Tav],
    [.He, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .He],
    [.Bet, .Resh, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Yod, .Vav, .Lamed, .Dalet, .Tav, .He],
    [.Resh, .Alef, .Vav, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Shin, .Resh, .Vav, .He],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Lamed, .Lamed, .Vav, .He]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 73 ∧ verseTotal .Hebrew v0_85 = 5225 := ⟨rfl, rfl⟩

/-- Song of Songs 6:10 (Pym 43, 2623). -/
def v0_86 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .Alef, .Tav],
    [.He, .Nun, .Shin, .Qof, .Pe, .He],
    [.Kaf, .Mem, .Vav],
    [.Shin, .Het, .Resh],
    [.Yod, .Pe, .He],
    [.Kaf, .Lamed, .Bet, .Nun, .He],
    [.Bet, .Resh, .He],
    [.Kaf, .Het, .Mem, .He],
    [.Alef, .Yod, .Mem, .He],
    [.Kaf, .Nun, .Dalet, .Gimel, .Lamed, .Vav, .Tav]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 43 ∧ verseTotal .Hebrew v0_86 = 2623 := ⟨rfl, rfl⟩

/-- Song of Songs 6:11 (Pym 51, 3439). -/
def v0_87 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Gimel, .Nun, .Tav],
    [.Alef, .Gimel, .Vav, .Zayin],
    [.Yod, .Resh, .Dalet, .Tav, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Alef, .Bet, .Yod],
    [.He, .Nun, .Het, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.He, .Pe, .Resh, .Het, .He],
    [.He, .Gimel, .Pe, .NunFinal],
    [.He, .Nun, .Tsadi, .Vav],
    [.He, .Resh, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 51 ∧ verseTotal .Hebrew v0_87 = 3439 := ⟨rfl, rfl⟩

/-- Song of Songs 6:12 (Pym 29, 2619). -/
def v0_88 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Shin, .Mem, .Tav, .Nun, .Yod],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Nun, .Dalet, .Yod, .Bet]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 29 ∧ verseTotal .Hebrew v0_88 = 2619 := ⟨rfl, rfl⟩

/-- Song of Songs 7:1 (Pym 54, 4066). -/
def v0_89 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .Yod],
    [.Shin, .Vav, .Bet, .Yod],
    [.He, .Shin, .Vav, .Lamed, .Mem, .Yod, .Tav],
    [.Shin, .Vav, .Bet, .Yod],
    [.Shin, .Vav, .Bet, .Yod],
    [.Vav, .Nun, .Het, .Zayin, .He],
    [.Bet, .KafFinal],
    [.Mem, .He],
    [.Tav, .Het, .Zayin, .Vav],
    [.Bet, .Shin, .Vav, .Lamed, .Mem, .Yod, .Tav],
    [.Kaf, .Mem, .Het, .Lamed, .Tav],
    [.He, .Mem, .Het, .Nun, .Yod, .MemFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 54 ∧ verseTotal .Hebrew v0_89 = 4066 := ⟨rfl, rfl⟩

/-- Song of Songs 7:2 (Pym 50, 2140). -/
def v0_90 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Pe, .Vav],
    [.Pe, .Ayin, .Mem, .Yod, .KafFinal],
    [.Bet, .Nun, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Tav],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Het, .Mem, .Vav, .Qof, .Yod],
    [.Yod, .Resh, .Kaf, .Yod, .KafFinal],
    [.Kaf, .Mem, .Vav],
    [.Het, .Lamed, .Alef, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 50 ∧ verseTotal .Hebrew v0_90 = 2140 := ⟨rfl, rfl⟩

/-- Song of Songs 7:3 (Pym 44, 3048). -/
def v0_91 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Resh, .KafFinal],
    [.Alef, .Gimel, .NunFinal],
    [.He, .Samekh, .He, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Het, .Samekh, .Resh],
    [.He, .Mem, .Zayin, .Gimel],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Ayin, .Resh, .Mem, .Tav],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Samekh, .Vav, .Gimel, .He],
    [.Bet, .Shin, .Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 44 ∧ verseTotal .Hebrew v0_91 = 3048 := ⟨rfl, rfl⟩

/-- Song of Songs 7:4 (Pym 24, 2032). -/
def v0_92 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Yod],
    [.Shin, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Shin, .Nun, .Yod],
    [.Ayin, .Pe, .Resh, .Yod, .MemFinal],
    [.Tav, .Alef, .Mem, .Yod],
    [.Tsadi, .Bet, .Yod, .He]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 24 ∧ verseTotal .Hebrew v0_92 = 2032 := ⟨rfl, rfl⟩

/-- Song of Songs 7:5 (Pym 65, 4355). -/
def v0_93 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Kaf, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Shin, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Resh, .Kaf, .Vav, .Tav],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Tav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Pe, .KafFinal],
    [.Kaf, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Tsadi, .Vav, .Pe, .He],
    [.Pe, .Nun, .Yod],
    [.Dalet, .Mem, .Shin, .Qof]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 65 ∧ verseTotal .Hebrew v0_93 = 4355 := ⟨rfl, rfl⟩

/-- Song of Songs 7:6 (Pym 40, 2859). -/
def v0_94 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Dalet, .Lamed, .Tav],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Kaf, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Bet, .Resh, .He, .Tet, .Yod, .MemFinal]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 40 ∧ verseTotal .Hebrew v0_94 = 2859 := ⟨rfl, rfl⟩

/-- Song of Songs 7:7 (Pym 25, 1750). -/
def v0_95 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Pe, .Yod, .Tav],
    [.Vav, .Mem, .He],
    [.Nun, .Ayin, .Mem, .Tav],
    [.Alef, .He, .Bet, .He],
    [.Bet, .Tav, .Ayin, .Nun, .Vav, .Gimel, .Yod, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 25 ∧ verseTotal .Hebrew v0_95 = 1750 := ⟨rfl, rfl⟩

/-- Song of Songs 7:8 (Pym 28, 3220). -/
def v0_96 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Qof, .Vav, .Mem, .Tav, .KafFinal],
    [.Dalet, .Mem, .Tav, .He],
    [.Lamed, .Tav, .Mem, .Resh],
    [.Vav, .Shin, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Alef, .Shin, .Kaf, .Lamed, .Vav, .Tav]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 28 ∧ verseTotal .Hebrew v0_96 = 3220 := ⟨rfl, rfl⟩

/-- Song of Songs 7:9 (Pym 60, 3884). -/
def v0_97 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Ayin, .Lamed, .He],
    [.Bet, .Tav, .Mem, .Resh],
    [.Alef, .Het, .Zayin, .He],
    [.Bet, .Samekh, .Nun, .Samekh, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Nun, .Alef],
    [.Shin, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Kaf, .Lamed, .Vav, .Tav],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Vav, .Resh, .Yod, .Het],
    [.Alef, .Pe, .KafFinal],
    [.Kaf, .Tav, .Pe, .Vav, .Het, .Yod, .MemFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 60 ∧ verseTotal .Hebrew v0_97 = 3884 := ⟨rfl, rfl⟩

/-- Song of Songs 7:10 (Pym 41, 2125). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Het, .Kaf, .KafFinal],
    [.Kaf, .Yod, .Yod, .NunFinal],
    [.He, .Tet, .Vav, .Bet],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Lamed, .Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Dalet, .Vav, .Bet, .Bet],
    [.Shin, .Pe, .Tav, .Yod],
    [.Yod, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 41 ∧ verseTotal .Hebrew v0_98 = 2125 := ⟨rfl, rfl⟩

/-- Song of Songs 7:11 (Pym 18, 1443). -/
def v0_99 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet, .Yod],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Tav, .Shin, .Vav, .Qof, .Tav, .Vav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 18 ∧ verseTotal .Hebrew v0_99 = 1443 := ⟨rfl, rfl⟩

/-- Song of Songs 7:12 (Pym 25, 1031). -/
def v0_100 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .He],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Nun, .Tsadi, .Alef],
    [.He, .Shin, .Dalet, .He],
    [.Nun, .Lamed, .Yod, .Nun, .He],
    [.Bet, .Kaf, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 25 ∧ verseTotal .Hebrew v0_100 = 1031 := ⟨rfl, rfl⟩

/-- Song of Songs 7:13 (Pym 57, 4052). -/
def v0_101 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Kaf, .Yod, .Mem, .He],
    [.Lamed, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .MemFinal],
    [.Pe, .Resh, .Het, .He],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Pe, .Tav, .Het],
    [.He, .Samekh, .Mem, .Dalet, .Resh],
    [.He, .Nun, .Tsadi, .Vav],
    [.He, .Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Dalet, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 57 ∧ verseTotal .Hebrew v0_101 = 4052 := ⟨rfl, rfl⟩

/-- Song of Songs 7:14 (Pym 53, 3120). -/
def v0_102 : VerseOf .Hebrew := [
    [.He, .Dalet, .Vav, .Dalet, .Alef, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Resh, .Yod, .Het],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Tav, .Het, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Yod, .Shin, .Nun, .Yod, .MemFinal],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Tsadi, .Pe, .Nun, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 53 ∧ verseTotal .Hebrew v0_102 = 3120 := ⟨rfl, rfl⟩

/-- Song of Songs 8:1 (Pym 45, 1954). -/
def v0_103 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .Nun, .KafFinal],
    [.Kaf, .Alef, .Het],
    [.Lamed, .Yod],
    [.Yod, .Vav, .Nun, .Qof],
    [.Shin, .Dalet, .Yod],
    [.Alef, .Mem, .Yod],
    [.Alef, .Mem, .Tsadi, .Alef, .KafFinal],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Alef, .Shin, .Qof, .KafFinal],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Zayin, .Vav],
    [.Lamed, .Yod]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 45 ∧ verseTotal .Hebrew v0_103 = 1954 := ⟨rfl, rfl⟩

/-- Song of Songs 8:2 (Pym 45, 2525). -/
def v0_104 : VerseOf .Hebrew := [
    [.Alef, .Nun, .He, .Gimel, .KafFinal],
    [.Alef, .Bet, .Yod, .Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Mem, .Yod],
    [.Tav, .Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Alef, .Shin, .Qof, .KafFinal],
    [.Mem, .Yod, .Yod, .NunFinal],
    [.He, .Resh, .Qof, .Het],
    [.Mem, .Ayin, .Samekh, .Yod, .Samekh],
    [.Resh, .Mem, .Nun, .Yod]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 45 ∧ verseTotal .Hebrew v0_104 = 2525 := ⟨rfl, rfl⟩

/-- Song of Songs 8:3 (Pym 24, 2388). -/
def v0_105 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Tav, .Het, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Tav, .Het, .Bet, .Qof, .Nun, .Yod]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 24 ∧ verseTotal .Hebrew v0_105 = 2388 := ⟨rfl, rfl⟩

/-- Song of Songs 8:4 (Pym 49, 5321). -/
def v0_106 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .He],
    [.Tav, .Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Mem, .He],
    [.Tav, .Ayin, .Resh, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Bet, .He],
    [.Ayin, .Dalet],
    [.Shin, .Tav, .Het, .Pe, .TsadiFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 49 ∧ verseTotal .Hebrew v0_106 = 5321 := ⟨rfl, rfl⟩

/-- Song of Songs 8:5 (Pym 65, 6176). -/
def v0_107 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Tav, .Resh, .Pe, .Qof, .Tav],
    [.Ayin, .Lamed],
    [.Dalet, .Vav, .Dalet, .He],
    [.Tav, .Het, .Tav],
    [.He, .Tav, .Pe, .Vav, .Het],
    [.Ayin, .Vav, .Resh, .Resh, .Tav, .Yod, .KafFinal],
    [.Shin, .Mem, .He],
    [.Het, .Bet, .Lamed, .Tav, .KafFinal],
    [.Alef, .Mem, .KafFinal],
    [.Shin, .Mem, .He],
    [.Het, .Bet, .Lamed, .He],
    [.Yod, .Lamed, .Dalet, .Tav, .KafFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 65 ∧ verseTotal .Hebrew v0_107 = 6176 := ⟨rfl, rfl⟩

/-- Song of Songs 8:6 (Pym 70, 5660). -/
def v0_108 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Mem, .Nun, .Yod],
    [.Kaf, .Het, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .KafFinal],
    [.Kaf, .Het, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Zayin, .Resh, .Vav, .Ayin, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .He],
    [.Kaf, .Mem, .Vav, .Tav],
    [.Alef, .He, .Bet, .He],
    [.Qof, .Shin, .He],
    [.Kaf, .Shin, .Alef, .Vav, .Lamed],
    [.Qof, .Nun, .Alef, .He],
    [.Resh, .Shin, .Pe, .Yod, .He],
    [.Resh, .Shin, .Pe, .Yod],
    [.Alef, .Shin],
    [.Shin, .Lamed, .He, .Bet, .Tav],
    [.Yod, .He]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 70 ∧ verseTotal .Hebrew v0_108 = 5660 := ⟨rfl, rfl⟩

/-- Song of Songs 8:7 (Pym 74, 4269). -/
def v0_109 : VerseOf .Hebrew := [
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .Kaf, .Bet, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Bet, .He],
    [.Vav, .Nun, .He, .Resh, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Tet, .Pe, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Alef, .He, .Bet, .He],
    [.Bet, .Vav, .Zayin],
    [.Yod, .Bet, .Vav, .Zayin, .Vav],
    [.Lamed, .Vav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 74 ∧ verseTotal .Hebrew v0_109 = 4269 := ⟨rfl, rfl⟩

/-- Song of Songs 8:8 (Pym 44, 2667). -/
def v0_110 : VerseOf .Hebrew := [
    [.Alef, .Het, .Vav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Qof, .Tet, .Nun, .He],
    [.Vav, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Het, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Yod, .Dalet, .Bet, .Resh],
    [.Bet, .He]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 44 ∧ verseTotal .Hebrew v0_110 = 2667 := ⟨rfl, rfl⟩

/-- Song of Songs 8:9 (Pym 47, 2327). -/
def v0_111 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Vav, .Mem, .He],
    [.He, .Yod, .Alef],
    [.Nun, .Bet, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Tet, .Yod, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .MemFinal],
    [.Dalet, .Lamed, .Tav],
    [.He, .Yod, .Alef],
    [.Nun, .Tsadi, .Vav, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Vav, .Het],
    [.Alef, .Resh, .Zayin]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 47 ∧ verseTotal .Hebrew v0_111 = 2327 := ⟨rfl, rfl⟩

/-- Song of Songs 8:10 (Pym 41, 2467). -/
def v0_112 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Het, .Vav, .Mem, .He],
    [.Vav, .Shin, .Dalet, .Yod],
    [.Kaf, .Mem, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Zayin],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Mem, .Vav, .Tsadi, .Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 41 ∧ verseTotal .Hebrew v0_112 = 2467 := ⟨rfl, rfl⟩

/-- Song of Songs 8:11 (Pym 51, 3288). -/
def v0_113 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .MemFinal],
    [.He, .Yod, .He],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Resh, .MemFinal],
    [.Lamed, .Nun, .Tet, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Bet, .Alef],
    [.Bet, .Pe, .Resh, .Yod, .Vav],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 51 ∧ verseTotal .Hebrew v0_113 = 3288 := ⟨rfl, rfl⟩

/-- Song of Songs 8:12 (Pym 39, 2854). -/
def v0_114 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Mem, .Yod],
    [.Shin, .Lamed, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .PeFinal],
    [.Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Lamed, .Nun, .Tet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .Vav]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 39 ∧ verseTotal .Hebrew v0_114 = 2854 := ⟨rfl, rfl⟩

/-- Song of Songs 8:13 (Pym 36, 2271). -/
def v0_115 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .Shin, .Bet, .Tav],
    [.Bet, .Gimel, .Nun, .Yod, .MemFinal],
    [.Het, .Bet, .Resh, .Yod, .MemFinal],
    [.Mem, .Qof, .Shin, .Yod, .Bet, .Yod, .MemFinal],
    [.Lamed, .Qof, .Vav, .Lamed, .KafFinal],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 36 ∧ verseTotal .Hebrew v0_115 = 2271 := ⟨rfl, rfl⟩

/-- Song of Songs 8:14 (Pym 39, 1661). -/
def v0_116 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Het],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Vav, .Dalet, .Mem, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Tsadi, .Bet, .Yod],
    [.Alef, .Vav],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.He, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 39 ∧ verseTotal .Hebrew v0_116 = 1661 := ⟨rfl, rfl⟩
