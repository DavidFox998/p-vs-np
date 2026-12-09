/-!
# The Tapestry — Tanakh 04-Num, part 2 of 4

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


/-- Numbers 10:17 (Pym 40, 2743). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Resh, .Dalet],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Nun, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 40 ∧ verseTotal .Hebrew v1_0 = 2743 := ⟨rfl, rfl⟩

/-- Numbers 10:18 (Pym 43, 2263). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Ayin],
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Tsadi, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Shin, .Dalet, .Yod, .Alef, .Vav, .Resh]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 43 ∧ verseTotal .Hebrew v1_1 = 2263 := ⟨rfl, rfl⟩

/-- Numbers 10:19 (Pym 32, 1864). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Shin, .Dalet, .Yod]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 32 ∧ verseTotal .Hebrew v1_2 = 1864 := ⟨rfl, rfl⟩

/-- Numbers 10:20 (Pym 26, 666). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Alef, .Lamed, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Ayin, .Vav, .Alef, .Lamed]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 26 ∧ verseTotal .Hebrew v1_3 = 666 := ⟨rfl, rfl⟩

/-- Numbers 10:21 (Pym 38, 2662). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Ayin, .Vav],
    [.He, .Qof, .He, .Tav, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Vav, .He, .Qof, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .MemFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 38 ∧ verseTotal .Hebrew v1_4 = 2662 := ⟨rfl, rfl⟩

/-- Numbers 10:22 (Pym 46, 2125). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Ayin],
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 46 ∧ verseTotal .Hebrew v1_5 = 2125 := ⟨rfl, rfl⟩

/-- Numbers 10:23 (Pym 30, 1261). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Gimel, .Mem, .Lamed, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Pe, .Dalet, .He],
    [.Tsadi, .Vav, .Resh]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 30 ∧ verseTotal .Hebrew v1_6 = 1261 := ⟨rfl, rfl⟩

/-- Numbers 10:24 (Pym 30, 729). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Bet, .Yod, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Ayin, .Vav, .Nun, .Yod]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 30 ∧ verseTotal .Hebrew v1_7 = 729 := ⟨rfl, rfl⟩

/-- Numbers 10:25 (Pym 55, 2756). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Ayin],
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Mem, .Alef, .Samekh, .PeFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .Tav],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Alef, .Het, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 55 ∧ verseTotal .Hebrew v1_8 = 2756 := ⟨rfl, rfl⟩

/-- Numbers 10:26 (Pym 27, 1402). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Ayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Resh, .NunFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 27 ∧ verseTotal .Hebrew v1_9 = 1402 := ⟨rfl, rfl⟩

/-- Numbers 10:27 (Pym 28, 1406). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Het, .Yod, .Resh, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Yod, .Nun, .NunFinal]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 28 ∧ verseTotal .Hebrew v1_10 = 1406 := ⟨rfl, rfl⟩

/-- Numbers 10:28 (Pym 26, 1534). -/
def v1_11 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Samekh, .Ayin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 26 ∧ verseTotal .Hebrew v1_11 = 1534 := ⟨rfl, rfl⟩

/-- Numbers 10:29 (Pym 101, 5768). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Het, .Bet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Yod],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Nun, .Samekh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .He, .Tet, .Bet, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Tet, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 101 ∧ verseTotal .Hebrew v1_12 = 5768 := ⟨rfl, rfl⟩

/-- Numbers 10:30 (Pym 36, 1367). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .Yod],
    [.Alef, .Lamed, .KafFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 36 ∧ verseTotal .Hebrew v1_13 = 1367 := ⟨rfl, rfl⟩

/-- Numbers 10:31 (Pym 51, 3448). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Het, .Nun, .Tav, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 51 ∧ verseTotal .Hebrew v1_14 = 3448 := ⟨rfl, rfl⟩

/-- Numbers 10:32 (Pym 49, 1599). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .He, .Yod, .He],
    [.He, .Tet, .Vav, .Bet],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .He, .Tet, .Bet, .Nun, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 49 ∧ verseTotal .Hebrew v1_15 = 1599 := ⟨rfl, rfl⟩

/-- Numbers 10:33 (Pym 68, 5247). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .He, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Samekh, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Nun, .Vav, .Het, .He]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 68 ∧ verseTotal .Hebrew v1_16 = 5247 := ⟨rfl, rfl⟩

/-- Numbers 10:34 (Pym 29, 873). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Bet, .Nun, .Samekh, .Ayin, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 29 ∧ verseTotal .Hebrew v1_17 = 873 := ⟨rfl, rfl⟩

/-- Numbers 10:35 (Pym 54, 2236). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Nun, .Samekh, .Ayin],
    [.He, .Alef, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Pe, .Tsadi, .Vav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Mem, .Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 54 ∧ verseTotal .Hebrew v1_18 = 2236 := ⟨rfl, rfl⟩

/-- Numbers 10:36 (Pym 31, 1933). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Het, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Bet, .Bet, .Vav, .Tav],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 31 ∧ verseTotal .Hebrew v1_19 = 1933 := ⟨rfl, rfl⟩

/-- Numbers 11:1 (Pym 69, 3695). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Mem, .Tav, .Alef, .Nun, .Nun, .Yod, .MemFinal],
    [.Resh, .Ayin],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .Vav],
    [.Vav, .Tav, .Bet, .Ayin, .Resh],
    [.Bet, .MemFinal],
    [.Alef, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 69 ∧ verseTotal .Hebrew v1_20 = 3695 := ⟨rfl, rfl⟩

/-- Numbers 11:2 (Pym 36, 2907). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Shin, .Qof, .Ayin],
    [.He, .Alef, .Shin]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 36 ∧ verseTotal .Hebrew v1_21 = 2907 := ⟨rfl, rfl⟩

/-- Numbers 11:3 (Pym 35, 2218). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Tav, .Bet, .Ayin, .Resh, .He],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Resh, .He],
    [.Bet, .MemFinal],
    [.Alef, .Shin],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 35 ∧ verseTotal .Hebrew v1_22 = 2218 := ⟨rfl, rfl⟩

/-- Numbers 11:4 (Pym 61, 3879). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Samekh, .Pe, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.He, .Tav, .Alef, .Vav, .Vav],
    [.Tav, .Alef, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Bet, .Shin, .Resh]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 61 ∧ verseTotal .Hebrew v1_23 = 3879 := ⟨rfl, rfl⟩

/-- Numbers 11:5 (Pym 71, 5234). -/
def v1_24 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Gimel, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Alef, .Kaf, .Lamed],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Het, .Nun, .MemFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Shin, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Tsadi, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Tsadi, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 71 ∧ verseTotal .Hebrew v1_24 = 5234 := ⟨rfl, rfl⟩

/-- Numbers 11:6 (Pym 33, 2159). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Yod, .Bet, .Shin, .He],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Mem, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 33 ∧ verseTotal .Hebrew v1_25 = 2159 := ⟨rfl, rfl⟩

/-- Numbers 11:7 (Pym 27, 758). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .NunFinal],
    [.Kaf, .Zayin, .Resh, .Ayin],
    [.Gimel, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Yod, .Nun, .Vav],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.He, .Bet, .Dalet, .Lamed, .Het]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 27 ∧ verseTotal .Hebrew v1_26 = 758 := ⟨rfl, rfl⟩

/-- Numbers 11:8 (Pym 71, 4147). -/
def v1_27 : VerseOf .Hebrew := [
    [.Shin, .Tet, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Qof, .Tet, .Vav],
    [.Vav, .Tet, .Het, .Nun, .Vav],
    [.Bet, .Resh, .Het, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Dalet, .Kaf, .Vav],
    [.Bet, .Mem, .Dalet, .Kaf, .He],
    [.Vav, .Bet, .Shin, .Lamed, .Vav],
    [.Bet, .Pe, .Resh, .Vav, .Resh],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Gimel, .Vav, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Tet, .Ayin, .Mem, .Vav],
    [.Kaf, .Tet, .Ayin, .MemFinal],
    [.Lamed, .Shin, .Dalet],
    [.He, .Shin, .Mem, .NunFinal]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 71 ∧ verseTotal .Hebrew v1_27 = 4147 := ⟨rfl, rfl⟩

/-- Numbers 11:9 (Pym 29, 1364). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Dalet, .Tav],
    [.He, .Tet, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Yod, .Resh, .Dalet],
    [.He, .Mem, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 29 ∧ verseTotal .Hebrew v1_28 = 1364 := ⟨rfl, rfl⟩

/-- Numbers 11:10 (Pym 59, 4198). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Kaf, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Tav, .Het],
    [.Alef, .He, .Lamed, .Vav],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Resh, .Ayin]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 59 ∧ verseTotal .Hebrew v1_29 = 4198 := ⟨rfl, rfl⟩

/-- Numbers 11:11 (Pym 64, 3817). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .He],
    [.He, .Resh, .Ayin, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Alef],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 64 ∧ verseTotal .Hebrew v1_30 = 3817 := ⟨rfl, rfl⟩

/-- Numbers 11:12 (Pym 89, 6466). -/
def v1_31 : VerseOf .Hebrew := [
    [.He, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Alef, .He, .Vav],
    [.Bet, .Het, .Yod, .Qof, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef],
    [.He, .Alef, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Nun, .Qof],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 89 ∧ verseTotal .Hebrew v1_31 = 6466 := ⟨rfl, rfl⟩

/-- Numbers 11:13 (Pym 49, 3289). -/
def v1_32 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Kaf, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .He],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Shin, .Resh],
    [.Vav, .Nun, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 49 ∧ verseTotal .Hebrew v1_32 = 3289 := ⟨rfl, rfl⟩

/-- Numbers 11:14 (Pym 37, 1725). -/
def v1_33 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 37 ∧ verseTotal .Hebrew v1_33 = 1725 := ⟨rfl, rfl⟩

/-- Numbers 11:15 (Pym 50, 3163). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .Kaf, .He],
    [.Alef, .Tav],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.He, .Resh, .Gimel, .Nun, .Yod],
    [.Nun, .Alef],
    [.He, .Resh, .Gimel],
    [.Alef, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .Alef, .He],
    [.Bet, .Resh, .Ayin, .Tav, .Yod]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 50 ∧ verseTotal .Hebrew v1_34 = 3163 := ⟨rfl, rfl⟩

/-- Numbers 11:16 (Pym 91, 6360). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Samekh, .Pe, .He],
    [.Lamed, .Yod],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.He, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 91 ∧ verseTotal .Hebrew v1_35 = 6360 := ⟨rfl, rfl⟩

/-- Numbers 11:17 (Pym 74, 6552). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Tav, .Yod],
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Lamed, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Resh, .Vav, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Mem, .Shin, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Alef, .Tav, .He],
    [.Lamed, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 74 ∧ verseTotal .Hebrew v1_36 = 6552 := ⟨rfl, rfl⟩

/-- Numbers 11:18 (Pym 94, 6559). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Tav, .Alef, .Mem, .Resh],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Mem, .Het, .Resh],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 94 ∧ verseTotal .Hebrew v1_37 = 6559 := ⟨rfl, rfl⟩

/-- Numbers 11:19 (Pym 55, 2665). -/
def v1_38 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Het, .Mem, .Shin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Resh, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 55 ∧ verseTotal .Hebrew v1_38 = 2665 := ⟨rfl, rfl⟩

/-- Numbers 11:20 (Pym 88, 5235). -/
def v1_39 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Het, .Dalet, .Shin],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Alef, .Pe, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Zayin, .Resh, .Alef],
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .Tav, .Bet, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Yod, .Tsadi, .Alef, .Nun, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 88 ∧ verseTotal .Hebrew v1_39 = 5235 := ⟨rfl, rfl⟩

/-- Numbers 11:21 (Pym 65, 5566). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Mem, .Resh, .Tav],
    [.Bet, .Shin, .Resh],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Het, .Dalet, .Shin],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 65 ∧ verseTotal .Hebrew v1_40 = 5566 := ⟨rfl, rfl⟩

/-- Numbers 11:22 (Pym 48, 2070). -/
def v1_41 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Yod, .Shin, .Het, .Tet],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Alef],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 48 ∧ verseTotal .Hebrew v1_41 = 2070 := ⟨rfl, rfl⟩

/-- Numbers 11:23 (Pym 45, 3198). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Qof, .Tsadi, .Resh],
    [.Ayin, .Tav, .He],
    [.Tav, .Resh, .Alef, .He],
    [.He, .Yod, .Qof, .Resh, .KafFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 45 ∧ verseTotal .Hebrew v1_42 = 3198 := ⟨rfl, rfl⟩

/-- Numbers 11:24 (Pym 65, 3761). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Tav],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 65 ∧ verseTotal .Hebrew v1_43 = 3761 := ⟨rfl, rfl⟩

/-- Numbers 11:25 (Pym 90, 4418). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Tsadi, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Resh, .Vav, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Nun, .Vav, .Het],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Vav]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 90 ∧ verseTotal .Hebrew v1_44 = 4418 := ⟨rfl, rfl⟩

/-- Numbers 11:26 (Pym 87, 4693). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Resh, .Vav],
    [.Shin, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Lamed, .Dalet, .Dalet],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Mem, .Yod, .Dalet, .Dalet],
    [.Vav, .Tav, .Nun, .Het],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .He, .Mem, .He],
    [.Bet, .Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.He, .Alef, .He, .Lamed, .He],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef, .Vav],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 87 ∧ verseTotal .Hebrew v1_45 = 4693 := ⟨rfl, rfl⟩

/-- Numbers 11:27 (Pym 42, 2037). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Dalet, .Dalet],
    [.Vav, .Mem, .Yod, .Dalet, .Dalet],
    [.Mem, .Tav, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 42 ∧ verseTotal .Hebrew v1_46 = 2037 := ⟨rfl, rfl⟩

/-- Numbers 11:28 (Pym 43, 2994). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Mem, .Shin, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Mem, .Bet, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Kaf, .Lamed, .Alef, .MemFinal]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 43 ∧ verseTotal .Hebrew v1_47 = 2994 := ⟨rfl, rfl⟩

/-- Numbers 11:29 (Pym 60, 3387). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Shin, .He],
    [.He, .Mem, .Qof, .Nun, .Alef],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod],
    [.Vav, .Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 60 ∧ verseTotal .Hebrew v1_48 = 3387 := ⟨rfl, rfl⟩

/-- Numbers 11:30 (Pym 28, 1367). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 28 ∧ verseTotal .Hebrew v1_49 = 1367 := ⟨rfl, rfl⟩

/-- Numbers 11:31 (Pym 85, 4254). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Nun, .Samekh, .Ayin],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Gimel, .Zayin],
    [.Shin, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .Shin],
    [.Ayin, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .Dalet, .Resh, .KafFinal],
    [.Yod, .Vav, .MemFinal],
    [.Kaf, .He],
    [.Vav, .Kaf, .Dalet, .Resh, .KafFinal],
    [.Yod, .Vav, .MemFinal],
    [.Kaf, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Kaf, .Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 85 ∧ verseTotal .Hebrew v1_50 = 4254 := ⟨rfl, rfl⟩

/-- Numbers 11:32 (Pym 90, 4718). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.He, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Vav],
    [.He, .Mem, .Mem, .Ayin, .Yod, .Tet],
    [.Alef, .Samekh, .PeFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tet, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Tet, .Vav, .Het],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 90 ∧ verseTotal .Hebrew v1_51 = 4718 := ⟨rfl, rfl⟩

/-- Numbers 11:33 (Pym 56, 2918). -/
def v1_52 : VerseOf .Hebrew := [
    [.He, .Bet, .Shin, .Resh],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Vav, .Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Resh, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 56 ∧ verseTotal .Hebrew v1_52 = 2918 := ⟨rfl, rfl⟩

/-- Numbers 11:34 (Pym 48, 4087). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Qof, .Bet, .Resh, .Vav, .Tav],
    [.He, .Tav, .Alef, .Vav, .He],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Mem, .Tav, .Alef, .Vav, .Yod, .MemFinal]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 48 ∧ verseTotal .Hebrew v1_53 = 4087 := ⟨rfl, rfl⟩

/-- Numbers 11:35 (Pym 34, 2913). -/
def v1_54 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Bet, .Resh, .Vav, .Tav],
    [.He, .Tav, .Alef, .Vav, .He],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Het, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 34 ∧ verseTotal .Hebrew v1_54 = 2913 := ⟨rfl, rfl⟩

/-- Numbers 12:1 (Pym 51, 4911). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Bet, .Mem, .Shin, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Shin, .He],
    [.He, .Kaf, .Shin, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Kaf, .Yod],
    [.Alef, .Shin, .He],
    [.Kaf, .Shin, .Yod, .Tav],
    [.Lamed, .Qof, .Het]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 51 ∧ verseTotal .Hebrew v1_55 = 4911 := ⟨rfl, rfl⟩

/-- Numbers 12:2 (Pym 42, 1963). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Resh, .Qof],
    [.Alef, .KafFinal],
    [.Bet, .Mem, .Shin, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Alef],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 42 ∧ verseTotal .Hebrew v1_56 = 1963 := ⟨rfl, rfl⟩

/-- Numbers 12:3 (Pym 34, 1774). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Mem, .Shin, .He],
    [.Ayin, .Nun, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 34 ∧ verseTotal .Hebrew v1_57 = 1774 := ⟨rfl, rfl⟩

/-- Numbers 12:4 (Pym 60, 4357). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Tsadi, .Alef, .Vav],
    [.Shin, .Lamed, .Shin, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Shin, .Lamed, .Shin, .Tav, .MemFinal]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 60 ∧ verseTotal .Hebrew v1_58 = 4357 := ⟨rfl, rfl⟩

/-- Numbers 12:5 (Pym 52, 2584). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 52 ∧ verseTotal .Hebrew v1_59 = 2584 := ⟨rfl, rfl⟩

/-- Numbers 12:6 (Pym 56, 2237). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Bet, .Yod, .Alef, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav, .Vav, .Dalet, .Ayin],
    [.Bet, .Het, .Lamed, .Vav, .MemFinal],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Bet, .Vav]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 56 ∧ verseTotal .Hebrew v1_60 = 2237 := ⟨rfl, rfl⟩

/-- Numbers 12:7 (Pym 25, 1159). -/
def v1_61 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Mem, .Shin, .He],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Yod],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 25 ∧ verseTotal .Hebrew v1_61 = 1159 := ⟨rfl, rfl⟩

/-- Numbers 12:8 (Pym 63, 3561). -/
def v1_62 : VerseOf .Hebrew := [
    [.Pe, .He],
    [.Alef, .Lamed],
    [.Pe, .He],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Bet, .Vav],
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Het, .Yod, .Dalet, .Tav],
    [.Vav, .Tav, .Mem, .Nun, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Yod, .Tet],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Tav, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Bet, .Dalet, .Yod],
    [.Bet, .Mem, .Shin, .He]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 63 ∧ verseTotal .Hebrew v1_62 = 3561 := ⟨rfl, rfl⟩

/-- Numbers 12:9 (Pym 16, 439). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 16 ∧ verseTotal .Hebrew v1_63 = 439 := ⟨rfl, rfl⟩

/-- Numbers 12:10 (Pym 54, 3720). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Nun, .NunFinal],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Ayin, .Tav],
    [.Kaf, .Shin, .Lamed, .Gimel],
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Ayin, .Tav]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 54 ∧ verseTotal .Hebrew v1_64 = 3720 := ⟨rfl, rfl⟩

/-- Numbers 12:11 (Pym 54, 3957). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Shin, .Tav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Vav, .Alef, .Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 54 ∧ verseTotal .Hebrew v1_65 = 3957 := ⟨rfl, rfl⟩

/-- Numbers 12:12 (Pym 37, 2975). -/
def v1_66 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .He, .Yod],
    [.Kaf, .Mem, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Het, .Tsadi, .Yod],
    [.Bet, .Shin, .Resh, .Vav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 37 ∧ verseTotal .Hebrew v1_66 = 2975 := ⟨rfl, rfl⟩

/-- Numbers 12:13 (Pym 29, 1398). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Resh, .Pe, .Alef],
    [.Nun, .Alef],
    [.Lamed, .He]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 29 ∧ verseTotal .Hebrew v1_67 = 1398 := ⟨rfl, rfl⟩

/-- Numbers 12:14 (Pym 74, 5416). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Bet, .Yod, .He],
    [.Yod, .Resh, .Qof],
    [.Yod, .Resh, .Qof],
    [.Bet, .Pe, .Nun, .Yod, .He],
    [.He, .Lamed, .Alef],
    [.Tav, .Kaf, .Lamed, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Samekh, .Gimel, .Resh],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Alef, .Het, .Resh],
    [.Tav, .Alef, .Samekh, .PeFinal]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 74 ∧ verseTotal .Hebrew v1_68 = 5416 := ⟨rfl, rfl⟩

/-- Numbers 12:15 (Pym 45, 2950). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Samekh, .Gimel, .Resh],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Alef, .Samekh, .PeFinal],
    [.Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 45 ∧ verseTotal .Hebrew v1_69 = 2950 := ⟨rfl, rfl⟩

/-- Numbers 12:16 (Pym 31, 1919). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 31 ∧ verseTotal .Hebrew v1_70 = 1919 := ⟨rfl, rfl⟩

/-- Numbers 13:1 (Pym 18, 895). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 18 ∧ verseTotal .Hebrew v1_71 = 895 := ⟨rfl, rfl⟩

/-- Numbers 13:2 (Pym 77, 6341). -/
def v1_72 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Tav, .Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 77 ∧ verseTotal .Hebrew v1_72 = 6341 := ⟨rfl, rfl⟩

/-- Numbers 13:3 (Pym 51, 3628). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .He],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 51 ∧ verseTotal .Hebrew v1_73 = 3628 := ⟨rfl, rfl⟩

/-- Numbers 13:4 (Pym 28, 1872). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Vav, .Resh]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 28 ∧ verseTotal .Hebrew v1_74 = 1872 := ⟨rfl, rfl⟩

/-- Numbers 13:5 (Pym 18, 1215). -/
def v1_75 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh, .Yod]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 18 ∧ verseTotal .Hebrew v1_75 = 1215 := ⟨rfl, rfl⟩

/-- Numbers 13:6 (Pym 18, 363). -/
def v1_76 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 18 ∧ verseTotal .Hebrew v1_76 = 363 := ⟨rfl, rfl⟩

/-- Numbers 13:7 (Pym 19, 1166). -/
def v1_77 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 19 ∧ verseTotal .Hebrew v1_77 = 1166 := ⟨rfl, rfl⟩

/-- Numbers 13:8 (Pym 18, 954). -/
def v1_78 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 18 ∧ verseTotal .Hebrew v1_78 = 954 := ⟨rfl, rfl⟩

/-- Numbers 13:9 (Pym 19, 704). -/
def v1_79 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Pe, .Lamed, .Tet, .Yod],
    [.Bet, .NunFinal],
    [.Resh, .Pe, .Vav, .Alef]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 19 ∧ verseTotal .Hebrew v1_79 = 704 := ⟨rfl, rfl⟩

/-- Numbers 13:10 (Pym 20, 359). -/
def v1_80 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Gimel, .Dalet, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Samekh, .Vav, .Dalet, .Yod]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 20 ∧ verseTotal .Hebrew v1_80 = 359 := ⟨rfl, rfl⟩

/-- Numbers 13:11 (Pym 25, 924). -/
def v1_81 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Gimel, .Dalet, .Yod],
    [.Bet, .NunFinal],
    [.Samekh, .Vav, .Samekh, .Yod]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 25 ∧ verseTotal .Hebrew v1_81 = 924 := ⟨rfl, rfl⟩

/-- Numbers 13:12 (Pym 17, 424). -/
def v1_82 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Dalet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Gimel, .Mem, .Lamed, .Yod]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 17 ∧ verseTotal .Hebrew v1_82 = 424 := ⟨rfl, rfl⟩

/-- Numbers 13:13 (Pym 18, 1404). -/
def v1_83 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Tav, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 18 ∧ verseTotal .Hebrew v1_83 = 1404 := ⟨rfl, rfl⟩

/-- Numbers 13:14 (Pym 19, 932). -/
def v1_84 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Nun, .Het, .Bet, .Yod],
    [.Bet, .NunFinal],
    [.Vav, .Pe, .Samekh, .Yod]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 19 ∧ verseTotal .Hebrew v1_84 = 932 := ⟨rfl, rfl⟩

/-- Numbers 13:15 (Pym 16, 254). -/
def v1_85 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Gimel, .Alef, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Mem, .Kaf, .Yod]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 16 ∧ verseTotal .Hebrew v1_85 = 254 := ⟨rfl, rfl⟩

/-- Numbers 13:16 (Pym 55, 5327). -/
def v1_86 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Lamed, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 55 ∧ verseTotal .Hebrew v1_86 = 5327 := ⟨rfl, rfl⟩

/-- Numbers 13:17 (Pym 53, 4333). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Zayin, .He],
    [.Bet, .Nun, .Gimel, .Bet],
    [.Vav, .Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .He, .Resh]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 53 ∧ verseTotal .Hebrew v1_87 = 4333 := ⟨rfl, rfl⟩

/-- Numbers 13:18 (Pym 53, 3166). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Het, .Zayin, .Qof],
    [.He, .Vav, .Alef],
    [.He, .Resh, .Pe, .He],
    [.He, .Mem, .Ayin, .Tet],
    [.He, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Resh, .Bet]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 53 ∧ verseTotal .Hebrew v1_88 = 3166 := ⟨rfl, rfl⟩

/-- Numbers 13:19 (Pym 69, 3383). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .He],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Mem, .He],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .He, .Nun, .He],
    [.He, .Bet, .Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Bet, .Mem, .Bet, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 69 ∧ verseTotal .Hebrew v1_89 = 3383 := ⟨rfl, rfl⟩

/-- Numbers 13:20 (Pym 73, 4353). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Shin, .Mem, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Resh, .Zayin, .He],
    [.He, .Yod, .Shin],
    [.Bet, .He],
    [.Ayin, .TsadiFinal],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Vav, .He, .Tav, .Het, .Zayin, .Qof, .Tav, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Mem, .Pe, .Resh, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 73 ∧ verseTotal .Hebrew v1_90 = 4353 := ⟨rfl, rfl⟩

/-- Numbers 13:21 (Pym 34, 2632). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Tav, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal],
    [.Ayin, .Dalet],
    [.Resh, .Het, .Bet],
    [.Lamed, .Bet, .Alef],
    [.Het, .Mem, .Tav]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 34 ∧ verseTotal .Hebrew v1_91 = 2632 := ⟨rfl, rfl⟩

/-- Numbers 13:22 (Pym 75, 4689). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Gimel, .Bet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Het, .Yod, .Mem, .NunFinal],
    [.Shin, .Shin, .Yod],
    [.Vav, .Tav, .Lamed, .Mem, .Yod],
    [.Yod, .Lamed, .Yod, .Dalet, .Yod],
    [.He, .Ayin, .Nun, .Qof],
    [.Vav, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Nun, .Bet, .Nun, .Tav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tsadi, .Ayin, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 75 ∧ verseTotal .Hebrew v1_92 = 4689 := ⟨rfl, rfl⟩

/-- Numbers 13:23 (Pym 75, 4196). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Alef, .Shin, .Kaf, .Lamed],
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Zayin, .Mem, .Vav, .Resh, .He],
    [.Vav, .Alef, .Shin, .Kaf, .Vav, .Lamed],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Shin, .Alef, .He, .Vav],
    [.Bet, .Mem, .Vav, .Tet],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Tav, .Alef, .Nun, .Yod, .MemFinal]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 75 ∧ verseTotal .Hebrew v1_93 = 4196 := ⟨rfl, rfl⟩

/-- Numbers 13:24 (Pym 50, 3962). -/
def v1_94 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Qof, .Resh, .Alef],
    [.Nun, .Het, .Lamed],
    [.Alef, .Shin, .Kaf, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Shin, .Kaf, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 50 ∧ verseTotal .Hebrew v1_94 = 3962 := ⟨rfl, rfl⟩

/-- Numbers 13:25 (Pym 25, 1875). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Tav, .Vav, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Qof, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 25 ∧ verseTotal .Hebrew v1_95 = 1875 := ⟨rfl, rfl⟩

/-- Numbers 13:26 (Pym 89, 5725). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Qof, .Dalet, .Shin, .He],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Alef, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 89 ∧ verseTotal .Hebrew v1_96 = 5725 := ⟨rfl, rfl⟩

/-- Numbers 13:27 (Pym 56, 3477). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Alef, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Nun, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.He, .Vav, .Alef],
    [.Vav, .Zayin, .He],
    [.Pe, .Resh, .Yod, .He]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 56 ∧ verseTotal .Hebrew v1_97 = 3477 := ⟨rfl, rfl⟩

/-- Numbers 13:28 (Pym 54, 3419). -/
def v1_98 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Samekh],
    [.Kaf, .Yod],
    [.Ayin, .Zayin],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Tav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Lamed, .Dalet, .Yod],
    [.He, .Ayin, .Nun, .Qof],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 54 ∧ verseTotal .Hebrew v1_98 = 3419 := ⟨rfl, rfl⟩

/-- Numbers 13:29 (Pym 66, 3293). -/
def v1_99 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .He, .Resh],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 66 ∧ verseTotal .Hebrew v1_99 = 3293 := ⟨rfl, rfl⟩

/-- Numbers 13:30 (Pym 50, 2757). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Samekh],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .He],
    [.Nun, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Resh, .Shin, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Yod, .Kaf, .Vav, .Lamed],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .He]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 50 ∧ verseTotal .Hebrew v1_100 = 2757 := ⟨rfl, rfl⟩

/-- Numbers 13:31 (Pym 48, 2494). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof],
    [.He, .Vav, .Alef],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 48 ∧ verseTotal .Hebrew v1_101 = 2494 := ⟨rfl, rfl⟩

/-- Numbers 13:32 (Pym 101, 8693). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Dalet, .Bet, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Vav],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Bet, .He],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Kaf, .Lamed, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Dalet, .Vav, .Tav]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 101 ∧ verseTotal .Hebrew v1_102 = 8693 := ⟨rfl, rfl⟩

/-- Numbers 13:33 (Pym 63, 2522). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Pe, .Yod, .Lamed, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .Qof],
    [.Mem, .NunFinal],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Vav, .Nun, .He, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Het, .Gimel, .Bet, .Yod, .MemFinal],
    [.Vav, .Kaf, .NunFinal],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 63 ∧ verseTotal .Hebrew v1_103 = 2522 := ⟨rfl, rfl⟩

/-- Numbers 14:1 (Pym 38, 2143). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Alef],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 38 ∧ verseTotal .Hebrew v1_104 = 2143 := ⟨rfl, rfl⟩

/-- Numbers 14:2 (Pym 74, 4044). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Nun, .Vav]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 74 ∧ verseTotal .Hebrew v1_105 = 4044 := ⟨rfl, rfl⟩

/-- Numbers 14:3 (Pym 70, 3234). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Nun, .Pe, .Lamed],
    [.Bet, .Het, .Resh, .Bet],
    [.Nun, .Shin, .Yod, .Nun, .Vav],
    [.Vav, .Tet, .Pe, .Nun, .Vav],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Zayin],
    [.He, .Lamed, .Vav, .Alef],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Shin, .Vav, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 70 ∧ verseTotal .Hebrew v1_106 = 3234 := ⟨rfl, rfl⟩

/-- Numbers 14:4 (Pym 34, 2390). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Nun, .Tav, .Nun, .He],
    [.Resh, .Alef, .Shin],
    [.Vav, .Nun, .Shin, .Vav, .Bet, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 34 ∧ verseTotal .Hebrew v1_107 = 2390 := ⟨rfl, rfl⟩

/-- Numbers 14:5 (Pym 39, 2450). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 39 ∧ verseTotal .Hebrew v1_108 = 2450 := ⟨rfl, rfl⟩

/-- Numbers 14:6 (Pym 44, 2692). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Qof, .Resh, .Ayin, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 44 ∧ verseTotal .Hebrew v1_109 = 2692 := ⟨rfl, rfl⟩

/-- Numbers 14:7 (Pym 60, 4274). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Bet, .He],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Tet, .Vav, .Bet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 60 ∧ verseTotal .Hebrew v1_110 = 4274 := ⟨rfl, rfl⟩

/-- Numbers 14:8 (Pym 58, 3686). -/
def v1_111 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 58 ∧ verseTotal .Hebrew v1_111 = 3686 := ⟨rfl, rfl⟩

/-- Numbers 14:9 (Pym 69, 4627). -/
def v1_112 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Resh, .Dalet, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Lamed, .Het, .Mem, .Nun, .Vav],
    [.He, .MemFinal],
    [.Samekh, .Resh],
    [.Tsadi, .Lamed, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .MemFinal]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 69 ∧ verseTotal .Hebrew v1_112 = 4627 := ⟨rfl, rfl⟩

/-- Numbers 14:10 (Pym 59, 2384). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Resh, .Gimel, .Vav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Resh, .Alef, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 59 ∧ verseTotal .Hebrew v1_113 = 2384 := ⟨rfl, rfl⟩

/-- Numbers 14:11 (Pym 68, 3893). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Yod, .Nun, .Alef, .Tsadi, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Tav, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 68 ∧ verseTotal .Hebrew v1_114 = 3893 := ⟨rfl, rfl⟩

/-- Numbers 14:12 (Pym 40, 2097). -/
def v1_115 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Nun, .Vav],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Vav, .Resh, .Shin, .Nun, .Vav],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Ayin, .Tsadi, .Vav, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 40 ∧ verseTotal .Hebrew v1_115 = 2097 := ⟨rfl, rfl⟩

/-- Numbers 14:13 (Pym 48, 2937). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Ayin, .Lamed, .Yod, .Tav],
    [.Bet, .Kaf, .Het, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 48 ∧ verseTotal .Hebrew v1_116 = 2937 := ⟨rfl, rfl⟩

/-- Numbers 14:14 (Pym 111, 6099). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Yod, .NunFinal],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Nun, .Nun, .KafFinal],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.Vav, .Bet, .Ayin, .Mem, .Dalet],
    [.Ayin, .Nun, .NunFinal],
    [.Alef, .Tav, .He],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Alef, .Shin],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 111 ∧ verseTotal .Hebrew v1_117 = 6099 := ⟨rfl, rfl⟩

/-- Numbers 14:15 (Pym 47, 3669). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 47 ∧ verseTotal .Hebrew v1_118 = 3669 := ⟨rfl, rfl⟩

/-- Numbers 14:16 (Pym 53, 3495). -/
def v1_119 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Lamed, .Tav, .Yod],
    [.Yod, .Kaf, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Het, .Tet, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 53 ∧ verseTotal .Hebrew v1_119 = 3495 := ⟨rfl, rfl⟩

/-- Numbers 14:17 (Pym 28, 2070). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Nun, .Alef],
    [.Kaf, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 28 ∧ verseTotal .Hebrew v1_120 = 2070 := ⟨rfl, rfl⟩

/-- Numbers 14:18 (Pym 68, 4077). -/
def v1_121 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Pe, .Shin, .Ayin],
    [.Vav, .Nun, .Qof, .He],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Bet, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 68 ∧ verseTotal .Hebrew v1_121 = 4077 := ⟨rfl, rfl⟩

/-- Numbers 14:19 (Pym 51, 2586). -/
def v1_122 : VerseOf .Hebrew := [
    [.Samekh, .Lamed, .Het],
    [.Nun, .Alef],
    [.Lamed, .Ayin, .Vav, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Gimel, .Dalet, .Lamed],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Nun, .He]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 51 ∧ verseTotal .Hebrew v1_122 = 2586 := ⟨rfl, rfl⟩

/-- Numbers 14:20 (Pym 19, 1037). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Lamed, .Het, .Tav, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 19 ∧ verseTotal .Hebrew v1_123 = 1037 := ⟨rfl, rfl⟩

/-- Numbers 14:21 (Pym 31, 1054). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 31 ∧ verseTotal .Hebrew v1_124 = 1054 := ⟨rfl, rfl⟩

/-- Numbers 14:22 (Pym 78, 6290). -/
def v1_125 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Dalet, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Tav, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Tav, .Yod],
    [.Zayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed, .Yod]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 78 ∧ verseTotal .Hebrew v1_125 = 6290 := ⟨rfl, rfl⟩

/-- Numbers 14:23 (Pym 41, 3261). -/
def v1_126 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Tav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Nun, .Alef, .Tsadi, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav, .He]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 41 ∧ verseTotal .Hebrew v1_126 = 3261 := ⟨rfl, rfl⟩

/-- Numbers 14:24 (Pym 67, 4457). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Ayin, .Qof, .Bet],
    [.He, .Yod, .Tav, .He],
    [.Resh, .Vav, .Het],
    [.Alef, .Het, .Resh, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .He, .Bet, .Yod, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Yod, .Vav, .Resh, .Shin, .Nun, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 67 ∧ verseTotal .Hebrew v1_127 = 4457 := ⟨rfl, rfl⟩

/-- Numbers 14:25 (Pym 48, 2289). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Mem, .Het, .Resh],
    [.Pe, .Nun, .Vav],
    [.Vav, .Samekh, .Ayin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 48 ∧ verseTotal .Hebrew v1_128 = 2289 := ⟨rfl, rfl⟩

/-- Numbers 14:26 (Pym 25, 1188). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 25 ∧ verseTotal .Hebrew v1_129 = 1188 := ⟨rfl, rfl⟩

/-- Numbers 14:27 (Pym 67, 5718). -/
def v1_130 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Lamed, .Ayin, .Dalet, .He],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Mem, .Lamed, .Yod, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Tav, .Lamed, .Nun, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Mem, .Lamed, .Yod, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 67 ∧ verseTotal .Hebrew v1_130 = 5718 := ⟨rfl, rfl⟩

/-- Numbers 14:28 (Pym 46, 2358). -/
def v1_131 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 46 ∧ verseTotal .Hebrew v1_131 = 2358 := ⟨rfl, rfl⟩

/-- Numbers 14:29 (Pym 64, 3938). -/
def v1_132 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Pe, .Gimel, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Pe, .Qof, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Samekh, .Pe, .Resh, .Kaf, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Yod, .Nun, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 64 ∧ verseTotal .Hebrew v1_132 = 3938 := ⟨rfl, rfl⟩

/-- Numbers 14:30 (Pym 62, 4648). -/
def v1_133 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 62 ∧ verseTotal .Hebrew v1_133 = 4648 := ⟨rfl, rfl⟩

/-- Numbers 14:31 (Pym 51, 4123). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Pe, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Bet, .Zayin],
    [.Yod, .He, .Yod, .He],
    [.Vav, .He, .Bet, .Yod, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Alef, .Samekh, .Tav, .MemFinal],
    [.Bet, .He]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 51 ∧ verseTotal .Hebrew v1_134 = 4123 := ⟨rfl, rfl⟩

/-- Numbers 14:32 (Pym 22, 1191). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Gimel, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 22 ∧ verseTotal .Hebrew v1_135 = 1191 := ⟨rfl, rfl⟩

/-- Numbers 14:33 (Pym 57, 3817). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Zayin, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Pe, .Gimel, .Resh, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 57 ∧ verseTotal .Hebrew v1_136 = 3817 := ⟨rfl, rfl⟩

/-- Numbers 14:34 (Pym 82, 8166). -/
def v1_137 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Shin, .Nun, .He],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Shin, .Nun, .He],
    [.Tav, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Nun, .Vav, .Alef, .Tav, .Yod]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 82 ∧ verseTotal .Hebrew v1_137 = 8166 := ⟨rfl, rfl⟩

/-- Numbers 14:35 (Pym 67, 4234). -/
def v1_138 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Nun, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Yod, .Tav, .Mem, .Vav],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .Mem, .Tav, .Vav]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 67 ∧ verseTotal .Hebrew v1_138 = 4234 := ⟨rfl, rfl⟩

/-- Numbers 14:36 (Pym 64, 4561). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Lamed, .Vav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Dalet, .Bet, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 64 ∧ verseTotal .Hebrew v1_139 = 4561 := ⟨rfl, rfl⟩

/-- Numbers 14:37 (Pym 39, 2318). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Vav, .Tsadi, .Alef, .Yod],
    [.Dalet, .Bet, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Ayin, .He],
    [.Bet, .Mem, .Gimel, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 39 ∧ verseTotal .Hebrew v1_140 = 2318 := ⟨rfl, rfl⟩

/-- Numbers 14:38 (Pym 51, 2823). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Het, .Yod, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 51 ∧ verseTotal .Hebrew v1_141 = 2823 := ⟨rfl, rfl⟩

/-- Numbers 14:39 (Pym 45, 2569). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Lamed, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 45 ∧ verseTotal .Hebrew v1_142 = 2569 := ⟨rfl, rfl⟩

/-- Numbers 14:40 (Pym 61, 3198). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Nun, .Vav]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 61 ∧ verseTotal .Hebrew v1_143 = 3198 := ⟨rfl, rfl⟩

/-- Numbers 14:41 (Pym 39, 2546). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Lamed, .Het]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 39 ∧ verseTotal .Hebrew v1_144 = 2546 := ⟨rfl, rfl⟩

/-- Numbers 14:42 (Pym 39, 1847). -/
def v1_145 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Nun, .Gimel, .Pe, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 39 ∧ verseTotal .Hebrew v1_145 = 1847 := ⟨rfl, rfl⟩

/-- Numbers 14:43 (Pym 67, 3374). -/
def v1_146 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Pe, .Lamed, .Tav, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 67 ∧ verseTotal .Hebrew v1_146 = 3374 := ⟨rfl, rfl⟩

/-- Numbers 14:44 (Pym 50, 3559). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Pe, .Lamed, .Vav],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Shin, .He],
    [.Lamed, .Alef],
    [.Mem, .Shin, .Vav],
    [.Mem, .Qof, .Resh, .Bet],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 50 ∧ verseTotal .Hebrew v1_147 = 3559 := ⟨rfl, rfl⟩

/-- Numbers 14:45 (Pym 46, 2123). -/
def v1_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .He, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Het, .Resh, .Mem, .He]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 46 ∧ verseTotal .Hebrew v1_148 = 2123 := ⟨rfl, rfl⟩

/-- Numbers 15:1 (Pym 18, 895). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 18 ∧ verseTotal .Hebrew v1_149 = 895 := ⟨rfl, rfl⟩

/-- Numbers 15:2 (Pym 53, 4294). -/
def v1_150 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 53 ∧ verseTotal .Hebrew v1_150 = 4294 := ⟨rfl, rfl⟩

/-- Numbers 15:3 (Pym 76, 3771). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .He],
    [.Alef, .Vav],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Pe, .Lamed, .Alef],
    [.Nun, .Dalet, .Resh],
    [.Alef, .Vav],
    [.Bet, .Nun, .Dalet, .Bet, .He],
    [.Alef, .Vav],
    [.Bet, .Mem, .Ayin, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 76 ∧ verseTotal .Hebrew v1_151 = 3771 := ⟨rfl, rfl⟩

/-- Numbers 15:4 (Pym 51, 3525). -/
def v1_152 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.He, .Mem, .Qof, .Resh, .Yod, .Bet],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Het, .He],
    [.Samekh, .Lamed, .Tav],
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Bet, .Lamed, .Vav, .Lamed],
    [.Bet, .Resh, .Bet, .Ayin, .Yod, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 51 ∧ verseTotal .Hebrew v1_152 = 3525 := ⟨rfl, rfl⟩

/-- Numbers 15:5 (Pym 42, 2407). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Lamed, .Nun, .Samekh, .KafFinal],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Vav],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 42 ∧ verseTotal .Hebrew v1_153 = 2407 := ⟨rfl, rfl⟩

/-- Numbers 15:6 (Pym 44, 4051). -/
def v1_154 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Nun, .Het, .He],
    [.Samekh, .Lamed, .Tav],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .Tav],
    [.He, .He, .Yod, .NunFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 44 ∧ verseTotal .Hebrew v1_154 = 4051 := ⟨rfl, rfl⟩

/-- Numbers 15:7 (Pym 34, 2408). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Lamed, .Nun, .Samekh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Yod, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 34 ∧ verseTotal .Hebrew v1_155 = 2408 := ⟨rfl, rfl⟩

/-- Numbers 15:8 (Pym 39, 2172). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Ayin, .Lamed, .He],
    [.Alef, .Vav],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Pe, .Lamed, .Alef],
    [.Nun, .Dalet, .Resh],
    [.Alef, .Vav],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 39 ∧ verseTotal .Hebrew v1_156 = 2172 := ⟨rfl, rfl⟩

/-- Numbers 15:9 (Pym 46, 3318). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Mem, .Nun, .Het, .He],
    [.Samekh, .Lamed, .Tav],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Bet, .Lamed, .Vav, .Lamed],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Het, .Tsadi, .Yod],
    [.He, .He, .Yod, .NunFinal]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 46 ∧ verseTotal .Hebrew v1_157 = 3318 := ⟨rfl, rfl⟩

/-- Numbers 15:10 (Pym 35, 1782). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Nun, .Samekh, .KafFinal],
    [.Het, .Tsadi, .Yod],
    [.He, .He, .Yod, .NunFinal],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 35 ∧ verseTotal .Hebrew v1_158 = 1782 := ⟨rfl, rfl⟩

/-- Numbers 15:11 (Pym 43, 1932). -/
def v1_159 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Shin, .Vav, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Vav],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Vav],
    [.Lamed, .Shin, .He],
    [.Bet, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 43 ∧ verseTotal .Hebrew v1_159 = 1932 := ⟨rfl, rfl⟩

/-- Numbers 15:12 (Pym 29, 2981). -/
def v1_160 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Kaf, .Kaf, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Kaf, .Mem, .Samekh, .Pe, .Resh, .MemFinal]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 29 ∧ verseTotal .Hebrew v1_160 = 2981 := ⟨rfl, rfl⟩

/-- Numbers 15:13 (Pym 40, 2141). -/
def v1_161 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Alef, .Zayin, .Resh, .Het],
    [.Yod, .Ayin, .Shin, .He],
    [.Kaf, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 40 ∧ verseTotal .Hebrew v1_161 = 2141 := ⟨rfl, rfl⟩

/-- Numbers 15:14 (Pym 64, 5408). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Gimel, .Resh],
    [.Alef, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 64 ∧ verseTotal .Hebrew v1_162 = 5408 := ⟨rfl, rfl⟩

/-- Numbers 15:15 (Pym 52, 3086). -/
def v1_163 : VerseOf .Hebrew := [
    [.He, .Qof, .He, .Lamed],
    [.Het, .Qof, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Kaf, .MemFinal],
    [.Kaf, .Gimel, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 52 ∧ verseTotal .Hebrew v1_163 = 3086 := ⟨rfl, rfl⟩

/-- Numbers 15:16 (Pym 33, 2496). -/
def v1_164 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Het, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 33 ∧ verseTotal .Hebrew v1_164 = 2496 := ⟨rfl, rfl⟩

/-- Numbers 15:17 (Pym 18, 895). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 18 ∧ verseTotal .Hebrew v1_165 = 895 := ⟨rfl, rfl⟩

/-- Numbers 15:18 (Pym 50, 3376). -/
def v1_166 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Bet, .Bet, .Alef, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .Mem, .He]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 50 ∧ verseTotal .Hebrew v1_166 = 3376 := ⟨rfl, rfl⟩

/-- Numbers 15:19 (Pym 33, 1916). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Alef, .Kaf, .Lamed, .Kaf, .MemFinal],
    [.Mem, .Lamed, .Het, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 33 ∧ verseTotal .Hebrew v1_167 = 1916 := ⟨rfl, rfl⟩

/-- Numbers 15:20 (Pym 43, 5502). -/
def v1_168 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Ayin, .Resh, .Samekh, .Tav, .Kaf, .MemFinal],
    [.Het, .Lamed, .He],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Kaf, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.Gimel, .Resh, .NunFinal],
    [.Kaf, .NunFinal],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Alef, .Tav, .He]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 43 ∧ verseTotal .Hebrew v1_168 = 5502 := ⟨rfl, rfl⟩

/-- Numbers 15:21 (Pym 34, 4018). -/
def v1_169 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Ayin, .Resh, .Samekh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 34 ∧ verseTotal .Hebrew v1_169 = 4018 := ⟨rfl, rfl⟩

/-- Numbers 15:22 (Pym 42, 3700). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Shin, .Gimel, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 42 ∧ verseTotal .Hebrew v1_170 = 3700 := ⟨rfl, rfl⟩

/-- Numbers 15:23 (Pym 53, 3071). -/
def v1_171 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 53 ∧ verseTotal .Hebrew v1_171 = 3071 := ⟨rfl, rfl⟩

/-- Numbers 15:24 (Pym 94, 5449). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Mem, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.Lamed, .Shin, .Gimel, .Gimel, .He],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Nun, .Het, .Tav, .Vav],
    [.Vav, .Nun, .Samekh, .Kaf, .Vav],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Tav]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 94 ∧ verseTotal .Hebrew v1_172 = 5449 := ⟨rfl, rfl⟩

/-- Numbers 15:25 (Pym 84, 4931). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Gimel, .Gimel, .He],
    [.He, .Vav, .Alef],
    [.Vav, .He, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Gimel, .Gimel, .Tav, .MemFinal]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 84 ∧ verseTotal .Hebrew v1_173 = 4931 := ⟨rfl, rfl⟩

/-- Numbers 15:26 (Pym 44, 2764). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Shin, .Gimel, .Gimel, .He]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 44 ∧ verseTotal .Hebrew v1_174 = 2764 := ⟨rfl, rfl⟩

/-- Numbers 15:27 (Pym 38, 3627). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Alef, .Het, .Tav],
    [.Tav, .Het, .Tet, .Alef],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet, .He],
    [.Ayin, .Zayin],
    [.Bet, .Tav],
    [.Shin, .Nun, .Tav, .He],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 38 ∧ verseTotal .Hebrew v1_175 = 3627 := ⟨rfl, rfl⟩

/-- Numbers 15:28 (Pym 52, 2802). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.He, .Shin, .Gimel, .Gimel, .Tav],
    [.Bet, .Het, .Tet, .Alef, .He],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 52 ∧ verseTotal .Hebrew v1_176 = 2802 := ⟨rfl, rfl⟩

/-- Numbers 15:29 (Pym 49, 3599). -/
def v1_177 : VerseOf .Hebrew := [
    [.He, .Alef, .Zayin, .Resh, .Het],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Tav, .Vav, .Resh, .He],
    [.Alef, .Het, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .He],
    [.Bet, .Shin, .Gimel, .Gimel, .He]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 49 ∧ verseTotal .Hebrew v1_177 = 3599 := ⟨rfl, rfl⟩

/-- Numbers 15:30 (Pym 65, 4749). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Mem, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Zayin, .Resh, .Het],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Resh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Gimel, .Dalet, .PeFinal],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .He]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 65 ∧ verseTotal .Hebrew v1_178 = 4749 := ⟨rfl, rfl⟩

/-- Numbers 15:31 (Pym 45, 3745). -/
def v1_179 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Vav],
    [.He, .Pe, .Resh],
    [.He, .Kaf, .Resh, .Tav],
    [.Tav, .Kaf, .Resh, .Tav],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Nun, .He],
    [.Bet, .He]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 45 ∧ verseTotal .Hebrew v1_179 = 3745 := ⟨rfl, rfl⟩

/-- Numbers 15:32 (Pym 43, 3067). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Qof, .Shin, .Shin],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 43 ∧ verseTotal .Hebrew v1_180 = 3067 := ⟨rfl, rfl⟩

/-- Numbers 15:33 (Pym 48, 3124). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Mem, .Qof, .Shin, .Shin],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 48 ∧ verseTotal .Hebrew v1_181 = 3124 := ⟨rfl, rfl⟩

/-- Numbers 15:34 (Pym 29, 2186). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Yod, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Shin, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Pe, .Resh, .Shin],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 29 ∧ verseTotal .Hebrew v1_182 = 2186 := ⟨rfl, rfl⟩

/-- Numbers 15:35 (Pym 53, 3049). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Resh, .Gimel, .Vav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 53 ∧ verseTotal .Hebrew v1_183 = 3049 := ⟨rfl, rfl⟩

/-- Numbers 15:36 (Pym 61, 3599). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Resh, .Gimel, .Mem, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 61 ∧ verseTotal .Hebrew v1_184 = 3599 := ⟨rfl, rfl⟩

/-- Numbers 15:37 (Pym 18, 930). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 18 ∧ verseTotal .Hebrew v1_185 = 930 := ⟨rfl, rfl⟩

/-- Numbers 15:38 (Pym 73, 6335). -/
def v1_186 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Tsadi, .Yod, .Tsadi, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Tsadi, .Yod, .Tsadi, .Tav],
    [.He, .Kaf, .Nun, .PeFinal],
    [.Pe, .Tav, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 73 ∧ verseTotal .Hebrew v1_186 = 6335 := ⟨rfl, rfl⟩

/-- Numbers 15:39 (Pym 91, 7847). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Tsadi, .Yod, .Tsadi, .Tav],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tav, .Resh, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 91 ∧ verseTotal .Hebrew v1_187 = 7847 := ⟨rfl, rfl⟩

/-- Numbers 15:40 (Pym 42, 3707). -/
def v1_188 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Zayin, .Kaf, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 42 ∧ verseTotal .Hebrew v1_188 = 3707 := ⟨rfl, rfl⟩

/-- Numbers 15:41 (Pym 62, 3228). -/
def v1_189 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 62 ∧ verseTotal .Hebrew v1_189 = 3228 := ⟨rfl, rfl⟩

/-- Numbers 16:1 (Pym 58, 3215). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Qof, .Resh, .Het],
    [.Bet, .NunFinal],
    [.Yod, .Tsadi, .He, .Resh],
    [.Bet, .NunFinal],
    [.Qof, .He, .Tav],
    [.Bet, .NunFinal],
    [.Lamed, .Vav, .Yod],
    [.Vav, .Dalet, .Tav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Alef, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Pe, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 58 ∧ verseTotal .Hebrew v1_190 = 3215 := ⟨rfl, rfl⟩

/-- Numbers 16:2 (Pym 60, 4204). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Ayin, .Dalet, .He],
    [.Qof, .Resh, .Alef, .Yod],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Nun, .Shin, .Yod],
    [.Shin, .MemFinal]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 60 ∧ verseTotal .Hebrew v1_191 = 4204 := ⟨rfl, rfl⟩

/-- Numbers 16:3 (Pym 79, 4347). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Tav, .Tav, .Nun, .Shin, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 79 ∧ verseTotal .Hebrew v1_192 = 4347 := ⟨rfl, rfl⟩

/-- Numbers 16:4 (Pym 18, 1143). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 18 ∧ verseTotal .Hebrew v1_193 = 1143 := ⟨rfl, rfl⟩

/-- Numbers 16:5 (Pym 80, 5452). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Qof, .Resh, .Het],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Qof, .Resh],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Dalet, .Vav, .Shin],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Bet, .Vav],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 80 ∧ verseTotal .Hebrew v1_194 = 5452 := ⟨rfl, rfl⟩

/-- Numbers 16:6 (Pym 27, 2686). -/
def v1_195 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Het, .Tav, .Vav, .Tav],
    [.Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav, .Vav]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 27 ∧ verseTotal .Hebrew v1_195 = 2686 := ⟨rfl, rfl⟩

/-- Numbers 16:7 (Pym 72, 4416). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Nun, .Vav],
    [.Bet, .He, .NunFinal],
    [.Alef, .Shin],
    [.Vav, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Qof, .Tet, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Resh],
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Qof, .Dalet, .Vav, .Shin],
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 72 ∧ verseTotal .Hebrew v1_196 = 4416 := ⟨rfl, rfl⟩

/-- Numbers 16:8 (Pym 25, 1516). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Qof, .Resh, .Het],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 25 ∧ verseTotal .Hebrew v1_197 = 1516 := ⟨rfl, rfl⟩

/-- Numbers 16:9 (Pym 86, 6056). -/
def v1_198 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Tet],
    [.Mem, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Bet, .Dalet, .Yod, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Shin, .Resh, .Tav, .MemFinal]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 86 ∧ verseTotal .Hebrew v1_198 = 6056 := ⟨rfl, rfl⟩

/-- Numbers 16:10 (Pym 38, 2735). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Qof, .Shin, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Kaf, .He, .Nun, .He]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 38 ∧ verseTotal .Hebrew v1_199 = 2735 := ⟨rfl, rfl⟩

/-- Numbers 16:11 (Pym 46, 2318). -/
def v1_200 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav, .KafFinal],
    [.He, .Nun, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Mem, .He],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .Vav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 46 ∧ verseTotal .Hebrew v1_200 = 2318 := ⟨rfl, rfl⟩

/-- Numbers 16:12 (Pym 43, 2358). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .Dalet, .Tav, .NunFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Lamed, .He]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 43 ∧ verseTotal .Hebrew v1_201 = 2358 := ⟨rfl, rfl⟩

/-- Numbers 16:13 (Pym 58, 5450). -/
def v1_202 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Tet],
    [.Kaf, .Yod],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Nun, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Tav, .Resh, .Resh],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Shin, .Tav, .Resh, .Resh]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 58 ∧ verseTotal .Hebrew v1_202 = 5450 := ⟨rfl, rfl⟩

/-- Numbers 16:14 (Pym 68, 5211). -/
def v1_203 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Lamed, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.He, .Bet, .Yod, .Alef, .Tav, .Nun, .Vav],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Shin, .Dalet, .He],
    [.Vav, .Kaf, .Resh, .MemFinal],
    [.He, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Tav, .Nun, .Qof, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Lamed, .He]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 68 ∧ verseTotal .Hebrew v1_203 = 5211 := ⟨rfl, rfl⟩

/-- Numbers 16:15 (Pym 67, 4453). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Mem, .Shin, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Pe, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Resh, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 67 ∧ verseTotal .Hebrew v1_204 = 4453 := ⟨rfl, rfl⟩

/-- Numbers 16:16 (Pym 48, 3081). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Qof, .Resh, .Het],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav, .KafFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Vav, .He, .MemFinal],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Mem, .Het, .Resh]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 48 ∧ verseTotal .Hebrew v1_205 = 3081 := ⟨rfl, rfl⟩

/-- Numbers 16:17 (Pym 81, 8741). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Het, .Tav, .Tav, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .Tet, .Resh, .Tav],
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Het, .Tav, .Tav, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Mem, .Het, .Tav, .Tav],
    [.Vav, .Alef, .Tav, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Het, .Tav, .Tav, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 81 ∧ verseTotal .Hebrew v1_206 = 8741 := ⟨rfl, rfl⟩

/-- Numbers 16:18 (Pym 65, 4852). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Het, .Tav, .Tav, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Shin],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .Tet, .Resh, .Tav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 65 ∧ verseTotal .Hebrew v1_207 = 4852 := ⟨rfl, rfl⟩

/-- Numbers 16:19 (Pym 53, 2264). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .Resh, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 53 ∧ verseTotal .Hebrew v1_208 = 2264 := ⟨rfl, rfl⟩

/-- Numbers 16:20 (Pym 25, 1188). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 25 ∧ verseTotal .Hebrew v1_209 = 1188 := ⟨rfl, rfl⟩

/-- Numbers 16:21 (Pym 29, 1806). -/
def v1_210 : VerseOf .Hebrew := [
    [.He, .Bet, .Dalet, .Lamed, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Resh, .Gimel, .Ayin]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 29 ∧ verseTotal .Hebrew v1_210 = 1806 := ⟨rfl, rfl⟩

/-- Numbers 16:22 (Pym 59, 3225). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Resh, .Vav, .Het, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Yod, .Het, .Tet, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Tav, .Qof, .Tsadi, .PeFinal]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 59 ∧ verseTotal .Hebrew v1_211 = 3225 := ⟨rfl, rfl⟩

/-- Numbers 16:23 (Pym 18, 895). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 18 ∧ verseTotal .Hebrew v1_212 = 895 := ⟨rfl, rfl⟩

/-- Numbers 16:24 (Pym 39, 2278). -/
def v1_213 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Lamed, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Dalet, .Tav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Resh, .MemFinal]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 39 ∧ verseTotal .Hebrew v1_213 = 2278 := ⟨rfl, rfl⟩

/-- Numbers 16:25 (Pym 41, 2316). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Dalet, .Tav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 41 ∧ verseTotal .Hebrew v1_214 = 2316 := ⟨rfl, rfl⟩

/-- Numbers 16:26 (Pym 74, 4519). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Samekh, .Vav, .Resh, .Vav],
    [.Nun, .Alef],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .He, .Lamed, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Gimel, .Ayin, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Samekh, .Pe, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .MemFinal]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 74 ∧ verseTotal .Hebrew v1_215 = 4519 := ⟨rfl, rfl⟩

/-- Numbers 16:27 (Pym 73, 4063). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Dalet, .Tav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Dalet, .Tav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Tet, .Pe, .MemFinal]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 73 ∧ verseTotal .Hebrew v1_216 = 4063 := ⟨rfl, rfl⟩

/-- Numbers 16:28 (Pym 55, 3902). -/
def v1_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Tav, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Lamed, .Bet, .Yod]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 55 ∧ verseTotal .Hebrew v1_217 = 3902 := ⟨rfl, rfl⟩

/-- Numbers 16:29 (Pym 51, 2643). -/
def v1_218 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Mem, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Yod, .Mem, .Tav, .Vav, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Vav, .Pe, .Qof, .Dalet, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 51 ∧ verseTotal .Hebrew v1_218 = 2643 := ⟨rfl, rfl⟩

/-- Numbers 16:30 (Pym 91, 5434). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Resh, .Yod, .Alef, .He],
    [.Yod, .Bet, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Tsadi, .Tav, .He],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Tav],
    [.Pe, .Yod, .He],
    [.Vav, .Bet, .Lamed, .Ayin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Alef, .Tsadi, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 91 ∧ verseTotal .Hebrew v1_219 = 5434 := ⟨rfl, rfl⟩

/-- Numbers 16:31 (Pym 46, 3493). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Tav, .Bet, .Qof, .Ayin],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Het, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 46 ∧ verseTotal .Hebrew v1_220 = 3493 := ⟨rfl, rfl⟩

/-- Numbers 16:32 (Pym 56, 5833). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Tav, .Het],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Pe, .Yod, .He],
    [.Vav, .Tav, .Bet, .Lamed, .Ayin],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Resh, .Het],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Vav, .Shin]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 56 ∧ verseTotal .Hebrew v1_221 = 5833 := ⟨rfl, rfl⟩

/-- Numbers 16:33 (Pym 51, 2879). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.He, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed, .He],
    [.Vav, .Tav, .Kaf, .Samekh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Qof, .He, .Lamed]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 51 ∧ verseTotal .Hebrew v1_222 = 2879 := ⟨rfl, rfl⟩

/-- Numbers 16:34 (Pym 44, 3204). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Nun, .Samekh, .Vav],
    [.Lamed, .Qof, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Pe, .NunFinal],
    [.Tav, .Bet, .Lamed, .Ayin, .Nun, .Vav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 44 ∧ verseTotal .Hebrew v1_223 = 3204 := ⟨rfl, rfl⟩

/-- Numbers 16:35 (Pym 47, 4025). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin],
    [.Yod, .Tsadi, .Alef, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Qof, .Resh, .Yod, .Bet, .Yod],
    [.He, .Qof, .Tet, .Resh, .Tav]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 47 ∧ verseTotal .Hebrew v1_224 = 4025 := ⟨rfl, rfl⟩

/-- Numbers 17:1 (Pym 18, 895). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 18 ∧ verseTotal .Hebrew v1_225 = 895 := ⟨rfl, rfl⟩

/-- Numbers 17:2 (Pym 59, 4576). -/
def v1_226 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Tav, .Tav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.He, .Shin, .Resh, .Pe, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Shin],
    [.Zayin, .Resh, .He],
    [.He, .Lamed, .Alef, .He],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 59 ∧ verseTotal .Hebrew v1_226 = 4576 := ⟨rfl, rfl⟩

/-- Numbers 17:3 (Pym 87, 5971). -/
def v1_227 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Het, .Tav, .Vav, .Tav],
    [.He, .Het, .Tet, .Alef, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Pe, .Shin, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Qof, .Ayin, .Yod],
    [.Pe, .Het, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Yod],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Yod],
    [.He, .Qof, .Resh, .Yod, .Bet, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Dalet, .Shin, .Vav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 87 ∧ verseTotal .Hebrew v1_227 = 5971 := ⟨rfl, rfl⟩

/-- Numbers 17:4 (Pym 56, 4694). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Tav, .Vav, .Tav],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.He, .Shin, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Qof, .Ayin, .Vav, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Yod],
    [.Lamed, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 56 ∧ verseTotal .Hebrew v1_228 = 4694 := ⟨rfl, rfl⟩

/-- Numbers 17:5 (Pym 102, 6895). -/
def v1_229 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet],
    [.Alef, .Yod, .Shin],
    [.Zayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Qof, .Tet, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Qof, .Resh, .Het],
    [.Vav, .Kaf, .Ayin, .Dalet, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 102 ∧ verseTotal .Hebrew v1_229 = 6895 := ⟨rfl, rfl⟩

/-- Numbers 17:6 (Pym 54, 4458). -/
def v1_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.He, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 54 ∧ verseTotal .Hebrew v1_230 = 4458 := ⟨rfl, rfl⟩

/-- Numbers 17:7 (Pym 63, 2010). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Qof, .He, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Samekh, .He, .Vav],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 63 ∧ verseTotal .Hebrew v1_231 = 2010 := ⟨rfl, rfl⟩

/-- Numbers 17:8 (Pym 24, 953). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 24 ∧ verseTotal .Hebrew v1_232 = 953 := ⟨rfl, rfl⟩

/-- Numbers 17:9 (Pym 18, 895). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 18 ∧ verseTotal .Hebrew v1_233 = 895 := ⟨rfl, rfl⟩

/-- Numbers 17:10 (Pym 40, 2427). -/
def v1_234 : VerseOf .Hebrew := [
    [.He, .Resh, .Mem, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Resh, .Gimel, .Ayin],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 40 ∧ verseTotal .Hebrew v1_234 = 2427 := ⟨rfl, rfl⟩

/-- Numbers 17:11 (Pym 97, 5711). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Tav, .He],
    [.Vav, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Shin],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Qof, .Tet, .Resh, .Tav],
    [.Vav, .He, .Vav, .Lamed, .KafFinal],
    [.Mem, .He, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.He, .Qof, .Tsadi, .PeFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Lamed],
    [.He, .Nun, .Gimel, .PeFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 97 ∧ verseTotal .Hebrew v1_235 = 5711 := ⟨rfl, rfl⟩

/-- Numbers 17:12 (Pym 66, 4826). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .He, .Resh, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Qof, .He, .Lamed],
    [.Vav, .He, .Nun, .He],
    [.He, .Het, .Lamed],
    [.He, .Nun, .Gimel, .PeFinal],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Vav, .Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 66 ∧ verseTotal .Hebrew v1_236 = 4826 := ⟨rfl, rfl⟩

/-- Numbers 17:13 (Pym 32, 1727). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Tav, .Ayin, .Tsadi, .Resh],
    [.He, .Mem, .Gimel, .Pe, .He]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 32 ∧ verseTotal .Hebrew v1_237 = 1727 := ⟨rfl, rfl⟩

/-- Numbers 17:14 (Pym 51, 3631). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Bet, .Mem, .Gimel, .Pe, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Qof, .Resh, .Het]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 51 ∧ verseTotal .Hebrew v1_238 = 3631 := ⟨rfl, rfl⟩

/-- Numbers 17:15 (Pym 36, 2179). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Mem, .Gimel, .Pe, .He],
    [.Nun, .Ayin, .Tsadi, .Resh, .He]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 36 ∧ verseTotal .Hebrew v1_239 = 2179 := ⟨rfl, rfl⟩

/-- Numbers 17:16 (Pym 18, 895). -/
def v1_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 18 ∧ verseTotal .Hebrew v1_240 = 895 := ⟨rfl, rfl⟩

/-- Numbers 17:17 (Pym 80, 7235). -/
def v1_241 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Qof, .Het],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Mem, .Tet, .He],
    [.Mem, .Tet, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Mem, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .He, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Tet, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Tav, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .He, .Vav]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 80 ∧ verseTotal .Hebrew v1_241 = 7235 := ⟨rfl, rfl⟩

/-- Numbers 17:18 (Pym 41, 3514). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Tav, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .He],
    [.Lamed, .Vav, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Tet, .He],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 41 ∧ verseTotal .Hebrew v1_242 = 3514 := ⟨rfl, rfl⟩

/-- Numbers 17:19 (Pym 36, 2339). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Het, .Tav, .MemFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Vav, .Ayin, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Mem, .He]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 36 ∧ verseTotal .Hebrew v1_243 = 2339 := ⟨rfl, rfl⟩

/-- Numbers 17:20 (Pym 65, 5087). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Bet, .Het, .Resh],
    [.Bet, .Vav],
    [.Mem, .Tet, .He, .Vav],
    [.Yod, .Pe, .Resh, .Het],
    [.Vav, .He, .Shin, .Kaf, .Tav, .Yod],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Tav, .Lamed, .Nun, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Mem, .Lamed, .Yod, .Nun, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 65 ∧ verseTotal .Hebrew v1_244 = 5087 := ⟨rfl, rfl⟩

/-- Numbers 17:21 (Pym 94, 6651). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod, .He, .MemFinal],
    [.Mem, .Tet, .He],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Mem, .Tet, .He],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Tet, .Vav, .Tav],
    [.Vav, .Mem, .Tet, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Tet, .Vav, .Tav, .MemFinal]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 94 ∧ verseTotal .Hebrew v1_245 = 6651 := ⟨rfl, rfl⟩

/-- Numbers 17:22 (Pym 29, 1987). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Tet, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.He, .Ayin, .Dalet, .Tav]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 29 ∧ verseTotal .Hebrew v1_246 = 1987 := ⟨rfl, rfl⟩

/-- Numbers 17:23 (Pym 71, 4111). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Pe, .Resh, .Het],
    [.Mem, .Tet, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Lamed, .Vav, .Yod],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Pe, .Resh, .Het],
    [.Vav, .Yod, .Tsadi, .TsadiFinal],
    [.Tsadi, .Yod, .TsadiFinal],
    [.Vav, .Yod, .Gimel, .Mem, .Lamed],
    [.Shin, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 71 ∧ verseTotal .Hebrew v1_247 = 4111 := ⟨rfl, rfl⟩

/-- Numbers 17:24 (Pym 53, 3001). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tet, .Tav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tet, .He, .Vav]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 53 ∧ verseTotal .Hebrew v1_248 = 3001 := ⟨rfl, rfl⟩

/-- Numbers 17:25 (Pym 73, 6146). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Shin, .Bet],
    [.Alef, .Tav],
    [.Mem, .Tet, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Yod],
    [.Vav, .Tav, .Kaf, .Lamed],
    [.Tav, .Lamed, .Vav, .Nun, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tav, .Vav]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 73 ∧ verseTotal .Hebrew v1_249 = 6146 := ⟨rfl, rfl⟩

/-- Numbers 17:26 (Pym 26, 2231). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 26 ∧ verseTotal .Hebrew v1_250 = 2231 := ⟨rfl, rfl⟩

/-- Numbers 17:27 (Pym 44, 1935). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .NunFinal],
    [.Gimel, .Vav, .Ayin, .Nun, .Vav],
    [.Alef, .Bet, .Dalet, .Nun, .Vav],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Alef, .Bet, .Dalet, .Nun, .Vav]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 44 ∧ verseTotal .Hebrew v1_251 = 1935 := ⟨rfl, rfl⟩

/-- Numbers 17:28 (Pym 35, 2238). -/
def v1_252 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Qof, .Resh, .Bet],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Mem, .Vav, .Tav],
    [.He, .Alef, .MemFinal],
    [.Tav, .Mem, .Nun, .Vav],
    [.Lamed, .Gimel, .Vav, .Ayin]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 35 ∧ verseTotal .Hebrew v1_252 = 2238 := ⟨rfl, rfl⟩

/-- Numbers 18:1 (Pym 75, 6309). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Tav, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Tav, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Kaf, .He, .Nun, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 75 ∧ verseTotal .Hebrew v1_253 = 6309 := ⟨rfl, rfl⟩

/-- Numbers 18:2 (Pym 68, 4397). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Mem, .Tet, .He],
    [.Lamed, .Vav, .Yod],
    [.Shin, .Bet, .Tet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Yod, .Lamed, .Vav, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Shin, .Resh, .Tav, .Vav, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.He, .Ayin, .Dalet, .Tav]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 68 ∧ verseTotal .Hebrew v1_254 = 4397 := ⟨rfl, rfl⟩

/-- Numbers 18:3 (Pym 65, 4663). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .KafFinal],
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .He, .Lamed],
    [.Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 65 ∧ verseTotal .Hebrew v1_255 = 4663 := ⟨rfl, rfl⟩

/-- Numbers 18:4 (Pym 53, 3571). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Lamed, .Vav, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Zayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 53 ∧ verseTotal .Hebrew v1_256 = 3571 := ⟨rfl, rfl⟩

/-- Numbers 18:5 (Pym 53, 5345). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 53 ∧ verseTotal .Hebrew v1_257 = 5345 := ⟨rfl, rfl⟩

/-- Numbers 18:6 (Pym 70, 4645). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .He],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Tav, .Nun, .He],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 70 ∧ verseTotal .Hebrew v1_258 = 4645 := ⟨rfl, rfl⟩

/-- Numbers 18:7 (Pym 84, 8230). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .He, .Nun, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Lamed, .Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Mem, .Tav, .Nun, .He],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .He, .Nun, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Zayin, .Resh],
    [.He, .Qof, .Resh, .Bet],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 84 ∧ verseTotal .Hebrew v1_259 = 8230 := ⟨rfl, rfl⟩

/-- Numbers 18:8 (Pym 81, 6841). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Het, .He],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 81 ∧ verseTotal .Hebrew v1_260 = 6841 := ⟨rfl, rfl⟩

/-- Numbers 18:9 (Pym 84, 5369). -/
def v1_261 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Qof, .Resh, .Bet, .Nun, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Mem, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 84 ∧ verseTotal .Hebrew v1_261 = 5369 := ⟨rfl, rfl⟩

/-- Numbers 18:10 (Pym 37, 2601). -/
def v1_262 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .Vav],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 37 ∧ verseTotal .Hebrew v1_262 = 2601 := ⟨rfl, rfl⟩

/-- Numbers 18:11 (Pym 78, 6726). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Mem, .Tav, .Nun, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Tav, .Nun, .Vav, .Pe, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.Tet, .He, .Vav, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 78 ∧ verseTotal .Hebrew v1_263 = 6726 := ⟨rfl, rfl⟩

/-- Numbers 18:12 (Pym 49, 4394). -/
def v1_264 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Yod, .Tsadi, .He, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Dalet, .Gimel, .NunFinal],
    [.Resh, .Alef, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod, .MemFinal]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 49 ∧ verseTotal .Hebrew v1_264 = 4394 := ⟨rfl, rfl⟩

/-- Numbers 18:13 (Pym 51, 2609). -/
def v1_265 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Tet, .He, .Vav, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 51 ∧ verseTotal .Hebrew v1_265 = 2609 := ⟨rfl, rfl⟩

/-- Numbers 18:14 (Pym 17, 921). -/
def v1_266 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Het, .Resh, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Yod, .He]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 17 ∧ verseTotal .Hebrew v1_266 = 921 := ⟨rfl, rfl⟩

/-- Numbers 18:15 (Pym 84, 4760). -/
def v1_267 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Pe, .Tet, .Resh],
    [.Resh, .Het, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Alef, .KafFinal],
    [.Pe, .Dalet, .He],
    [.Tav, .Pe, .Dalet, .He],
    [.Alef, .Tav],
    [.Bet, .Kaf, .Vav, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Kaf, .Vav, .Resh],
    [.He, .Bet, .He, .Mem, .He],
    [.He, .Tet, .Mem, .Alef, .He],
    [.Tav, .Pe, .Dalet, .He]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 84 ∧ verseTotal .Hebrew v1_267 = 4760 := ⟨rfl, rfl⟩

/-- Numbers 18:16 (Pym 52, 4386). -/
def v1_268 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Dalet, .Vav, .Yod, .Vav],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Tav, .Pe, .Dalet, .He],
    [.Bet, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Het, .Mem, .Shin, .Tav],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Resh, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 52 ∧ verseTotal .Hebrew v1_268 = 4386 := ⟨rfl, rfl⟩

/-- Numbers 18:17 (Pym 81, 5839). -/
def v1_269 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Kaf, .Shin, .Bet],
    [.Alef, .Vav],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Ayin, .Zayin],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Dalet, .He],
    [.Qof, .Dalet, .Shin],
    [.He, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .MemFinal],
    [.Tav, .Zayin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet, .MemFinal],
    [.Tav, .Qof, .Tet, .Yod, .Resh],
    [.Alef, .Shin, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 81 ∧ verseTotal .Hebrew v1_269 = 5839 := ⟨rfl, rfl⟩

/-- Numbers 18:18 (Pym 37, 1841). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Resh, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Het, .Zayin, .He],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Vav, .Kaf, .Shin, .Vav, .Qof],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Yod, .He]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 37 ∧ verseTotal .Hebrew v1_270 = 1841 := ⟨rfl, rfl⟩

/-- Numbers 18:19 (Pym 96, 7080). -/
def v1_271 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Mem, .Lamed, .Het],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 96 ∧ verseTotal .Hebrew v1_271 = 7080 := ⟨rfl, rfl⟩

/-- Numbers 18:20 (Pym 68, 3909). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Het, .Lamed],
    [.Vav, .Het, .Lamed, .Qof],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Het, .Lamed, .Qof, .KafFinal],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 68 ∧ verseTotal .Hebrew v1_272 = 3909 := ⟨rfl, rfl⟩

/-- Numbers 18:21 (Pym 63, 4729). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Het, .Lamed, .PeFinal],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 63 ∧ verseTotal .Hebrew v1_273 = 4729 := ⟨rfl, rfl⟩

/-- Numbers 18:22 (Pym 39, 2450). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Het, .Tet, .Alef],
    [.Lamed, .Mem, .Vav, .Tav]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 39 ∧ verseTotal .Hebrew v1_274 = 2450 := ⟨rfl, rfl⟩

/-- Numbers 18:23 (Pym 73, 4335). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet],
    [.He, .Lamed, .Vav, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Het, .Lamed, .Vav],
    [.Nun, .Het, .Lamed, .He]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 73 ∧ verseTotal .Hebrew v1_275 = 4335 := ⟨rfl, rfl⟩

/-- Numbers 18:24 (Pym 83, 6372). -/
def v1_276 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Het, .Lamed, .Vav],
    [.Nun, .Het, .Lamed, .He]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 83 ∧ verseTotal .Hebrew v1_276 = 6372 := ⟨rfl, rfl⟩

/-- Numbers 18:25 (Pym 18, 895). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 18 ∧ verseTotal .Hebrew v1_277 = 895 := ⟨rfl, rfl⟩

/-- Numbers 18:26 (Pym 96, 9757). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Qof, .Het, .Vav],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Mem, .Ayin, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Resh, .Mem, .Tav, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Mem, .NunFinal],
    [.He, .Mem, .Ayin, .Shin, .Resh]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 96 ∧ verseTotal .Hebrew v1_278 = 9757 := ⟨rfl, rfl⟩

/-- Numbers 18:27 (Pym 37, 2296). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Shin, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Dalet, .Gimel, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Vav, .Kaf, .Mem, .Lamed, .Alef, .He],
    [.Mem, .NunFinal],
    [.He, .Yod, .Qof, .Bet]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 37 ∧ verseTotal .Hebrew v1_279 = 2296 := ⟨rfl, rfl⟩

/-- Numbers 18:28 (Pym 79, 8382). -/
def v1_280 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Het, .Vav],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 79 ∧ verseTotal .Hebrew v1_280 = 8382 := ⟨rfl, rfl⟩

/-- Numbers 18:29 (Pym 46, 4352). -/
def v1_281 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Tav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Lamed, .Bet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Vav],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 46 ∧ verseTotal .Hebrew v1_281 = 4352 := ⟨rfl, rfl⟩

/-- Numbers 18:30 (Pym 55, 4134). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Bet, .He, .Resh, .Yod, .Mem, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Bet, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Het, .Shin, .Bet],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Tav, .Bet, .Vav, .Alef, .Tav],
    [.Gimel, .Resh, .NunFinal],
    [.Vav, .Kaf, .Tav, .Bet, .Vav, .Alef, .Tav],
    [.Yod, .Qof, .Bet]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 55 ∧ verseTotal .Hebrew v1_282 = 4134 := ⟨rfl, rfl⟩

/-- Numbers 18:31 (Pym 53, 3525). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Lamed, .PeFinal],
    [.Ayin, .Bet, .Dalet, .Tav, .Kaf, .MemFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 53 ∧ verseTotal .Hebrew v1_283 = 3525 := ⟨rfl, rfl⟩

/-- Numbers 18:32 (Pym 61, 4596). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Tet, .Alef],
    [.Bet, .He, .Resh, .Yod, .Mem, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Bet, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Het, .Lamed, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav, .Vav]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 61 ∧ verseTotal .Hebrew v1_284 = 4596 := ⟨rfl, rfl⟩

/-- Numbers 19:1 (Pym 25, 1188). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 25 ∧ verseTotal .Hebrew v1_285 = 1188 := ⟨rfl, rfl⟩

/-- Numbers 19:2 (Pym 84, 5799). -/
def v1_286 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Het, .Qof, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Pe, .Resh, .He],
    [.Alef, .Dalet, .Mem, .He],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He],
    [.Mem, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Ayin, .Lamed]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 84 ∧ verseTotal .Hebrew v1_286 = 5799 := ⟨rfl, rfl⟩

/-- Numbers 19:3 (Pym 51, 3458). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 51 ∧ verseTotal .Hebrew v1_287 = 3458 := ⟨rfl, rfl⟩

/-- Numbers 19:4 (Pym 54, 1921). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .Mem, .He],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Vav, .He, .Zayin, .He],
    [.Alef, .Lamed],
    [.Nun, .Kaf, .Het],
    [.Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Mem, .Dalet, .Mem, .He],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 54 ∧ verseTotal .Hebrew v1_288 = 1921 := ⟨rfl, rfl⟩

/-- Numbers 19:5 (Pym 44, 4774). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Resh, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Shin, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Shin, .He],
    [.Yod, .Shin, .Resh, .PeFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 44 ∧ verseTotal .Hebrew v1_289 = 4774 := ⟨rfl, rfl⟩

/-- Numbers 19:6 (Pym 46, 3984). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .TsadiFinal],
    [.Alef, .Resh, .Zayin],
    [.Vav, .Alef, .Zayin, .Vav, .Bet],
    [.Vav, .Shin, .Nun, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Vav, .He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.Shin, .Resh, .Pe, .Tav],
    [.He, .Pe, .Resh, .He]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 46 ∧ verseTotal .Hebrew v1_290 = 3984 := ⟨rfl, rfl⟩

/-- Numbers 19:7 (Pym 54, 1957). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Tet, .Mem, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 54 ∧ verseTotal .Hebrew v1_291 = 1957 := ⟨rfl, rfl⟩

/-- Numbers 19:8 (Pym 43, 2517). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav, .He],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 43 ∧ verseTotal .Hebrew v1_292 = 2517 := ⟨rfl, rfl⟩

/-- Numbers 19:9 (Pym 79, 5526). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Tet, .He, .Vav, .Resh],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh],
    [.He, .Pe, .Resh, .He],
    [.Vav, .He, .Nun, .Yod, .Het],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Mem, .Yod],
    [.Nun, .Dalet, .He],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 79 ∧ verseTotal .Hebrew v1_293 = 5526 := ⟨rfl, rfl⟩

/-- Numbers 19:10 (Pym 68, 4697). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Samekh],
    [.He, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh],
    [.He, .Pe, .Resh, .He],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Lamed, .Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 68 ∧ verseTotal .Hebrew v1_294 = 4697 := ⟨rfl, rfl⟩

/-- Numbers 19:11 (Pym 28, 2053). -/
def v1_295 : VerseOf .Hebrew := [
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Mem, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 28 ∧ verseTotal .Hebrew v1_295 = 2053 := ⟨rfl, rfl⟩

/-- Numbers 19:12 (Pym 72, 3781). -/
def v1_296 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .Tav, .Het, .Tet, .Alef],
    [.Bet, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .Tet, .He, .Resh],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Het, .Tet, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tet, .He, .Resh]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 72 ∧ verseTotal .Hebrew v1_296 = 3781 := ⟨rfl, rfl⟩

/-- Numbers 19:13 (Pym 98, 6342). -/
def v1_297 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Mem, .Tav],
    [.Bet, .Nun, .Pe, .Shin],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Het, .Tet, .Alef],
    [.Alef, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tet, .Mem, .Alef],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Nun, .Dalet, .He],
    [.Lamed, .Alef],
    [.Zayin, .Resh, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tet, .Mem, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Tet, .Mem, .Alef, .Tav, .Vav],
    [.Bet, .Vav]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 98 ∧ verseTotal .Hebrew v1_297 = 6342 := ⟨rfl, rfl⟩

/-- Numbers 19:14 (Pym 54, 3250). -/
def v1_298 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Alef, .He, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .He, .Lamed],
    [.Yod, .Tet, .Mem, .Alef],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 54 ∧ verseTotal .Hebrew v1_298 = 3250 := ⟨rfl, rfl⟩

/-- Numbers 19:15 (Pym 34, 2014). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Pe, .Tav, .Vav, .Het],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Tsadi, .Mem, .Yod, .Dalet],
    [.Pe, .Tav, .Yod, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 34 ∧ verseTotal .Hebrew v1_299 = 2014 := ⟨rfl, rfl⟩

/-- Numbers 19:16 (Pym 57, 3420). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Het, .Lamed, .Lamed],
    [.Het, .Resh, .Bet],
    [.Alef, .Vav],
    [.Bet, .Mem, .Tav],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Qof, .Bet, .Resh],
    [.Yod, .Tet, .Mem, .Alef],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 57 ∧ verseTotal .Hebrew v1_300 = 3420 := ⟨rfl, rfl⟩

/-- Numbers 19:17 (Pym 42, 2894). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Lamed, .Tet, .Mem, .Alef],
    [.Mem, .Ayin, .Pe, .Resh],
    [.Shin, .Resh, .Pe, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed, .Yod]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 42 ∧ verseTotal .Hebrew v1_301 = 2894 := ⟨rfl, rfl⟩

/-- Numbers 19:18 (Pym 88, 4337). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Alef, .Zayin, .Vav, .Bet],
    [.Vav, .Tet, .Bet, .Lamed],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Het, .Lamed, .Lamed],
    [.Alef, .Vav],
    [.Bet, .Mem, .Tav],
    [.Alef, .Vav],
    [.Bet, .Qof, .Bet, .Resh]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 88 ∧ verseTotal .Hebrew v1_302 = 4337 := ⟨rfl, rfl⟩

/-- Numbers 19:19 (Pym 75, 3059). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .He],
    [.He, .Tet, .He, .Resh],
    [.Ayin, .Lamed],
    [.He, .Tet, .Mem, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Het, .Tet, .Alef, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .He, .Resh],
    [.Bet, .Ayin, .Resh, .Bet]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 75 ∧ verseTotal .Hebrew v1_303 = 3059 := ⟨rfl, rfl⟩

/-- Numbers 19:20 (Pym 76, 4658). -/
def v1_304 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tet, .Mem, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Het, .Tet, .Alef],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Qof, .He, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Tet, .Mem, .Alef],
    [.Mem, .Yod],
    [.Nun, .Dalet, .He],
    [.Lamed, .Alef],
    [.Zayin, .Resh, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 76 ∧ verseTotal .Hebrew v1_304 = 4658 := ⟨rfl, rfl⟩

/-- Numbers 19:21 (Pym 57, 2135). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Mem, .Zayin, .He],
    [.Mem, .Yod],
    [.He, .Nun, .Dalet, .He],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .He, .Nun, .Gimel, .Ayin],
    [.Bet, .Mem, .Yod],
    [.He, .Nun, .Dalet, .He],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 57 ∧ verseTotal .Hebrew v1_305 = 2135 := ⟨rfl, rfl⟩

/-- Numbers 19:22 (Pym 39, 2533). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.He, .Tet, .Mem, .Alef],
    [.Yod, .Tet, .Mem, .Alef],
    [.Vav, .He, .Nun, .Pe, .Shin],
    [.He, .Nun, .Gimel, .Ayin, .Tav],
    [.Tav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 39 ∧ verseTotal .Hebrew v1_306 = 2533 := ⟨rfl, rfl⟩

/-- Numbers 20:1 (Pym 63, 5387). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Vav, .Tav, .Mem, .Tav],
    [.Shin, .MemFinal],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Qof, .Bet, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 63 ∧ verseTotal .Hebrew v1_307 = 5387 := ⟨rfl, rfl⟩

/-- Numbers 20:2 (Pym 31, 1220). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 31 ∧ verseTotal .Hebrew v1_308 = 1220 := ⟨rfl, rfl⟩

/-- Numbers 20:3 (Pym 47, 1851). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Vav, .Lamed, .Vav],
    [.Gimel, .Vav, .Ayin, .Nun, .Vav],
    [.Bet, .Gimel, .Vav, .Ayin],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 47 ∧ verseTotal .Hebrew v1_309 = 1851 := ⟨rfl, rfl⟩

/-- Numbers 20:4 (Pym 46, 2665). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.He, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Bet, .Ayin, .Yod, .Resh, .Nun, .Vav]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 46 ∧ verseTotal .Hebrew v1_310 = 2665 := ⟨rfl, rfl⟩

/-- Numbers 20:5 (Pym 74, 4781). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Nun, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Tav, .Alef, .Nun, .He],
    [.Vav, .Gimel, .Pe, .NunFinal],
    [.Vav, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 74 ∧ verseTotal .Hebrew v1_311 = 4781 := ⟨rfl, rfl⟩

/-- Numbers 20:6 (Pym 61, 2399). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Qof, .He, .Lamed],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 61 ∧ verseTotal .Hebrew v1_312 = 2399 := ⟨rfl, rfl⟩

/-- Numbers 20:7 (Pym 18, 895). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 18 ∧ verseTotal .Hebrew v1_313 = 895 := ⟨rfl, rfl⟩

/-- Numbers 20:8 (Pym 97, 6544). -/
def v1_314 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Alef, .Tav],
    [.He, .Mem, .Tet, .He],
    [.Vav, .He, .Qof, .He, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Yod, .Mem, .Yod, .Vav],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Vav, .He, .Shin, .Qof, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Ayin, .Yod, .Resh, .MemFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 97 ∧ verseTotal .Hebrew v1_314 = 6544 := ⟨rfl, rfl⟩

/-- Numbers 20:9 (Pym 30, 1793). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Tet, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 30 ∧ verseTotal .Hebrew v1_315 = 1793 := ⟨rfl, rfl⟩

/-- Numbers 20:10 (Pym 69, 3349). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Qof, .He, .Lamed],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.He, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .NunFinal],
    [.He, .Samekh, .Lamed, .Ayin],
    [.He, .Zayin, .He],
    [.Nun, .Vav, .Tsadi, .Yod, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 69 ∧ verseTotal .Hebrew v1_316 = 3349 := ⟨rfl, rfl⟩

/-- Numbers 20:11 (Pym 57, 3899). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Bet, .Mem, .Tet, .He, .Vav],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Tav],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Bet, .Ayin, .Yod, .Resh, .MemFinal]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 57 ∧ verseTotal .Hebrew v1_317 = 3899 := ⟨rfl, rfl⟩

/-- Numbers 20:12 (Pym 90, 5814). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Yod, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Alef, .Mem, .Nun, .Tav, .MemFinal],
    [.Bet, .Yod],
    [.Lamed, .He, .Qof, .Dalet, .Yod, .Shin, .Nun, .Yod],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Qof, .He, .Lamed],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 90 ∧ verseTotal .Hebrew v1_318 = 5814 := ⟨rfl, rfl⟩

/-- Numbers 20:13 (Pym 37, 2558). -/
def v1_319 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Bet, .MemFinal]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 37 ∧ verseTotal .Hebrew v1_319 = 2558 := ⟨rfl, rfl⟩

/-- Numbers 20:14 (Pym 66, 5172). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Lamed, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef, .Tav, .Nun, .Vav]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 66 ∧ verseTotal .Hebrew v1_320 = 5172 := ⟨rfl, rfl⟩

/-- Numbers 20:15 (Pym 56, 3435). -/
def v1_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Vav, .Nun, .Shin, .Bet],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Ayin, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 56 ∧ verseTotal .Hebrew v1_321 = 3435 := ⟨rfl, rfl⟩

/-- Numbers 20:16 (Pym 65, 3136). -/
def v1_322 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Qof, .Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Nun, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Ayin, .Yod, .Resh],
    [.Qof, .Tsadi, .He],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 65 ∧ verseTotal .Hebrew v1_322 = 3136 := ⟨rfl, rfl⟩

/-- Numbers 20:17 (Pym 78, 4633). -/
def v1_323 : VerseOf .Hebrew := [
    [.Nun, .Ayin, .Bet, .Resh, .He],
    [.Nun, .Alef],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Bet, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Kaf, .Resh, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Tav, .He],
    [.Mem, .Yod],
    [.Bet, .Alef, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Tet, .He],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Bet, .Resh],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 78 ∧ verseTotal .Hebrew v1_323 = 4633 := ⟨rfl, rfl⟩

/-- Numbers 20:18 (Pym 36, 2255). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Bet, .Yod],
    [.Pe, .NunFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .KafFinal]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 36 ∧ verseTotal .Hebrew v1_324 = 2255 := ⟨rfl, rfl⟩

/-- Numbers 20:19 (Pym 74, 4650). -/
def v1_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Samekh, .Lamed, .He],
    [.Nun, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Yod, .Mem, .Yod, .KafFinal],
    [.Nun, .Shin, .Tav, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Mem, .Qof, .Nun, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Kaf, .Resh, .MemFinal],
    [.Resh, .Qof],
    [.Alef, .Yod, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Ayin, .Bet, .Resh, .He]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 74 ∧ verseTotal .Hebrew v1_325 = 4650 := ⟨rfl, rfl⟩

/-- Numbers 20:20 (Pym 39, 2135). -/
def v1_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Bet, .Ayin, .MemFinal],
    [.Kaf, .Bet, .Dalet],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 39 ∧ verseTotal .Hebrew v1_326 = 2135 := ⟨rfl, rfl⟩

/-- Numbers 20:21 (Pym 40, 2637). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Gimel, .Bet, .Lamed, .Vav],
    [.Vav, .Yod, .Tet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 40 ∧ verseTotal .Hebrew v1_327 = 2637 := ⟨rfl, rfl⟩

/-- Numbers 20:22 (Pym 33, 1773). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.He, .Resh],
    [.He, .He, .Resh]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 33 ∧ verseTotal .Hebrew v1_328 = 1773 := ⟨rfl, rfl⟩

/-- Numbers 20:23 (Pym 44, 2123). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .He, .Resh],
    [.He, .He, .Resh],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 44 ∧ verseTotal .Hebrew v1_329 = 2123 := ⟨rfl, rfl⟩

/-- Numbers 20:24 (Pym 65, 5078). -/
def v1_330 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Resh, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Lamed, .Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .He]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 65 ∧ verseTotal .Hebrew v1_330 = 5078 := ⟨rfl, rfl⟩

/-- Numbers 20:25 (Pym 31, 2505). -/
def v1_331 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Vav, .He, .Ayin, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.He, .Resh],
    [.He, .He, .Resh]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 31 ∧ verseTotal .Hebrew v1_331 = 2505 := ⟨rfl, rfl⟩

/-- Numbers 20:26 (Pym 49, 4232). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Shin, .Tet],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .He, .Lamed, .Bet, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Vav, .Mem, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 49 ∧ verseTotal .Hebrew v1_332 = 4232 := ⟨rfl, rfl⟩

/-- Numbers 20:27 (Pym 41, 2251). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .He, .Resh],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 41 ∧ verseTotal .Hebrew v1_333 = 2251 := ⟨rfl, rfl⟩

/-- Numbers 20:28 (Pym 74, 6333). -/
def v1_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Tet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Shin, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Mem, .NunFinal],
    [.He, .He, .Resh]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 74 ∧ verseTotal .Hebrew v1_334 = 6333 := ⟨rfl, rfl⟩

/-- Numbers 20:29 (Pym 49, 3162). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Kaf, .Yod],
    [.Gimel, .Vav, .Ayin],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 49 ∧ verseTotal .Hebrew v1_335 = 3162 := ⟨rfl, rfl⟩

/-- Numbers 21:1 (Pym 64, 4224). -/
def v1_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Resh, .Dalet],
    [.Yod, .Shin, .Bet],
    [.He, .Nun, .Gimel, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Alef, .Tav, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Shin, .Bet, .Yod]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 64 ∧ verseTotal .Hebrew v1_336 = 4224 := ⟨rfl, rfl⟩

/-- Numbers 21:2 (Pym 56, 4673). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .He, .Het, .Resh, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 56 ∧ verseTotal .Hebrew v1_337 = 4673 := ⟨rfl, rfl⟩

/-- Numbers 21:3 (Pym 63, 4746). -/
def v1_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Yod, .Het, .Resh, .MemFinal],
    [.Alef, .Tav, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Het, .Resh, .Mem, .He]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 63 ∧ verseTotal .Hebrew v1_338 = 4746 := ⟨rfl, rfl⟩

/-- Numbers 21:4 (Pym 47, 3431). -/
def v1_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .He, .Resh],
    [.He, .He, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Lamed, .Samekh, .Bet, .Bet],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Tav, .Qof, .Tsadi, .Resh],
    [.Nun, .Pe, .Shin],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 47 ∧ verseTotal .Hebrew v1_339 = 3431 := ⟨rfl, rfl⟩

/-- Numbers 21:5 (Pym 77, 3926). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Shin, .He],
    [.Lamed, .Mem, .He],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Nun, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Pe, .Shin, .Nun, .Vav],
    [.Qof, .Tsadi, .He],
    [.Bet, .Lamed, .Het, .MemFinal],
    [.He, .Qof, .Lamed, .Qof, .Lamed]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 77 ∧ verseTotal .Hebrew v1_340 = 3926 := ⟨rfl, rfl⟩

/-- Numbers 21:6 (Pym 51, 4198). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Het, .Shin, .Yod, .MemFinal],
    [.He, .Shin, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Shin, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 51 ∧ verseTotal .Hebrew v1_341 = 4198 := ⟨rfl, rfl⟩

/-- Numbers 21:7 (Pym 80, 4135). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh, .Nun, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .KafFinal],
    [.He, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Het, .Shin],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Dalet],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 80 ∧ verseTotal .Hebrew v1_342 = 4135 := ⟨rfl, rfl⟩

/-- Numbers 21:8 (Pym 54, 3737). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Shin, .Resh, .PeFinal],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Nun, .Samekh],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Vav, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Het, .Yod]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 54 ∧ verseTotal .Hebrew v1_343 = 3737 := ⟨rfl, rfl⟩

/-- Numbers 21:9 (Pym 61, 5149). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Nun, .Het, .Shin],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Yod, .Shin, .Mem, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Nun, .Samekh],
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Nun, .Shin, .KafFinal],
    [.He, .Nun, .Het, .Shin],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .He, .Bet, .Yod, .Tet],
    [.Alef, .Lamed],
    [.Nun, .Het, .Shin],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Het, .Yod]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 61 ∧ verseTotal .Hebrew v1_344 = 5149 := ⟨rfl, rfl⟩

/-- Numbers 21:10 (Pym 22, 1240). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Alef, .Bet, .Tav]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 22 ∧ verseTotal .Hebrew v1_345 = 1240 := ⟨rfl, rfl⟩

/-- Numbers 21:11 (Pym 50, 3072). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Alef, .Bet, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 50 ∧ verseTotal .Hebrew v1_346 = 3072 := ⟨rfl, rfl⟩

/-- Numbers 21:12 (Pym 19, 947). -/
def v1_347 : VerseOf .Hebrew := [
    [.Mem, .Shin, .MemFinal],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Het, .Lamed],
    [.Zayin, .Resh, .Dalet]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 19 ∧ verseTotal .Hebrew v1_347 = 947 := ⟨rfl, rfl⟩

/-- Numbers 21:13 (Pym 74, 3319). -/
def v1_348 : VerseOf .Hebrew := [
    [.Mem, .Shin, .MemFinal],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Yod, .Tsadi, .Alef],
    [.Mem, .Gimel, .Bet, .Vav, .Lamed],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Yod, .NunFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Alef, .Mem, .Resh, .Yod]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 74 ∧ verseTotal .Hebrew v1_348 = 3319 := ⟨rfl, rfl⟩

/-- Numbers 21:14 (Pym 45, 2731). -/
def v1_349 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Het, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Vav, .He, .Bet],
    [.Bet, .Samekh, .Vav, .Pe, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 45 ∧ verseTotal .Hebrew v1_349 = 2731 := ⟨rfl, rfl⟩

/-- Numbers 21:15 (Pym 36, 2617). -/
def v1_350 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Dalet],
    [.He, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .He],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Ayin, .Resh],
    [.Vav, .Nun, .Shin, .Ayin, .NunFinal],
    [.Lamed, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 36 ∧ verseTotal .Hebrew v1_350 = 2617 := ⟨rfl, rfl⟩

/-- Numbers 21:16 (Pym 48, 3241). -/
def v1_351 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .He],
    [.He, .Vav, .Alef],
    [.He, .Bet, .Alef, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .He],
    [.Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 48 ∧ verseTotal .Hebrew v1_351 = 3241 := ⟨rfl, rfl⟩

/-- Numbers 21:17 (Pym 33, 2877). -/
def v1_352 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Shin, .Yod, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Alef, .Resh],
    [.Ayin, .Nun, .Vav],
    [.Lamed, .He]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 33 ∧ verseTotal .Hebrew v1_352 = 2877 := ⟨rfl, rfl⟩

/-- Numbers 21:18 (Pym 46, 3413). -/
def v1_353 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh],
    [.Het, .Pe, .Resh, .Vav, .He],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Resh, .Vav, .He],
    [.Nun, .Dalet, .Yod, .Bet, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Mem, .Het, .Qof, .Qof],
    [.Bet, .Mem, .Shin, .Ayin, .Nun, .Tav, .MemFinal],
    [.Vav, .Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Tav, .Nun, .He]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 46 ∧ verseTotal .Hebrew v1_353 = 3413 := ⟨rfl, rfl⟩

/-- Numbers 21:19 (Pym 24, 1293). -/
def v1_354 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tav, .Nun, .He],
    [.Nun, .Het, .Lamed, .Yod, .Alef, .Lamed],
    [.Vav, .Mem, .Nun, .Het, .Lamed, .Yod, .Alef, .Lamed],
    [.Bet, .Mem, .Vav, .Tav]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 24 ∧ verseTotal .Hebrew v1_354 = 1293 := ⟨rfl, rfl⟩

/-- Numbers 21:20 (Pym 46, 3224). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Mem, .Vav, .Tav],
    [.He, .Gimel, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Samekh, .Gimel, .He],
    [.Vav, .Nun, .Shin, .Qof, .Pe, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Shin, .Yod, .Mem, .NunFinal]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 46 ∧ verseTotal .Hebrew v1_355 = 3224 := ⟨rfl, rfl⟩

/-- Numbers 21:21 (Pym 34, 1812). -/
def v1_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 34 ∧ verseTotal .Hebrew v1_356 = 1812 := ⟨rfl, rfl⟩

/-- Numbers 21:22 (Pym 59, 3677). -/
def v1_357 : VerseOf .Hebrew := [
    [.Alef, .Ayin, .Bet, .Resh, .He],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Tet, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Kaf, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Tav, .He],
    [.Mem, .Yod],
    [.Bet, .Alef, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Lamed, .KafFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Bet, .Resh],
    [.Gimel, .Bet, .Lamed, .KafFinal]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 59 ∧ verseTotal .Hebrew v1_357 = 3677 := ⟨rfl, rfl⟩

/-- Numbers 21:23 (Pym 80, 5175). -/
def v1_358 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Gimel, .Bet, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Tsadi, .He],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 80 ∧ verseTotal .Hebrew v1_358 = 5175 := ⟨rfl, rfl⟩

/-- Numbers 21:24 (Pym 61, 3347). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Yod, .Resh, .Shin],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Mem, .Alef, .Resh, .Nun, .NunFinal],
    [.Ayin, .Dalet],
    [.Yod, .Bet, .Qof],
    [.Ayin, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Zayin],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 61 ∧ verseTotal .Hebrew v1_359 = 3347 := ⟨rfl, rfl⟩

/-- Numbers 21:25 (Pym 57, 3822). -/
def v1_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Bet, .Nun, .Tav, .Yod, .He]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 57 ∧ verseTotal .Hebrew v1_360 = 3822 := ⟨rfl, rfl⟩

/-- Numbers 21:26 (Pym 69, 3318). -/
def v1_361 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Ayin, .Yod, .Resh],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Resh, .Nun, .NunFinal]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 69 ∧ verseTotal .Hebrew v1_361 = 3318 := ⟨rfl, rfl⟩

/-- Numbers 21:27 (Pym 41, 2630). -/
def v1_362 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Tav, .Bet, .Nun, .He],
    [.Vav, .Tav, .Kaf, .Vav, .Nun, .NunFinal],
    [.Ayin, .Yod, .Resh],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 41 ∧ verseTotal .Hebrew v1_362 = 2630 := ⟨rfl, rfl⟩

/-- Numbers 21:28 (Pym 49, 2999). -/
def v1_363 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.Yod, .Tsadi, .Alef, .He],
    [.Mem, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Lamed, .He, .Bet, .He],
    [.Mem, .Qof, .Resh, .Yod, .Tav],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Alef, .Kaf, .Lamed, .He],
    [.Ayin, .Resh],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Bet, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .Nun, .NunFinal]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 49 ∧ verseTotal .Hebrew v1_363 = 2999 := ⟨rfl, rfl⟩

/-- Numbers 21:29 (Pym 55, 3429). -/
def v1_364 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Bet, .Dalet, .Tav],
    [.Ayin, .MemFinal],
    [.Kaf, .Mem, .Vav, .Shin],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Vav],
    [.Bet, .Shin, .Bet, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 55 ∧ verseTotal .Hebrew v1_364 = 3429 := ⟨rfl, rfl⟩

/-- Numbers 21:30 (Pym 40, 2075). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Yod, .Resh, .MemFinal],
    [.Alef, .Bet, .Dalet],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Dalet, .Yod, .Bet, .Vav, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Nun, .Pe, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Yod, .Dalet, .Bet, .Alef]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 40 ∧ verseTotal .Hebrew v1_365 = 2075 := ⟨rfl, rfl⟩

/-- Numbers 21:31 (Pym 18, 1408). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Alef, .Mem, .Resh, .Yod]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 18 ∧ verseTotal .Hebrew v1_366 = 1408 := ⟨rfl, rfl⟩

/-- Numbers 21:32 (Pym 46, 4217). -/
def v1_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Lamed, .Resh, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Yod, .Yod, .Resh, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 46 ∧ verseTotal .Hebrew v1_367 = 4217 := ⟨rfl, rfl⟩

/-- Numbers 21:33 (Pym 57, 2881). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Dalet, .Resh, .Ayin, .Yod]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 57 ∧ verseTotal .Hebrew v1_368 = 2881 := ⟨rfl, rfl⟩

/-- Numbers 21:34 (Pym 92, 8132). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 92 ∧ verseTotal .Hebrew v1_369 = 8132 := ⟨rfl, rfl⟩

/-- Numbers 21:35 (Pym 51, 4309). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Vav, .Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 51 ∧ verseTotal .Hebrew v1_370 = 4309 := ⟨rfl, rfl⟩

/-- Numbers 22:1 (Pym 41, 2394). -/
def v1_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 41 ∧ verseTotal .Hebrew v1_371 = 2394 := ⟨rfl, rfl⟩

/-- Numbers 22:2 (Pym 33, 2926). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Bet, .Lamed, .Qof],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh, .Yod]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 33 ∧ verseTotal .Hebrew v1_372 = 2926 := ⟨rfl, rfl⟩

/-- Numbers 22:3 (Pym 45, 1890). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Resh],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Qof, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 45 ∧ verseTotal .Hebrew v1_373 = 1890 := ⟨rfl, rfl⟩

/-- Numbers 22:4 (Pym 85, 5126). -/
def v1_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Tav, .He],
    [.Yod, .Lamed, .Het, .Kaf, .Vav],
    [.He, .Qof, .He, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed, .Het, .KafFinal],
    [.He, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Yod, .Resh, .Qof],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Lamed, .Qof],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 85 ∧ verseTotal .Hebrew v1_374 = 5126 := ⟨rfl, rfl⟩

/-- Numbers 22:5 (Pym 96, 5770). -/
def v1_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Pe, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Nun, .He, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Mem, .Mem, .Lamed, .Yod]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 96 ∧ verseTotal .Hebrew v1_375 = 5770 := ⟨rfl, rfl⟩

/-- Numbers 22:6 (Pym 92, 6528). -/
def v1_376 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Alef, .Resh, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Nun, .Kaf, .He],
    [.Bet, .Vav],
    [.Vav, .Alef, .Gimel, .Resh, .Shin, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Resh, .KafFinal],
    [.Mem, .Bet, .Resh, .KafFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Tav, .Alef, .Resh],
    [.Yod, .Vav, .Alef, .Resh]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 92 ∧ verseTotal .Hebrew v1_376 = 6528 := ⟨rfl, rfl⟩

/-- Numbers 22:7 (Pym 60, 1698). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Lamed, .Qof]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 60 ∧ verseTotal .Hebrew v1_377 = 1698 := ⟨rfl, rfl⟩

/-- Numbers 22:8 (Pym 67, 3933). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Yod, .Nun, .Vav],
    [.Pe, .He],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .Resh, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .MemFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 67 ∧ verseTotal .Hebrew v1_378 = 3933 := ⟨rfl, rfl⟩

/-- Numbers 22:9 (Pym 35, 1162). -/
def v1_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 35 ∧ verseTotal .Hebrew v1_379 = 1162 := ⟨rfl, rfl⟩

/-- Numbers 22:10 (Pym 38, 1593). -/
def v1_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Lamed, .Qof],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 38 ∧ verseTotal .Hebrew v1_380 = 1593 := ⟨rfl, rfl⟩

/-- Numbers 22:11 (Pym 65, 3858). -/
def v1_381 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Samekh],
    [.Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Tav, .He],
    [.Lamed, .Kaf, .He],
    [.Qof, .Bet, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Gimel, .Resh, .Shin, .Tav, .Yod, .Vav]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 65 ∧ verseTotal .Hebrew v1_381 = 3858 := ⟨rfl, rfl⟩

/-- Numbers 22:12 (Pym 44, 2570). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .KafFinal],
    [.Ayin, .Mem, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 44 ∧ verseTotal .Hebrew v1_382 = 2570 := ⟨rfl, rfl⟩

/-- Numbers 22:13 (Pym 56, 3212). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Bet, .Lamed, .Qof],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tav, .Tav, .Yod],
    [.Lamed, .He, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 56 ∧ verseTotal .Hebrew v1_383 = 3212 := ⟨rfl, rfl⟩

/-- Numbers 22:14 (Pym 43, 1632). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Shin, .Resh, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Alef, .NunFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 43 ∧ verseTotal .Hebrew v1_384 = 1632 := ⟨rfl, rfl⟩

/-- Numbers 22:15 (Pym 32, 1716). -/
def v1_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Lamed, .Qof],
    [.Shin, .Lamed, .Het],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Kaf, .Bet, .Dalet, .Yod, .MemFinal],
    [.Mem, .Alef, .Lamed, .He]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 32 ∧ verseTotal .Hebrew v1_385 = 1716 := ⟨rfl, rfl⟩

/-- Numbers 22:16 (Pym 48, 2101). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Qof],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Mem, .Nun, .Ayin],
    [.Mem, .He, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 48 ∧ verseTotal .Hebrew v1_386 = 2101 := ⟨rfl, rfl⟩

/-- Numbers 22:17 (Pym 49, 2555). -/
def v1_387 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.Alef, .Kaf, .Bet, .Dalet, .KafFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Vav, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Qof, .Bet, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 49 ∧ verseTotal .Hebrew v1_387 = 2555 := ⟨rfl, rfl⟩

/-- Numbers 22:18 (Pym 84, 4104). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Bet, .Lamed, .Qof],
    [.Alef, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Bet, .Lamed, .Qof],
    [.Mem, .Lamed, .Alef],
    [.Bet, .Yod, .Tav, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Qof, .Tet, .Nun, .He],
    [.Alef, .Vav],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 84 ∧ verseTotal .Hebrew v1_388 = 4104 := ⟨rfl, rfl⟩

/-- Numbers 22:19 (Pym 42, 2051). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Bet, .Vav],
    [.Nun, .Alef],
    [.Bet, .Zayin, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Dalet, .Ayin, .He],
    [.Mem, .He],
    [.Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Yod]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 42 ∧ verseTotal .Hebrew v1_389 = 2051 := ⟨rfl, rfl⟩

/-- Numbers 22:20 (Pym 78, 4710). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Bet, .Alef, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .KafFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 78 ∧ verseTotal .Hebrew v1_390 = 4710 := ⟨rfl, rfl⟩

/-- Numbers 22:21 (Pym 36, 2521). -/
def v1_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Het, .Bet, .Shin],
    [.Alef, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 36 ∧ verseTotal .Hebrew v1_391 = 2521 := ⟨rfl, rfl⟩

/-- Numbers 22:22 (Pym 69, 3395). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Shin, .Tet, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Shin, .Nun, .Yod],
    [.Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 69 ∧ verseTotal .Hebrew v1_392 = 3395 := ⟨rfl, rfl⟩

/-- Numbers 22:23 (Pym 85, 6302). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tsadi, .Bet],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Het, .Resh, .Bet, .Vav],
    [.Shin, .Lamed, .Vav, .Pe, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Tav, .Tet],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Lamed, .He, .Tet, .Tav, .He],
    [.He, .Dalet, .Resh, .KafFinal]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 85 ∧ verseTotal .Hebrew v1_393 = 6302 := ⟨rfl, rfl⟩

/-- Numbers 22:24 (Pym 38, 1534). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Shin, .Ayin, .Vav, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Resh],
    [.Mem, .Zayin, .He],
    [.Vav, .Gimel, .Dalet, .Resh],
    [.Mem, .Zayin, .He]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 38 ∧ verseTotal .Hebrew v1_394 = 1534 := ⟨rfl, rfl⟩

/-- Numbers 22:25 (Pym 59, 4739). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Lamed, .Het, .TsadiFinal],
    [.Alef, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Tav, .Lamed, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Lamed, .He, .Kaf, .Tav, .He]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 59 ∧ verseTotal .Hebrew v1_395 = 4739 := ⟨rfl, rfl⟩

/-- Numbers 22:26 (Pym 53, 2939). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Tsadi, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Lamed, .Nun, .Tet, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 53 ∧ verseTotal .Hebrew v1_396 = 2939 := ⟨rfl, rfl⟩

/-- Numbers 22:27 (Pym 55, 4753). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Resh, .Bet, .TsadiFinal],
    [.Tav, .Het, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Bet, .Mem, .Qof, .Lamed]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 55 ∧ verseTotal .Hebrew v1_397 = 4753 := ⟨rfl, rfl⟩

/-- Numbers 22:28 (Pym 55, 4637). -/
def v1_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .Yod, .Tav, .Nun, .Yod],
    [.Zayin, .He],
    [.Shin, .Lamed, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 55 ∧ verseTotal .Hebrew v1_398 = 4637 := ⟨rfl, rfl⟩

/-- Numbers 22:29 (Pym 46, 3588). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Tav, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Tav, .Ayin, .Lamed, .Lamed, .Tav],
    [.Bet, .Yod],
    [.Lamed, .Vav],
    [.Yod, .Shin],
    [.Het, .Resh, .Bet],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.He, .Resh, .Gimel, .Tav, .Yod, .KafFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 46 ∧ verseTotal .Hebrew v1_399 = 3588 := ⟨rfl, rfl⟩
