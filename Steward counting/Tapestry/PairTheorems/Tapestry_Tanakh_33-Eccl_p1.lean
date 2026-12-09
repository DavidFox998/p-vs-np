/-!
# The Tapestry — Tanakh 33-Eccl, part 1 of 1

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


/-- Ecclesiastes 1:1 (Pym 23, 1495). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Qof, .He, .Lamed, .Tav],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 23 ∧ verseTotal .Hebrew v0_0 = 1495 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:2 (Pym 29, 1116). -/
def v0_1 : VerseOf .Hebrew := [
    [.He, .Bet, .Lamed],
    [.He, .Bet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Qof, .He, .Lamed, .Tav],
    [.He, .Bet, .Lamed],
    [.He, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.He, .Bet, .Lamed]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 29 ∧ verseTotal .Hebrew v0_1 = 1116 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:3 (Pym 30, 2887). -/
def v0_2 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Vav],
    [.Shin, .Yod, .Ayin, .Mem, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 30 ∧ verseTotal .Hebrew v0_2 = 2887 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:4 (Pym 26, 1476). -/
def v0_3 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Vav, .Resh],
    [.Bet, .Alef],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Tav]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 26 ∧ verseTotal .Hebrew v0_3 = 1476 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:5 (Pym 36, 2709). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Bet, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Shin, .Vav, .Alef, .PeFinal],
    [.Zayin, .Vav, .Resh, .Het],
    [.He, .Vav, .Alef],
    [.Shin, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 36 ∧ verseTotal .Hebrew v0_4 = 2709 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:6 (Pym 52, 2206). -/
def v0_5 : VerseOf .Hebrew := [
    [.He, .Vav, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .Samekh, .Vav, .Bet, .Bet],
    [.Alef, .Lamed],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Samekh, .Vav, .Bet, .Bet],
    [.Samekh, .Bet, .Bet],
    [.He, .Vav, .Lamed, .KafFinal],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .Ayin, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Vav],
    [.Shin, .Bet],
    [.He, .Resh, .Vav, .Het]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 52 ∧ verseTotal .Hebrew v0_5 = 2206 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:7 (Pym 60, 2615). -/
def v0_6 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .MemFinal],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .He, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .MemFinal],
    [.Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 60 ∧ verseTotal .Hebrew v0_6 = 2615 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:8 (Pym 54, 3674). -/
def v0_7 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Yod, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Ayin, .Yod, .NunFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Lamed, .Alef],
    [.Alef, .Zayin, .NunFinal],
    [.Mem, .Shin, .Mem, .Ayin]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 54 ∧ verseTotal .Hebrew v0_7 = 3674 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:9 (Pym 46, 4062). -/
def v0_8 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Shin, .He, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Yod, .He, .Yod, .He],
    [.Vav, .Mem, .He],
    [.Shin, .Nun, .Ayin, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Yod, .Ayin, .Shin, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Dalet, .Shin],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 46 ∧ verseTotal .Hebrew v0_8 = 4062 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:10 (Pym 45, 2848). -/
def v0_9 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .He],
    [.Zayin, .He],
    [.Het, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Kaf, .Bet, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Nun, .Vav]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 45 ∧ verseTotal .Hebrew v0_9 = 2848 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:11 (Pym 57, 2848). -/
def v0_10 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Shin, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Het, .Resh, .Nun, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 57 ∧ verseTotal .Hebrew v0_10 = 2848 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:12 (Pym 29, 2350). -/
def v0_11 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Qof, .He, .Lamed, .Tav],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 29 ∧ verseTotal .Hebrew v0_11 = 2350 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:13 (Pym 76, 6599). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Vav, .Lamed, .Tav, .Vav, .Resh],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Nun, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav],
    [.Bet, .Vav]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 76 ∧ verseTotal .Hebrew v0_12 = 6599 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:14 (Pym 45, 4770). -/
def v0_13 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .Ayin, .Shin, .Vav],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .He, .Nun, .He],
    [.He, .Kaf, .Lamed],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Vav, .Het]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 45 ∧ verseTotal .Hebrew v0_13 = 4770 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:15 (Pym 32, 2151). -/
def v0_14 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Tav, .Qof, .NunFinal],
    [.Vav, .Het, .Samekh, .Resh, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Mem, .Nun, .Vav, .Tav]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 32 ∧ verseTotal .Hebrew v0_14 = 2151 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:16 (Pym 81, 4859). -/
def v0_15 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.He, .Nun, .He],
    [.He, .Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Vav, .He, .Vav, .Samekh, .Pe, .Tav, .Yod],
    [.Het, .Kaf, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Resh, .Alef, .He],
    [.He, .Resh, .Bet, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Dalet, .Ayin, .Tav]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 81 ∧ verseTotal .Hebrew v0_15 = 4859 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:17 (Pym 53, 4211). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.He, .Vav, .Lamed, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Kaf, .Lamed, .Vav, .Tav],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Shin, .Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Vav, .Alef],
    [.Resh, .Ayin, .Yod, .Vav, .NunFinal],
    [.Resh, .Vav, .Het]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 53 ∧ verseTotal .Hebrew v0_16 = 4211 := ⟨rfl, rfl⟩

/-- Ecclesiastes 1:18 (Pym 33, 1540). -/
def v0_17 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Resh, .Bet],
    [.Het, .Kaf, .Mem, .He],
    [.Resh, .Bet],
    [.Kaf, .Ayin, .Samekh],
    [.Vav, .Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Dalet, .Ayin, .Tav],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Mem, .Kaf, .Alef, .Vav, .Bet]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 33 ∧ verseTotal .Hebrew v0_17 = 1540 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:1 (Pym 47, 1742). -/
def v0_18 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Alef, .Nun, .Samekh, .Kaf, .He],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Vav, .Resh, .Alef, .He],
    [.Bet, .Tet, .Vav, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Bet, .Lamed]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 47 ∧ verseTotal .Hebrew v0_18 = 1742 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:2 (Pym 28, 2027). -/
def v0_19 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Het, .Vav, .Qof],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Mem, .He, .Vav, .Lamed, .Lamed],
    [.Vav, .Lamed, .Shin, .Mem, .Het, .He],
    [.Mem, .He],
    [.Zayin, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 28 ∧ verseTotal .Hebrew v0_19 = 2027 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:3 (Pym 97, 6753). -/
def v0_20 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Tav, .Yod],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Lamed, .Mem, .Shin, .Vav, .KafFinal],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Yod],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Nun, .He, .Gimel],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Vav, .Lamed, .Alef, .Het, .Zayin],
    [.Bet, .Samekh, .Kaf, .Lamed, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Alef, .He],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .He, .MemFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 97 ∧ verseTotal .Hebrew v0_20 = 6753 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:4 (Pym 33, 2725). -/
def v0_21 : VerseOf .Hebrew := [
    [.He, .Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Nun, .Tet, .Ayin, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 33 ∧ verseTotal .Hebrew v0_21 = 2725 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:5 (Pym 34, 2781). -/
def v0_22 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Gimel, .Nun, .Vav, .Tav],
    [.Vav, .Pe, .Resh, .Dalet, .Samekh, .Yod, .MemFinal],
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .Yod],
    [.Bet, .He, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.Kaf, .Lamed],
    [.Pe, .Resh, .Yod]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 34 ∧ verseTotal .Hebrew v0_22 = 2781 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:6 (Pym 35, 3108). -/
def v0_23 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Resh, .Kaf, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Qof, .Vav, .Tav],
    [.Mem, .He, .MemFinal],
    [.Yod, .Ayin, .Resh],
    [.Tsadi, .Vav, .Mem, .Het],
    [.Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 35 ∧ verseTotal .Hebrew v0_23 = 3108 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:7 (Pym 68, 4164). -/
def v0_24 : VerseOf .Hebrew := [
    [.Qof, .Nun, .Yod, .Tav, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Yod, .He],
    [.Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.Mem, .Qof, .Nun, .He],
    [.Bet, .Qof, .Resh],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.He, .Resh, .Bet, .He],
    [.He, .Yod, .He],
    [.Lamed, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 68 ∧ verseTotal .Hebrew v0_24 = 4164 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:8 (Pym 72, 6327). -/
def v0_25 : VerseOf .Hebrew := [
    [.Kaf, .Nun, .Samekh, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Samekh, .Gimel, .Lamed, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Vav, .Tav],
    [.Vav, .Tav, .Ayin, .Nun, .Vav, .Gimel, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Shin, .Dalet, .He],
    [.Vav, .Shin, .Dalet, .Vav, .Tav]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 72 ∧ verseTotal .Hebrew v0_25 = 6327 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:9 (Pym 44, 2906). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Vav, .He, .Vav, .Samekh, .Pe, .Tav, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .PeFinal],
    [.Het, .Kaf, .Mem, .Tav, .Yod],
    [.Ayin, .Mem, .Dalet, .He],
    [.Lamed, .Yod]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 44 ∧ verseTotal .Hebrew v0_26 = 2906 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:10 (Pym 75, 4254). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tsadi, .Lamed, .Tav, .Yod],
    [.Mem, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Nun, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Mem, .Het, .He],
    [.Kaf, .Yod],
    [.Lamed, .Bet, .Yod],
    [.Shin, .Mem, .Het],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Yod],
    [.Vav, .Zayin, .He],
    [.He, .Yod, .He],
    [.Het, .Lamed, .Qof, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Yod]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 75 ∧ verseTotal .Hebrew v0_27 = 4254 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:11 (Pym 73, 6833). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Shin, .Ayin, .Shin, .Vav],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Bet, .Ayin, .Mem, .Lamed],
    [.Shin, .Ayin, .Mem, .Lamed, .Tav, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Vav, .He, .Nun, .He],
    [.He, .Kaf, .Lamed],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Vav, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 73 ∧ verseTotal .Hebrew v0_28 = 6833 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:12 (Pym 65, 4601). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .He, .Vav, .Lamed, .Lamed, .Vav, .Tav],
    [.Vav, .Samekh, .Kaf, .Lamed, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Mem, .He],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Ayin, .Shin, .Vav, .He, .Vav]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 65 ∧ verseTotal .Hebrew v0_29 = 4601 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:13 (Pym 46, 3999). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Shin, .Yod, .Shin],
    [.Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.Lamed, .Het, .Kaf, .Mem, .He],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Kaf, .Lamed, .Vav, .Tav],
    [.Kaf, .Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Het, .Shin, .KafFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 46 ∧ verseTotal .Hebrew v0_30 = 3999 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:14 (Pym 56, 3318). -/
def v0_31 : VerseOf .Hebrew := [
    [.He, .Het, .Kaf, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .He, .Kaf, .Samekh, .Yod, .Lamed],
    [.Bet, .Het, .Shin, .KafFinal],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Shin, .Mem, .Qof, .Resh, .He],
    [.Alef, .Het, .Dalet],
    [.Yod, .Qof, .Resh, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 56 ∧ verseTotal .Hebrew v0_31 = 3318 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:15 (Pym 69, 4028). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Kaf, .Mem, .Qof, .Resh, .He],
    [.He, .Kaf, .Samekh, .Yod, .Lamed],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .Qof, .Resh, .Nun, .Yod],
    [.Vav, .Lamed, .Mem, .He],
    [.Het, .Kaf, .Mem, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Zayin],
    [.Yod, .Vav, .Tav, .Resh],
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Shin, .Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 69 ∧ verseTotal .Hebrew v0_32 = 4028 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:16 (Pym 67, 2804). -/
def v0_33 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Kaf, .Samekh, .Yod, .Lamed],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Shin, .Kaf, .Bet, .Resh],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.Nun, .Shin, .Kaf, .Het],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.He, .Het, .Kaf, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Kaf, .Samekh, .Yod, .Lamed]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 67 ∧ verseTotal .Hebrew v0_33 = 2804 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:17 (Pym 53, 5267). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Ayin],
    [.Ayin, .Lamed, .Yod],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Shin, .Nun, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Yod],
    [.He, .Kaf, .Lamed],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Vav, .Het]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 53 ∧ verseTotal .Hebrew v0_34 = 5267 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:18 (Pym 51, 4432). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Alef, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Yod],
    [.Shin, .Alef, .Nun, .Yod],
    [.Ayin, .Mem, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Shin, .Alef, .Nun, .Yod, .Het, .Nun, .Vav],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 51 ∧ verseTotal .Hebrew v0_35 = 4432 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:19 (Pym 59, 4102). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.He, .Het, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Vav],
    [.Samekh, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Tet],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Yod],
    [.Shin, .Ayin, .Mem, .Lamed, .Tav, .Yod],
    [.Vav, .Shin, .Het, .Kaf, .Mem, .Tav, .Yod],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 59 ∧ verseTotal .Hebrew v0_36 = 4102 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:20 (Pym 39, 3927). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Bet, .Vav, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Yod, .Alef, .Shin],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Lamed],
    [.Shin, .Ayin, .Mem, .Lamed, .Tav, .Yod],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 39 ∧ verseTotal .Hebrew v0_37 = 3927 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:21 (Pym 65, 3772). -/
def v0_38 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Ayin, .Mem, .Lamed, .Vav],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Vav, .Bet, .Dalet, .Ayin, .Tav],
    [.Vav, .Bet, .Kaf, .Shin, .Resh, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef, .Dalet, .MemFinal],
    [.Shin, .Lamed, .Alef],
    [.Ayin, .Mem, .Lamed],
    [.Bet, .Vav],
    [.Yod, .Tav, .Nun, .Nun, .Vav],
    [.Het, .Lamed, .Qof, .Vav],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .He],
    [.Resh, .Bet, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 65 ∧ verseTotal .Hebrew v0_38 = 3772 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:22 (Pym 42, 2651). -/
def v0_39 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .He],
    [.He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Vav],
    [.Vav, .Bet, .Resh, .Ayin, .Yod, .Vav, .NunFinal],
    [.Lamed, .Bet, .Vav],
    [.Shin, .He, .Vav, .Alef],
    [.Ayin, .Mem, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 42 ∧ verseTotal .Hebrew v0_39 = 2651 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:23 (Pym 48, 1216). -/
def v0_40 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav],
    [.Mem, .Kaf, .Alef, .Bet, .Yod, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Samekh],
    [.Ayin, .Nun, .Yod, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Bet],
    [.Lamed, .Bet, .Vav],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.He, .Vav, .Alef]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 48 ∧ verseTotal .Hebrew v0_40 = 1216 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:24 (Pym 64, 3344). -/
def v0_41 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Tav, .He],
    [.Vav, .He, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Mem, .Lamed, .Vav],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Yod, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Alef]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 64 ∧ verseTotal .Hebrew v0_41 = 3344 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:25 (Pym 22, 765). -/
def v0_42 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Yod],
    [.Yod, .Het, .Vav, .Shin],
    [.Het, .Vav, .TsadiFinal],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 22 ∧ verseTotal .Hebrew v0_42 = 765 := ⟨rfl, rfl⟩

/-- Ecclesiastes 2:26 (Pym 87, 5225). -/
def v0_43 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Shin, .Tet, .Vav, .Bet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Vav, .Lamed, .Het, .Vav, .Tet, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Ayin, .Nun, .Yod, .NunFinal],
    [.Lamed, .Alef, .Samekh, .Vav, .PeFinal],
    [.Vav, .Lamed, .Kaf, .Nun, .Vav, .Samekh],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Vav, .Het]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 87 ∧ verseTotal .Hebrew v0_43 = 5225 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:1 (Pym 23, 2114). -/
def v0_44 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Lamed],
    [.Zayin, .Mem, .NunFinal],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Pe, .TsadiFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 23 ∧ verseTotal .Hebrew v0_44 = 2114 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:2 (Pym 31, 3882). -/
def v0_45 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .Lamed, .Dalet, .Tav],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Ayin, .Tav],
    [.Lamed, .Tet, .Ayin, .Tav],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Ayin, .Qof, .Vav, .Resh],
    [.Nun, .Tet, .Vav, .Ayin]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 31 ∧ verseTotal .Hebrew v0_45 = 3882 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:3 (Pym 30, 3347). -/
def v0_46 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .He, .Resh, .Vav, .Gimel],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Resh, .Pe, .Vav, .Alef],
    [.Ayin, .Tav],
    [.Lamed, .Pe, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 30 ∧ verseTotal .Hebrew v0_46 = 3347 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:4 (Pym 28, 3254). -/
def v0_47 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .Bet, .Kaf, .Vav, .Tav],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Shin, .Het, .Vav, .Qof],
    [.Ayin, .Tav],
    [.Samekh, .Pe, .Vav, .Dalet],
    [.Vav, .Ayin, .Tav],
    [.Resh, .Qof, .Vav, .Dalet]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 28 ∧ verseTotal .Hebrew v0_47 = 3254 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:5 (Pym 43, 3263). -/
def v0_48 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav],
    [.Kaf, .Nun, .Vav, .Samekh],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Tav],
    [.Lamed, .Het, .Bet, .Vav, .Qof],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Resh, .Het, .Qof],
    [.Mem, .Het, .Bet, .Qof]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 43 ∧ verseTotal .Hebrew v0_48 = 3263 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:6 (Pym 29, 3332). -/
def v0_49 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Alef, .Bet, .Dalet],
    [.Ayin, .Tav],
    [.Lamed, .Shin, .Mem, .Vav, .Resh],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .He, .Shin, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 29 ∧ verseTotal .Hebrew v0_49 = 3332 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:7 (Pym 29, 3994). -/
def v0_50 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .Qof, .Resh, .Vav, .Ayin],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Tav, .Pe, .Vav, .Resh],
    [.Ayin, .Tav],
    [.Lamed, .Het, .Shin, .Vav, .Tav],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Dalet, .Bet, .Resh]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 29 ∧ verseTotal .Hebrew v0_50 = 3994 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:8 (Pym 27, 2810). -/
def v0_51 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .Alef, .He, .Bet],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Shin, .Nun, .Alef],
    [.Ayin, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Ayin, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 27 ∧ verseTotal .Hebrew v0_51 = 2810 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:9 (Pym 22, 1752). -/
def v0_52 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Vav, .Shin, .He],
    [.Bet, .Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Ayin, .Mem, .Lamed]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 22 ∧ verseTotal .Hebrew v0_52 = 1752 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:10 (Pym 38, 3000). -/
def v0_53 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Nun, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav],
    [.Bet, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 38 ∧ verseTotal .Hebrew v0_53 = 3000 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:11 (Pym 76, 5927). -/
def v0_54 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Yod, .Pe, .He],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 76 ∧ verseTotal .Hebrew v0_54 = 5927 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:12 (Pym 38, 1964). -/
def v0_55 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Het],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Tet, .Vav, .Bet],
    [.Bet, .Het, .Yod, .Yod, .Vav]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 38 ∧ verseTotal .Hebrew v0_55 = 1964 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:13 (Pym 43, 2590). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Tav, .He],
    [.Vav, .Resh, .Alef, .He],
    [.Tet, .Vav, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Vav],
    [.Mem, .Tav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Alef]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 43 ∧ verseTotal .Hebrew v0_56 = 2590 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:14 (Pym 80, 3848). -/
def v0_57 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .Vav, .Samekh, .Yod, .PeFinal],
    [.Vav, .Mem, .Mem, .Nun, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Gimel, .Resh, .Ayin],
    [.Vav, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Shin, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 80 ∧ verseTotal .Hebrew v0_57 = 3848 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:15 (Pym 44, 3043). -/
def v0_58 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Shin, .He, .Yod, .He],
    [.Kaf, .Bet, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Kaf, .Bet, .Resh],
    [.He, .Yod, .He],
    [.Vav, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Resh, .Dalet, .PeFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 44 ∧ verseTotal .Hebrew v0_58 = 3043 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:16 (Pym 48, 5011). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Shin, .Mem, .He],
    [.He, .Resh, .Shin, .Ayin],
    [.Vav, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Tsadi, .Dalet, .Qof],
    [.Shin, .Mem, .He],
    [.He, .Resh, .Shin, .Ayin]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 48 ∧ verseTotal .Hebrew v0_59 = 5011 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:17 (Pym 58, 4512). -/
def v0_60 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Alef, .Tav],
    [.He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Shin, .Ayin],
    [.Yod, .Shin, .Pe, .Tet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Pe, .TsadiFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Shin, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 58 ∧ verseTotal .Hebrew v0_60 = 4512 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:18 (Pym 54, 3102). -/
def v0_61 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Resh, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .He, .MemFinal],
    [.Bet, .He, .Mem, .He],
    [.He, .Mem, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 54 ∧ verseTotal .Hebrew v0_61 = 3102 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:19 (Pym 84, 3685). -/
def v0_62 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Qof, .Resh, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Mem, .Qof, .Resh, .He],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Mem, .Qof, .Resh, .He],
    [.Alef, .Het, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Mem, .Vav, .Tav],
    [.Zayin, .He],
    [.Kaf, .NunFinal],
    [.Mem, .Vav, .Tav],
    [.Zayin, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Vav, .Mem, .Vav, .Tav, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .Lamed],
    [.He, .Bet, .Lamed]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 84 ∧ verseTotal .Hebrew v0_62 = 3685 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:20 (Pym 40, 1615). -/
def v0_63 : VerseOf .Hebrew := [
    [.He, .Kaf, .Lamed],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.He, .Kaf, .Lamed],
    [.He, .Yod, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Pe, .Resh],
    [.Vav, .He, .Kaf, .Lamed],
    [.Shin, .Bet],
    [.Alef, .Lamed],
    [.He, .Ayin, .Pe, .Resh]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 40 ∧ verseTotal .Hebrew v0_63 = 1615 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:21 (Pym 53, 2084). -/
def v0_64 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Resh, .Vav, .Het],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Ayin, .Lamed, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.He, .Bet, .He, .Mem, .He],
    [.He, .Yod, .Resh, .Dalet, .Tav],
    [.He, .Yod, .Alef],
    [.Lamed, .Mem, .Tet, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 53 ∧ verseTotal .Hebrew v0_64 = 2084 := ⟨rfl, rfl⟩

/-- Ecclesiastes 3:22 (Pym 69, 3696). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Mem, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Mem, .Het],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Lamed, .Qof, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Yod, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Mem, .He],
    [.Shin, .Yod, .He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 69 ∧ verseTotal .Hebrew v0_65 = 3696 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:1 (Pym 86, 6670). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Shin, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Mem, .Ayin, .Tav],
    [.He, .Ayin, .Shin, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Ayin, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Nun, .Het, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 86 ∧ verseTotal .Hebrew v0_66 = 6670 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:2 (Pym 42, 3152). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Het],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Shin, .Kaf, .Bet, .Resh],
    [.Mem, .Tav, .Vav],
    [.Mem, .NunFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Nun, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 42 ∧ verseTotal .Hebrew v0_67 = 3152 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:3 (Pym 55, 5758). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Vav, .Bet],
    [.Mem, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Dalet, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 55 ∧ verseTotal .Hebrew v0_68 = 5758 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:4 (Pym 63, 4949). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Shin, .Resh, .Vav, .NunFinal],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.Qof, .Nun, .Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Vav, .Het]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 63 ∧ verseTotal .Hebrew v0_69 = 4949 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:5 (Pym 24, 1632). -/
def v0_70 : VerseOf .Hebrew := [
    [.He, .Kaf, .Samekh, .Yod, .Lamed],
    [.Het, .Bet, .Qof],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 24 ∧ verseTotal .Hebrew v0_70 = 1632 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:6 (Pym 31, 1981). -/
def v0_71 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .PeFinal],
    [.Nun, .Het, .Tav],
    [.Mem, .Mem, .Lamed, .Alef],
    [.Het, .Pe, .Nun, .Yod, .MemFinal],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Vav, .Het]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 31 ∧ verseTotal .Hebrew v0_71 = 1981 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:7 (Pym 23, 2482). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.He, .Bet, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 23 ∧ verseTotal .Hebrew v0_72 = 2482 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:8 (Pym 96, 5066). -/
def v0_73 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Bet, .NunFinal],
    [.Vav, .Alef, .Het],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .TsadiFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Vav],
    [.Gimel, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Lamed, .Mem, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Mem, .Het, .Samekh, .Resh],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Tet, .Vav, .Bet, .He],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Vav, .Ayin, .Nun, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.He, .Vav, .Alef]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 96 ∧ verseTotal .Hebrew v0_73 = 5066 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:9 (Pym 35, 2185). -/
def v0_74 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Kaf, .Resh],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Mem, .Lamed, .MemFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 35 ∧ verseTotal .Hebrew v0_74 = 2185 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:10 (Pym 49, 2107). -/
def v0_75 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.He, .Alef, .Het, .Dalet],
    [.Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Yod, .Lamed, .Vav],
    [.He, .Alef, .Het, .Dalet],
    [.Shin, .Yod, .Pe, .Vav, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.Lamed, .He, .Qof, .Yod, .Mem, .Vav]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 49 ∧ verseTotal .Hebrew v0_75 = 2107 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:11 (Pym 30, 1089). -/
def v0_76 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef, .Het, .Dalet],
    [.Alef, .Yod, .KafFinal],
    [.Yod, .Het, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 30 ∧ verseTotal .Hebrew v0_76 = 1089 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:12 (Pym 47, 2811). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Tav, .Qof, .Pe, .Vav],
    [.He, .Alef, .Het, .Dalet],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Vav, .He, .Het, .Vav, .Tet],
    [.He, .Mem, .Shin, .Lamed, .Shin],
    [.Lamed, .Alef],
    [.Bet, .Mem, .He, .Resh, .He],
    [.Yod, .Nun, .Tav, .Qof]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 47 ∧ verseTotal .Hebrew v0_77 = 2811 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:13 (Pym 42, 1661). -/
def v0_78 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Yod, .Lamed, .Dalet],
    [.Mem, .Samekh, .Kaf, .NunFinal],
    [.Vav, .Het, .Kaf, .MemFinal],
    [.Mem, .Mem, .Lamed, .KafFinal],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .He, .Zayin, .He, .Resh],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 42 ∧ verseTotal .Hebrew v0_78 = 1661 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:14 (Pym 36, 2191). -/
def v0_79 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Resh, .Shin]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 36 ∧ verseTotal .Hebrew v0_79 = 2191 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:15 (Pym 50, 4721). -/
def v0_80 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.He, .Mem, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .MemFinal],
    [.He, .Yod, .Lamed, .Dalet],
    [.He, .Shin, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 50 ∧ verseTotal .Hebrew v0_80 = 4721 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:16 (Pym 63, 2706). -/
def v0_81 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Qof, .TsadiFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Gimel, .MemFinal],
    [.He, .Alef, .Het, .Resh, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .Yod, .Vav, .NunFinal],
    [.Resh, .Vav, .Het]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 63 ∧ verseTotal .Hebrew v0_81 = 2706 := ⟨rfl, rfl⟩

/-- Ecclesiastes 4:17 (Pym 67, 5441). -/
def v0_82 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Qof, .Resh, .Vav, .Bet],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Mem, .Tav, .Tav],
    [.He, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Ayin]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 67 ∧ verseTotal .Hebrew v0_82 = 5441 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:1 (Pym 81, 3558). -/
def v0_83 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .He, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Mem, .He, .Resh],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Mem, .Ayin, .Tet, .Yod, .MemFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 81 ∧ verseTotal .Hebrew v0_83 = 3558 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:2 (Pym 32, 1228). -/
def v0_84 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.He, .Het, .Lamed, .Vav, .MemFinal],
    [.Bet, .Resh, .Bet],
    [.Ayin, .Nun, .Yod, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Bet, .Resh, .Bet],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 32 ∧ verseTotal .Hebrew v0_84 = 1228 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:3 (Pym 53, 4858). -/
def v0_85 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Het, .Resh],
    [.Lamed, .Shin, .Lamed, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Resh],
    [.Shin, .Lamed, .MemFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 53 ∧ verseTotal .Hebrew v0_85 = 4858 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:4 (Pym 24, 2910). -/
def v0_86 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Resh],
    [.Mem, .Shin, .Tav, .Dalet, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 24 ∧ verseTotal .Hebrew v0_86 = 2910 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:5 (Pym 79, 5282). -/
def v0_87 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Yod, .KafFinal],
    [.Lamed, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Gimel, .Gimel, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Mem, .He],
    [.Yod, .Qof, .Tsadi, .PeFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .Het, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .KafFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 79 ∧ verseTotal .Hebrew v0_87 = 5282 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:6 (Pym 39, 2018). -/
def v0_88 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Resh, .Bet],
    [.Het, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .He, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 39 ∧ verseTotal .Hebrew v0_88 = 2018 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:7 (Pym 66, 4513). -/
def v0_89 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .Qof],
    [.Resh, .Shin],
    [.Vav, .Gimel, .Zayin, .Lamed],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof],
    [.Tav, .Resh, .Alef, .He],
    [.Bet, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Mem, .He],
    [.Ayin, .Lamed],
    [.He, .Het, .Pe, .TsadiFinal],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .He],
    [.Mem, .Ayin, .Lamed],
    [.Gimel, .Bet, .He],
    [.Shin, .Mem, .Resh],
    [.Vav, .Gimel, .Bet, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 66 ∧ verseTotal .Hebrew v0_89 = 4513 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:8 (Pym 26, 1586). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Yod, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Dalet, .He],
    [.Nun, .Ayin, .Bet, .Dalet]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 26 ∧ verseTotal .Hebrew v0_90 = 1586 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:9 (Pym 40, 1445). -/
def v0_91 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Mem, .Yod],
    [.Alef, .He, .Bet],
    [.Bet, .He, .Mem, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef, .He],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 40 ∧ verseTotal .Hebrew v0_91 = 1445 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:10 (Pym 46, 2519). -/
def v0_92 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet, .Vav, .Tav],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Resh, .Bet, .Vav],
    [.Alef, .Vav, .Kaf, .Lamed, .Yod, .He],
    [.Vav, .Mem, .He],
    [.Kaf, .Shin, .Resh, .Vav, .NunFinal],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 46 ∧ verseTotal .Hebrew v0_92 = 2519 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:11 (Pym 54, 3512). -/
def v0_93 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Vav, .Qof, .He],
    [.Shin, .Nun, .Tav],
    [.He, .Ayin, .Bet, .Dalet],
    [.Alef, .MemFinal],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Alef, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .He, .Shin, .Bet, .Ayin],
    [.Lamed, .Ayin, .Shin, .Yod, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Mem, .Nun, .Yod, .Het],
    [.Lamed, .Vav],
    [.Lamed, .Yod, .Shin, .Vav, .NunFinal]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 54 ∧ verseTotal .Hebrew v0_93 = 3512 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:12 (Pym 39, 4678). -/
def v0_94 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Resh, .Ayin, .He],
    [.Het, .Vav, .Lamed, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Mem, .Vav, .Resh],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Resh, .Ayin, .Tav, .Vav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 39 ∧ verseTotal .Hebrew v0_94 = 4678 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:13 (Pym 40, 1351). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Dalet],
    [.He, .Ayin, .Shin, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Ayin, .Nun, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.Vav, .He, .Vav, .Lamed, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 40 ∧ verseTotal .Hebrew v0_95 = 1351 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:14 (Pym 54, 3177). -/
def v0_96 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Alef, .Mem, .Vav],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Kaf, .Shin, .Bet, .Alef],
    [.Vav, .Mem, .Alef, .Vav, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Bet, .Ayin, .Mem, .Lamed, .Vav],
    [.Shin, .Yod, .Lamed, .KafFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 54 ∧ verseTotal .Hebrew v0_96 = 3177 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:15 (Pym 44, 2825). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Zayin, .He],
    [.Resh, .Ayin, .He],
    [.Het, .Vav, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Tav],
    [.Shin, .Bet, .Alef],
    [.Kaf, .NunFinal],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Mem, .He],
    [.Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.Lamed, .Vav],
    [.Shin, .Yod, .Ayin, .Mem, .Lamed],
    [.Lamed, .Resh, .Vav, .Het]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 44 ∧ verseTotal .Hebrew v0_97 = 2825 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:16 (Pym 33, 1254). -/
def v0_98 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Kaf, .Ayin, .Samekh],
    [.He, .Resh, .Bet, .He],
    [.Vav, .Het, .Lamed, .Yod, .Vav],
    [.Vav, .Qof, .Tsadi, .PeFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 33 ∧ verseTotal .Hebrew v0_98 = 1254 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:17 (Pym 96, 7629). -/
def v0_99 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .He],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Vav],
    [.Shin, .Yod, .Ayin, .Mem, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Lamed, .Qof, .Vav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 96 ∧ verseTotal .Hebrew v0_99 = 7629 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:18 (Pym 80, 5378). -/
def v0_100 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Nun, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Lamed, .Yod, .Tet, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Het],
    [.Bet, .Ayin, .Mem, .Lamed, .Vav],
    [.Zayin, .He],
    [.Mem, .Tav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Alef]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 80 ∧ verseTotal .Hebrew v0_100 = 5378 := ⟨rfl, rfl⟩

/-- Ecclesiastes 5:19 (Pym 41, 2079). -/
def v0_101 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Resh, .Bet, .He],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav],
    [.Kaf, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Ayin, .Nun, .He],
    [.Bet, .Shin, .Mem, .Het, .Tav],
    [.Lamed, .Bet, .Vav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 41 ∧ verseTotal .Hebrew v0_101 = 2079 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:1 (Pym 33, 3539). -/
def v0_102 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Resh, .Bet, .He],
    [.He, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 33 ∧ verseTotal .Hebrew v0_102 = 3539 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:2 (Pym 109, 5946). -/
def v0_103 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Nun, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Het, .Samekh, .Resh],
    [.Lamed, .Nun, .Pe, .Shin, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Alef, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .Yod, .Tet, .Nun, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Nun, .Kaf, .Resh, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Vav, .Het, .Lamed, .Yod],
    [.Resh, .Ayin],
    [.He, .Vav, .Alef]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 109 ∧ verseTotal .Hebrew v0_103 = 5946 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:3 (Pym 91, 5650). -/
def v0_104 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Yod, .Het, .Yod, .He],
    [.Vav, .Resh, .Bet],
    [.Shin, .Yod, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Yod, .Vav],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Qof, .Bet, .Vav, .Resh, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Tet, .Vav, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.He, .Nun, .Pe, .Lamed]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 91 ∧ verseTotal .Hebrew v0_104 = 5650 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:4 (Pym 28, 1245). -/
def v0_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .He, .Bet, .Lamed],
    [.Bet, .Alef],
    [.Vav, .Bet, .Het, .Shin, .KafFinal],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Bet, .Het, .Shin, .KafFinal],
    [.Shin, .Mem, .Vav],
    [.Yod, .Kaf, .Samekh, .He]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 28 ∧ verseTotal .Hebrew v0_105 = 1245 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:5 (Pym 25, 1593). -/
def v0_106 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Shin, .Mem, .Shin],
    [.Lamed, .Alef],
    [.Resh, .Alef, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Nun, .Het, .Tav],
    [.Lamed, .Zayin, .He],
    [.Mem, .Zayin, .He]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 25 ∧ verseTotal .Hebrew v0_106 = 1593 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:6 (Pym 48, 1464). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Vav],
    [.Het, .Yod, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet, .He],
    [.Lamed, .Alef],
    [.Resh, .Alef, .He],
    [.He, .Lamed, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.He, .Kaf, .Lamed],
    [.He, .Vav, .Lamed, .KafFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 48 ∧ verseTotal .Hebrew v0_107 = 1464 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:7 (Pym 27, 1357). -/
def v0_108 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Pe, .Yod, .He, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Nun, .Pe, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Lamed, .Alef]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 27 ∧ verseTotal .Hebrew v0_108 = 1357 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:8 (Pym 41, 1514). -/
def v0_109 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Yod, .Vav, .Tav, .Resh],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Samekh, .Yod, .Lamed],
    [.Mem, .He],
    [.Lamed, .Ayin, .Nun, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Lamed, .He, .Lamed, .KafFinal],
    [.Nun, .Gimel, .Dalet],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 41 ∧ verseTotal .Hebrew v0_109 = 1514 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:9 (Pym 34, 1956). -/
def v0_110 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Mem, .Resh, .Alef, .He],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Mem, .He, .Lamed, .KafFinal],
    [.Nun, .Pe, .Shin],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Vav, .Het]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 34 ∧ verseTotal .Hebrew v0_110 = 1956 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:10 (Pym 53, 3316). -/
def v0_111 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Shin, .He, .Yod, .He],
    [.Kaf, .Bet, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Vav, .Nun, .Vav, .Dalet, .Ayin],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Dalet, .Yod, .NunFinal],
    [.Ayin, .MemFinal],
    [.Shin, .He, .Tav, .Qof, .Yod, .PeFinal],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 53 ∧ verseTotal .Hebrew v0_111 = 3316 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:11 (Pym 30, 1867). -/
def v0_112 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Resh, .Bet, .Yod, .MemFinal],
    [.He, .Bet, .Lamed],
    [.Mem, .He],
    [.Yod, .Tav, .Resh],
    [.Lamed, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 30 ∧ verseTotal .Hebrew v0_112 = 1867 := ⟨rfl, rfl⟩

/-- Ecclesiastes 6:12 (Pym 75, 3860). -/
def v0_113 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Mem, .He],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Bet, .Het, .Yod, .Yod, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod],
    [.He, .Bet, .Lamed, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .MemFinal],
    [.Kaf, .Tsadi, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Yod],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 75 ∧ verseTotal .Hebrew v0_113 = 3860 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:1 (Pym 29, 1464). -/
def v0_114 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Shin, .MemFinal],
    [.Mem, .Shin, .Mem, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Vav, .Tav],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.He, .Vav, .Lamed, .Dalet, .Vav]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 29 ∧ verseTotal .Hebrew v0_114 = 1464 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:2 (Pym 56, 3970). -/
def v0_115 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Lamed],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Shin, .Tav, .He],
    [.Bet, .Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Samekh, .Vav, .PeFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Het, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 56 ∧ verseTotal .Hebrew v0_115 = 3970 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:3 (Pym 25, 1160). -/
def v0_116 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Kaf, .Ayin, .Samekh],
    [.Mem, .Shin, .Het, .Qof],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Ayin],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Bet]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 25 ∧ verseTotal .Hebrew v0_116 = 1160 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:4 (Pym 31, 1572). -/
def v0_117 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Lamed],
    [.Vav, .Lamed, .Bet],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Het, .He]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 31 ∧ verseTotal .Hebrew v0_117 = 1572 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:5 (Pym 30, 2639). -/
def v0_118 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Gimel, .Ayin, .Resh, .Tav],
    [.Het, .Kaf, .MemFinal],
    [.Mem, .Alef, .Yod, .Shin],
    [.Shin, .Mem, .Ayin],
    [.Shin, .Yod, .Resh],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 30 ∧ verseTotal .Hebrew v0_118 = 2639 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:6 (Pym 37, 2295). -/
def v0_119 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.He, .Samekh, .Yod, .Resh, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Samekh, .Yod, .Resh],
    [.Kaf, .NunFinal],
    [.Shin, .Het, .Qof],
    [.He, .Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 37 ∧ verseTotal .Hebrew v0_119 = 2295 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:7 (Pym 27, 1605). -/
def v0_120 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Ayin, .Shin, .Qof],
    [.Yod, .He, .Vav, .Lamed, .Lamed],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Mem, .Tav, .Nun, .He]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 27 ∧ verseTotal .Hebrew v0_120 = 1605 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:8 (Pym 34, 2515). -/
def v0_121 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Resh, .Alef, .Shin, .Yod, .Tav, .Vav],
    [.Tet, .Vav, .Bet],
    [.Alef, .Resh, .KafFinal],
    [.Resh, .Vav, .Het],
    [.Mem, .Gimel, .Bet, .He],
    [.Resh, .Vav, .Het]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 34 ∧ verseTotal .Hebrew v0_121 = 2515 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:9 (Pym 35, 1434). -/
def v0_122 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .He, .Lamed],
    [.Bet, .Resh, .Vav, .Het, .KafFinal],
    [.Lamed, .Kaf, .Ayin, .Vav, .Samekh],
    [.Kaf, .Yod],
    [.Kaf, .Ayin, .Samekh],
    [.Bet, .Het, .Yod, .Qof],
    [.Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Nun, .Vav, .Het]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 35 ∧ verseTotal .Hebrew v0_122 = 1434 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:10 (Pym 53, 2929). -/
def v0_123 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Yod, .He],
    [.Shin, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Mem, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Het, .Kaf, .Mem, .He],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Zayin, .He]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 53 ∧ verseTotal .Hebrew v0_123 = 2929 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:11 (Pym 26, 1800). -/
def v0_124 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Vav, .Yod, .Tav, .Resh],
    [.Lamed, .Resh, .Alef, .Yod],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 26 ∧ verseTotal .Hebrew v0_124 = 1800 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:12 (Pym 40, 2281). -/
def v0_125 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Tsadi, .Lamed],
    [.He, .Het, .Kaf, .Mem, .He],
    [.Bet, .Tsadi, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.Dalet, .Ayin, .Tav],
    [.He, .Het, .Kaf, .Mem, .He],
    [.Tav, .Het, .Yod, .He],
    [.Bet, .Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 40 ∧ verseTotal .Hebrew v0_125 = 2281 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:13 (Pym 36, 3223). -/
def v0_126 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Tav, .Qof, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Vav, .Tav, .Vav]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 36 ∧ verseTotal .Hebrew v0_126 = 3223 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:14 (Pym 74, 3683). -/
def v0_127 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tet, .Vav, .Bet, .He],
    [.He, .Yod, .He],
    [.Bet, .Tet, .Vav, .Bet],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Resh, .Alef, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Zayin, .He],
    [.Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Shin, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 74 ∧ verseTotal .Hebrew v0_127 = 3683 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:15 (Pym 48, 3744). -/
def v0_128 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.He, .Bet, .Lamed, .Yod],
    [.Yod, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Bet, .Dalet],
    [.Bet, .Tsadi, .Dalet, .Qof, .Vav],
    [.Vav, .Yod, .Shin],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Alef, .Resh, .Yod, .KafFinal],
    [.Bet, .Resh, .Ayin, .Tav, .Vav]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 48 ∧ verseTotal .Hebrew v0_128 = 3744 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:16 (Pym 33, 3244). -/
def v0_129 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.He, .Resh, .Bet, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Het, .Kaf, .MemFinal],
    [.Yod, .Vav, .Tav, .Resh],
    [.Lamed, .Mem, .He],
    [.Tav, .Shin, .Vav, .Mem, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 33 ∧ verseTotal .Hebrew v0_129 = 3244 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:17 (Pym 32, 3219). -/
def v0_130 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Resh, .Shin, .Ayin],
    [.He, .Resh, .Bet, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Samekh, .Kaf, .Lamed],
    [.Lamed, .Mem, .He],
    [.Tav, .Mem, .Vav, .Tav],
    [.Bet, .Lamed, .Alef],
    [.Ayin, .Tav, .KafFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 32 ∧ verseTotal .Hebrew v0_130 = 3219 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:18 (Pym 47, 2892). -/
def v0_131 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Het, .Zayin],
    [.Bet, .Zayin, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Zayin, .He],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Het],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 47 ∧ verseTotal .Hebrew v0_131 = 2892 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:19 (Pym 33, 2471). -/
def v0_132 : VerseOf .Hebrew := [
    [.He, .Het, .Kaf, .Mem, .He],
    [.Tav, .Ayin, .Zayin],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Shin, .Resh, .He],
    [.Shin, .Lamed, .Yod, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 33 ∧ verseTotal .Hebrew v0_132 = 2471 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:20 (Pym 33, 1601). -/
def v0_133 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Tet, .Alef]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 33 ∧ verseTotal .Hebrew v0_133 = 1601 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:21 (Pym 47, 4099). -/
def v0_134 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Mem, .Qof, .Lamed, .Lamed, .KafFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 47 ∧ verseTotal .Hebrew v0_134 = 4099 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:22 (Pym 35, 2821). -/
def v0_135 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .Bet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Lamed, .Lamed, .Tav],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 35 ∧ verseTotal .Hebrew v0_135 = 2821 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:23 (Pym 37, 1873). -/
def v0_136 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Zayin, .He],
    [.Nun, .Samekh, .Yod, .Tav, .Yod],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Het, .Kaf, .Mem, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 37 ∧ verseTotal .Hebrew v0_136 = 1873 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:24 (Pym 25, 1352). -/
def v0_137 : VerseOf .Hebrew := [
    [.Resh, .Het, .Vav, .Qof],
    [.Mem, .He],
    [.Shin, .He, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Qof],
    [.Ayin, .Mem, .Qof],
    [.Mem, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef, .Nun, .Vav]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 25 ∧ verseTotal .Hebrew v0_137 = 1352 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:25 (Pym 59, 4780). -/
def v0_138 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Vav, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Vav, .Lamed, .Tav, .Vav, .Resh],
    [.Vav, .Bet, .Qof, .Shin],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Lamed, .Dalet, .Ayin, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Kaf, .Samekh, .Lamed],
    [.Vav, .He, .Samekh, .Kaf, .Lamed, .Vav, .Tav],
    [.He, .Vav, .Lamed, .Lamed, .Vav, .Tav]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 59 ∧ verseTotal .Hebrew v0_138 = 4780 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:26 (Pym 83, 3639). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Tsadi, .Alef],
    [.Alef, .Nun, .Yod],
    [.Mem, .Resh],
    [.Mem, .Mem, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Alef],
    [.Mem, .Tsadi, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Mem, .Yod, .MemFinal],
    [.Lamed, .Bet, .He],
    [.Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .Dalet, .Yod, .He],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Het, .Vav, .Tet, .Alef],
    [.Yod, .Lamed, .Kaf, .Dalet],
    [.Bet, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 83 ∧ verseTotal .Hebrew v0_139 = 3639 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:27 (Pym 34, 2915). -/
def v0_140 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Zayin, .He],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Mem, .Resh, .He],
    [.Qof, .He, .Lamed, .Tav],
    [.Alef, .Het, .Tav],
    [.Lamed, .Alef, .Het, .Tav],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.Het, .Shin, .Bet, .Vav, .NunFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 34 ∧ verseTotal .Hebrew v0_140 = 2915 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:28 (Pym 54, 3728). -/
def v0_141 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Qof, .Shin, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Alef, .Lamed, .PeFinal],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .He],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 54 ∧ verseTotal .Hebrew v0_141 = 3728 := ⟨rfl, rfl⟩

/-- Ecclesiastes 7:29 (Pym 52, 4205). -/
def v0_142 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Dalet],
    [.Resh, .Alef, .He],
    [.Zayin, .He],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Yod, .Shin, .Resh],
    [.Vav, .He, .Mem, .He],
    [.Bet, .Qof, .Shin, .Vav],
    [.Het, .Shin, .Bet, .Nun, .Vav, .Tav],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 52 ∧ verseTotal .Hebrew v0_142 = 4205 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:1 (Pym 46, 2935). -/
def v0_143 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Kaf, .He, .Het, .Kaf, .MemFinal],
    [.Vav, .Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Pe, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Het, .Kaf, .Mem, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Alef, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Ayin, .Zayin],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Shin, .Nun, .Alef]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 46 ∧ verseTotal .Hebrew v0_143 = 2935 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:2 (Pym 29, 2363). -/
def v0_144 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Pe, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Vav, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Shin, .Bet, .Vav, .Ayin, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 29 ∧ verseTotal .Hebrew v0_144 = 2363 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:3 (Pym 41, 3281). -/
def v0_145 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .He, .Lamed],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Tav, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Resh, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 41 ∧ verseTotal .Hebrew v0_145 = 3281 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:4 (Pym 30, 2357). -/
def v0_146 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Tet, .Vav, .NunFinal],
    [.Vav, .Mem, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 30 ∧ verseTotal .Hebrew v0_146 = 2357 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:5 (Pym 34, 2373). -/
def v0_147 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Resh, .Ayin],
    [.Vav, .Ayin, .Tav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .Bet],
    [.Het, .Kaf, .MemFinal]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 34 ∧ verseTotal .Hebrew v0_147 = 2373 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:6 (Pym 33, 2576). -/
def v0_148 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Pe, .TsadiFinal],
    [.Yod, .Shin],
    [.Ayin, .Tav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Resh, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 33 ∧ verseTotal .Hebrew v0_148 = 2576 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:7 (Pym 35, 1300). -/
def v0_149 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .He],
    [.Shin, .Yod, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Yod],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 35 ∧ verseTotal .Hebrew v0_149 = 1300 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:8 (Pym 74, 4534). -/
def v0_150 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Lamed, .Yod, .Tet],
    [.Bet, .Resh, .Vav, .Het],
    [.Lamed, .Kaf, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Tet, .Vav, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Lamed, .Het, .Tav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Resh, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 74 ∧ verseTotal .Hebrew v0_150 = 4534 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:9 (Pym 63, 6656). -/
def v0_151 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Vav, .Nun, .Tav, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Tet],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Resh, .Ayin],
    [.Lamed, .Vav]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 63 ∧ verseTotal .Hebrew v0_151 = 6656 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:10 (Pym 64, 4470). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .NunFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Vav, .Mem, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .He, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Kaf, .Het, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 64 ∧ verseTotal .Hebrew v0_152 = 4470 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:11 (Pym 52, 3963). -/
def v0_153 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Ayin, .Shin, .He],
    [.Pe, .Tav, .Gimel, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin, .He],
    [.Mem, .He, .Resh, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Lamed, .Alef],
    [.Lamed, .Bet],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Ayin]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 52 ∧ verseTotal .Hebrew v0_153 = 3963 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:12 (Pym 68, 3976). -/
def v0_154 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Ayin, .Shin, .He],
    [.Resh, .Ayin],
    [.Mem, .Alef, .Tav],
    [.Vav, .Mem, .Alef, .Resh, .Yod, .KafFinal],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Alef, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Yod, .Resh, .Alef, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 68 ∧ verseTotal .Hebrew v0_154 = 3976 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:13 (Pym 50, 2327). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Tsadi, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Yod, .Resh, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 50 ∧ verseTotal .Hebrew v0_155 = 2327 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:14 (Pym 93, 7666). -/
def v0_156 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.He, .Bet, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Gimel, .Yod, .Ayin],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Mem, .Gimel, .Yod, .Ayin],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.He, .Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Shin, .Gimel, .MemFinal],
    [.Zayin, .He],
    [.He, .Bet, .Lamed]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 93 ∧ verseTotal .Hebrew v0_156 = 7666 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:15 (Pym 99, 8286). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Het, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Shin, .Mem, .Vav, .Het],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Lamed, .Vav, .Nun, .Vav],
    [.Bet, .Ayin, .Mem, .Lamed, .Vav],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 99 ∧ verseTotal .Hebrew v0_157 = 8286 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:16 (Pym 78, 5992). -/
def v0_158 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Nun, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Lamed, .Yod, .Lamed, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Resh, .Alef, .He]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 78 ∧ verseTotal .Hebrew v0_158 = 5992 := ⟨rfl, rfl⟩

/-- Ecclesiastes 8:17 (Pym 110, 7947). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Mem, .Tsadi, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Shin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Mem, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Het, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Mem, .Tsadi, .Alef]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 110 ∧ verseTotal .Hebrew v0_159 = 7947 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:1 (Pym 93, 4192). -/
def v0_160 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Lamed, .Bet, .Vav, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .He, .Bet, .He],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Alef, .He],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 93 ∧ verseTotal .Hebrew v0_160 = 4192 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:2 (Pym 85, 4584). -/
def v0_161 : VerseOf .Hebrew := [
    [.He, .Kaf, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Qof, .Resh, .He],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Lamed, .Resh, .Shin, .Ayin],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Vav, .Lamed, .Tet, .He, .Vav, .Resh],
    [.Vav, .Lamed, .Tet, .Mem, .Alef],
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Zayin, .Bet, .Het],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Kaf, .Het, .Tet, .Alef],
    [.He, .Nun, .Shin, .Bet, .Ayin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Bet, .Vav, .Ayin, .He],
    [.Yod, .Resh, .Alef]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 85 ∧ verseTotal .Hebrew v0_161 = 4584 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:3 (Pym 81, 5106). -/
def v0_162 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Resh, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Resh, .He],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Bet],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Resh, .Ayin],
    [.Vav, .He, .Vav, .Lamed, .Lamed, .Vav, .Tav],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal],
    [.Bet, .Het, .Yod, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 81 ∧ verseTotal .Hebrew v0_162 = 5106 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:4 (Pym 51, 2255). -/
def v0_163 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Yod, .Shin],
    [.Bet, .Tet, .Het, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .Lamed, .Bet],
    [.Het, .Yod],
    [.He, .Vav, .Alef],
    [.Tet, .Vav, .Bet],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Yod, .He],
    [.He, .Mem, .Tav]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 51 ∧ verseTotal .Hebrew v0_163 = 2255 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:5 (Pym 62, 3250). -/
def v0_164 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Yod, .Mem, .Tav, .Vav],
    [.Vav, .He, .Mem, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Kaf, .Resh],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Kaf, .Het],
    [.Zayin, .Kaf, .Resh, .MemFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 62 ∧ verseTotal .Hebrew v0_164 = 3250 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:6 (Pym 63, 5160). -/
def v0_165 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .He, .Bet, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Alef, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Qof, .Nun, .Alef, .Tav, .MemFinal],
    [.Kaf, .Bet, .Resh],
    [.Alef, .Bet, .Dalet, .He],
    [.Vav, .Het, .Lamed, .Qof],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 63 ∧ verseTotal .Hebrew v0_165 = 5160 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:7 (Pym 49, 2885). -/
def v0_166 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Lamed, .Het, .Mem, .KafFinal],
    [.Vav, .Shin, .Tav, .He],
    [.Bet, .Lamed, .Bet],
    [.Tet, .Vav, .Bet],
    [.Yod, .Yod, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Resh],
    [.Resh, .Tsadi, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 49 ∧ verseTotal .Hebrew v0_166 = 2885 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:8 (Pym 35, 2050). -/
def v0_167 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Yod, .He, .Yod, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Het, .Samekh, .Resh]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 35 ∧ verseTotal .Hebrew v0_167 = 2050 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:9 (Pym 91, 7403). -/
def v0_168 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod],
    [.He, .Bet, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Bet, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Lamed, .Qof, .KafFinal],
    [.Bet, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 91 ∧ verseTotal .Hebrew v0_168 = 7403 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:10 (Pym 65, 5430). -/
def v0_169 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Kaf, .Het, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Vav, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Vav, .Het, .Kaf, .Mem, .He],
    [.Bet, .Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.He, .Lamed, .KafFinal],
    [.Shin, .Mem, .He]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 65 ∧ verseTotal .Hebrew v0_169 = 5430 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:11 (Pym 103, 6350). -/
def v0_170 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tav, .Yod],
    [.Vav, .Resh, .Alef, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Lamed, .Yod, .MemFinal],
    [.He, .Mem, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Lamed, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Lamed, .Nun, .Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Lamed, .Yod, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Het, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Yod, .Qof, .Resh, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 103 ∧ verseTotal .Hebrew v0_170 = 6350 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:12 (Pym 92, 5923). -/
def v0_171 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tav, .Vav],
    [.Kaf, .Dalet, .Gimel, .Yod, .MemFinal],
    [.Shin, .Nun, .Alef, .Het, .Zayin, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .He],
    [.Resh, .Ayin, .He],
    [.Vav, .Kaf, .Tsadi, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Zayin, .Vav, .Tav],
    [.Bet, .Pe, .Het],
    [.Kaf, .He, .MemFinal],
    [.Yod, .Vav, .Qof, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Tav],
    [.Resh, .Ayin, .He],
    [.Kaf, .Shin, .Tav, .Pe, .Vav, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Pe, .Tav, .Alef, .MemFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 92 ∧ verseTotal .Hebrew v0_171 = 5923 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:13 (Pym 32, 2313). -/
def v0_172 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Het, .Kaf, .Mem, .He],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Yod, .Alef],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 32 ∧ verseTotal .Hebrew v0_172 = 2313 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:14 (Pym 58, 2096). -/
def v0_173 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Resh],
    [.Qof, .Tet, .Nun, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .He],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Samekh, .Bet, .Bet],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Tsadi, .Vav, .Dalet, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 58 ∧ verseTotal .Hebrew v0_173 = 2096 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:15 (Pym 59, 3170). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Alef],
    [.Bet, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Samekh, .Kaf, .NunFinal],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Mem, .Lamed, .Tet],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Het, .Kaf, .Mem, .Tav, .Vav],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Mem, .Samekh, .Kaf, .NunFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 59 ∧ verseTotal .Hebrew v0_174 = 3170 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:16 (Pym 54, 2587). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Tet, .Vav, .Bet, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Vav, .Het, .Kaf, .Mem, .Tav],
    [.He, .Mem, .Samekh, .Kaf, .NunFinal],
    [.Bet, .Zayin, .Vav, .Yod, .He],
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Nun, .Shin, .Mem, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 54 ∧ verseTotal .Hebrew v0_175 = 2587 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:17 (Pym 35, 2469). -/
def v0_176 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Bet, .Nun, .Het, .Tav],
    [.Nun, .Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Mem, .Zayin, .Ayin, .Qof, .Tav],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 35 ∧ verseTotal .Hebrew v0_176 = 2469 := ⟨rfl, rfl⟩

/-- Ecclesiastes 9:18 (Pym 35, 791). -/
def v0_177 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .Kaf, .Lamed, .Yod],
    [.Qof, .Resh, .Bet],
    [.Vav, .Het, .Vav, .Tet, .Alef],
    [.Alef, .Het, .Dalet],
    [.Yod, .Alef, .Bet, .Dalet],
    [.Tet, .Vav, .Bet, .He],
    [.He, .Resh, .Bet, .He]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 35 ∧ verseTotal .Hebrew v0_177 = 791 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:1 (Pym 45, 2722). -/
def v0_178 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Vav, .Bet, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .Bet, .Alef, .Yod, .Shin],
    [.Yod, .Bet, .Yod, .Ayin],
    [.Shin, .Mem, .NunFinal],
    [.Resh, .Vav, .Qof, .Het],
    [.Yod, .Qof, .Resh],
    [.Mem, .Het, .Kaf, .Mem, .He],
    [.Mem, .Kaf, .Bet, .Vav, .Dalet],
    [.Samekh, .Kaf, .Lamed, .Vav, .Tav],
    [.Mem, .Ayin, .Tet]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 45 ∧ verseTotal .Hebrew v0_178 = 2722 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:2 (Pym 24, 811). -/
def v0_179 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Bet],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Lamed, .Shin, .Mem, .Alef, .Lamed, .Vav]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 24 ∧ verseTotal .Hebrew v0_179 = 811 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:3 (Pym 35, 1520). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Kaf, .Shin, .He, .Samekh, .Kaf, .Lamed],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Vav],
    [.Het, .Samekh, .Resh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Lamed],
    [.Samekh, .Kaf, .Lamed],
    [.He, .Vav, .Alef]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 35 ∧ verseTotal .Hebrew v0_180 = 1520 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:4 (Pym 49, 2556). -/
def v0_181 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Resh, .Vav, .Het],
    [.He, .Mem, .Vav, .Shin, .Lamed],
    [.Tav, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Qof, .Vav, .Mem, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Het],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Pe, .Alef],
    [.Yod, .Nun, .Yod, .Het],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 49 ∧ verseTotal .Hebrew v0_181 = 2556 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:5 (Pym 36, 3955). -/
def v0_182 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Resh, .Ayin, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Shin, .Gimel, .Gimel, .He],
    [.Shin, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Shin, .Lamed, .Yod, .Tet]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 36 ∧ verseTotal .Hebrew v0_182 = 3955 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:6 (Pym 33, 2571). -/
def v0_183 : VerseOf .Hebrew := [
    [.Nun, .Tav, .NunFinal],
    [.He, .Samekh, .Kaf, .Lamed],
    [.Bet, .Mem, .Resh, .Vav, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Pe, .Lamed],
    [.Yod, .Shin, .Bet, .Vav]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 33 ∧ verseTotal .Hebrew v0_183 = 2571 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:7 (Pym 39, 2226). -/
def v0_184 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 39 ∧ verseTotal .Hebrew v0_184 = 2226 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:8 (Pym 28, 1888). -/
def v0_185 : VerseOf .Hebrew := [
    [.Het, .Pe, .Resh],
    [.Gimel, .Vav, .Mem, .TsadiFinal],
    [.Bet, .Vav],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Vav, .Pe, .Resh, .TsadiFinal],
    [.Gimel, .Dalet, .Resh],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Nun, .Het, .Shin]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 28 ∧ verseTotal .Hebrew v0_185 = 1888 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:9 (Pym 30, 1072). -/
def v0_186 : VerseOf .Hebrew := [
    [.Mem, .Samekh, .Yod, .Ayin],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Ayin, .Tsadi, .Bet],
    [.Bet, .He, .MemFinal],
    [.Bet, .Vav, .Qof, .Ayin],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Samekh, .Kaf, .NunFinal],
    [.Bet, .MemFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 30 ∧ verseTotal .Hebrew v0_186 = 1072 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:10 (Pym 49, 2483). -/
def v0_187 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Qof, .He, .He],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Qof, .Lamed, .Qof, .Lamed],
    [.Vav, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Gimel, .Bet, .Resh],
    [.Vav, .Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.He, .Kaf, .Shin, .Yod, .Resh],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 49 ∧ verseTotal .Hebrew v0_187 = 2483 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:11 (Pym 34, 2367). -/
def v0_188 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Shin, .KafFinal],
    [.He, .Nun, .Het, .Shin],
    [.Bet, .Lamed, .Vav, .Alef],
    [.Lamed, .Het, .Shin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Tav, .Resh, .Vav, .NunFinal],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.He, .Lamed, .Shin, .Vav, .NunFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 34 ∧ verseTotal .Hebrew v0_188 = 2367 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:12 (Pym 27, 2302). -/
def v0_189 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Pe, .Yod],
    [.Het, .Kaf, .MemFinal],
    [.Het, .NunFinal],
    [.Vav, .Shin, .Pe, .Tav, .Vav, .Tav],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Tav, .Bet, .Lamed, .Ayin, .Nun, .Vav]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 27 ∧ verseTotal .Hebrew v0_189 = 2302 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:13 (Pym 36, 3149). -/
def v0_190 : VerseOf .Hebrew := [
    [.Tav, .Het, .Lamed, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Pe, .Yod, .He, .Vav],
    [.Samekh, .Kaf, .Lamed, .Vav, .Tav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav],
    [.Pe, .Yod, .He, .Vav],
    [.He, .Vav, .Lamed, .Lamed, .Vav, .Tav],
    [.Resh, .Ayin, .He]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 36 ∧ verseTotal .Hebrew v0_190 = 3149 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:14 (Pym 52, 2049). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Kaf, .Lamed],
    [.Yod, .Resh, .Bet, .He],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.Shin, .Yod, .He, .Yod, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Mem, .Yod],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 52 ∧ verseTotal .Hebrew v0_191 = 2049 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:15 (Pym 33, 2261). -/
def v0_192 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Lamed],
    [.He, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Tav, .Yod, .Gimel, .Ayin, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 33 ∧ verseTotal .Hebrew v0_192 = 2261 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:16 (Pym 29, 1989). -/
def v0_193 : VerseOf .Hebrew := [
    [.Alef, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Lamed, .Kaf, .KafFinal],
    [.Nun, .Ayin, .Resh],
    [.Vav, .Shin, .Resh, .Yod, .KafFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 29 ∧ verseTotal .Hebrew v0_193 = 1989 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:17 (Pym 46, 3590). -/
def v0_194 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Lamed, .Kaf, .KafFinal],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod, .KafFinal],
    [.Bet, .Ayin, .Tav],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Shin, .Tav, .Yod]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 46 ∧ verseTotal .Hebrew v0_194 = 3590 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:18 (Pym 34, 2491). -/
def v0_195 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .KafFinal],
    [.He, .Mem, .Qof, .Resh, .He],
    [.Vav, .Bet, .Shin, .Pe, .Lamed, .Vav, .Tav],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Yod, .Dalet, .Lamed, .PeFinal],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 34 ∧ verseTotal .Hebrew v0_195 = 2491 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:19 (Pym 38, 2206). -/
def v0_196 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Het, .Vav, .Qof],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Yod, .Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 38 ∧ verseTotal .Hebrew v0_196 = 2206 := ⟨rfl, rfl⟩

/-- Ecclesiastes 10:20 (Pym 75, 4388). -/
def v0_197 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Mem, .Dalet, .Ayin, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Lamed, .Lamed],
    [.Vav, .Bet, .Het, .Dalet, .Resh, .Yod],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Lamed, .Lamed],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Vav, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Vav, .Lamed],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.He, .Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 75 ∧ verseTotal .Hebrew v0_197 = 4388 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:1 (Pym 32, 1697). -/
def v0_198 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Lamed, .Het, .Mem, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Bet],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Mem, .Tsadi, .Alef, .Nun, .Vav]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 32 ∧ verseTotal .Hebrew v0_198 = 1697 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:2 (Pym 41, 2756). -/
def v0_199 : VerseOf .Hebrew := [
    [.Tav, .NunFinal],
    [.Het, .Lamed, .Qof],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin],
    [.Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 41 ∧ verseTotal .Hebrew v0_199 = 2756 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:3 (Pym 66, 3319). -/
def v0_200 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Mem, .Lamed, .Alef, .Vav],
    [.He, .Ayin, .Bet, .Yod, .MemFinal],
    [.Gimel, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Yod, .Qof, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Bet, .Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .Yod, .Pe, .Vav, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .Alef]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 66 ∧ verseTotal .Hebrew v0_200 = 3319 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:4 (Pym 28, 1845). -/
def v0_201 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Resh, .Vav, .Het],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Resh, .Ayin],
    [.Vav, .Resh, .Alef, .He],
    [.Bet, .Ayin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Tsadi, .Vav, .Resh]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 28 ∧ verseTotal .Hebrew v0_201 = 1845 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:5 (Pym 68, 4393). -/
def v0_202 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Mem, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Resh, .Vav, .Het],
    [.Kaf, .Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Bet, .Bet, .Tet, .NunFinal],
    [.He, .Mem, .Lamed, .Alef, .He],
    [.Kaf, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 68 ∧ verseTotal .Hebrew v0_202 = 4393 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:6 (Pym 68, 3452). -/
def v0_203 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Qof, .Resh],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Yod, .Kaf, .Shin, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Vav],
    [.Zayin, .He],
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 68 ∧ verseTotal .Hebrew v0_203 = 3452 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:7 (Pym 30, 2680). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Vav, .Qof],
    [.He, .Alef, .Vav, .Resh],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 30 ∧ verseTotal .Hebrew v0_204 = 2680 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:8 (Pym 60, 2916). -/
def v0_205 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Yod, .Het, .Yod, .He],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Kaf, .Lamed, .MemFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.He, .Het, .Shin, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Resh, .Bet, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Bet, .Alef],
    [.He, .Bet, .Lamed]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 60 ∧ verseTotal .Hebrew v0_205 = 2916 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:9 (Pym 86, 3488). -/
def v0_206 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het],
    [.Bet, .Het, .Vav, .Resh],
    [.Bet, .Yod, .Lamed, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Yod, .Tet, .Yod, .Bet, .KafFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Bet, .Het, .Vav, .Resh, .Vav, .Tav, .KafFinal],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Bet, .Mem, .Resh, .Alef, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Yod, .Bet, .Yod, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 86 ∧ verseTotal .Hebrew v0_206 = 3488 := ⟨rfl, rfl⟩

/-- Ecclesiastes 11:10 (Pym 42, 3080). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Resh],
    [.Kaf, .Ayin, .Samekh],
    [.Mem, .Lamed, .Bet, .KafFinal],
    [.Vav, .He, .Ayin, .Bet, .Resh],
    [.Resh, .Ayin, .He],
    [.Mem, .Bet, .Shin, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Lamed, .Dalet, .Vav, .Tav],
    [.Vav, .He, .Shin, .Het, .Resh, .Vav, .Tav],
    [.He, .Bet, .Lamed]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 42 ∧ verseTotal .Hebrew v0_207 = 3080 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:1 (Pym 69, 4514). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Bet, .Vav, .Resh, .Alef, .Yod, .KafFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Bet, .Het, .Vav, .Resh, .Tav, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef, .Vav],
    [.Yod, .Mem, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .He, .Gimel, .Yod, .Ayin, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Bet, .He, .MemFinal],
    [.Het, .Pe, .TsadiFinal]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 69 ∧ verseTotal .Hebrew v0_208 = 4514 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:2 (Pym 49, 3533). -/
def v0_209 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Het, .Shin, .KafFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .He, .Alef, .Vav, .Resh],
    [.Vav, .He, .Yod, .Resh, .Het],
    [.Vav, .He, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.He, .Ayin, .Bet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.He, .Gimel, .Shin, .MemFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 49 ∧ verseTotal .Hebrew v0_209 = 3533 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:3 (Pym 65, 4974). -/
def v0_210 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Yod, .Zayin, .Ayin, .Vav],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Tav, .Ayin, .Vav, .Tav, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Bet, .Tet, .Lamed, .Vav],
    [.He, .Tet, .Het, .Nun, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Tet, .Vav],
    [.Vav, .Het, .Shin, .Kaf, .Vav],
    [.He, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .Bet, .Vav, .Tav]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 65 ∧ verseTotal .Hebrew v0_210 = 4974 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:4 (Pym 55, 3854). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Gimel, .Resh, .Vav],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Qof],
    [.Bet, .Shin, .Pe, .Lamed],
    [.Qof, .Vav, .Lamed],
    [.He, .Tet, .Het, .Nun, .He],
    [.Vav, .Yod, .Qof, .Vav, .MemFinal],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.He, .Tsadi, .Pe, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Shin, .Yod, .Resh]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 55 ∧ verseTotal .Hebrew v0_211 = 3854 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:5 (Pym 85, 4678). -/
def v0_212 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Mem, .Gimel, .Bet, .He],
    [.Yod, .Resh, .Alef, .Vav],
    [.Vav, .Het, .Tav, .Het, .Tav, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Nun, .Alef, .TsadiFinal],
    [.He, .Shin, .Qof, .Dalet],
    [.Vav, .Yod, .Samekh, .Tav, .Bet, .Lamed],
    [.He, .Het, .Gimel, .Bet],
    [.Vav, .Tav, .Pe, .Resh],
    [.He, .Alef, .Bet, .Yod, .Vav, .Nun, .He],
    [.Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .Mem, .Vav],
    [.Vav, .Samekh, .Bet, .Bet, .Vav],
    [.Bet, .Shin, .Vav, .Qof],
    [.He, .Samekh, .Pe, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 85 ∧ verseTotal .Hebrew v0_212 = 4678 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:6 (Pym 58, 4093). -/
def v0_213 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Het, .Qof],
    [.Het, .Bet, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.Gimel, .Lamed, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Tav, .Shin, .Bet, .Resh],
    [.Kaf, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Bet, .Vav, .Ayin],
    [.Vav, .Nun, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Alef, .Lamed],
    [.He, .Bet, .Vav, .Resh]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 58 ∧ verseTotal .Hebrew v0_213 = 4093 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:7 (Pym 43, 3470). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Ayin, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .He, .Yod, .He],
    [.Vav, .He, .Resh, .Vav, .Het],
    [.Tav, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .He]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 43 ∧ verseTotal .Hebrew v0_214 = 3470 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:8 (Pym 23, 1003). -/
def v0_215 : VerseOf .Hebrew := [
    [.He, .Bet, .Lamed],
    [.He, .Bet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.He, .Qof, .Vav, .He, .Lamed, .Tav],
    [.He, .Kaf, .Lamed],
    [.He, .Bet, .Lamed]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 23 ∧ verseTotal .Hebrew v0_215 = 1003 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:9 (Pym 49, 4243). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Shin, .He, .Yod, .He],
    [.Qof, .He, .Lamed, .Tav],
    [.Het, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Mem, .Dalet],
    [.Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Zayin, .NunFinal],
    [.Vav, .Het, .Qof, .Resh],
    [.Tav, .Qof, .NunFinal],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 49 ∧ verseTotal .Hebrew v0_216 = 4243 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:10 (Pym 33, 3093). -/
def v0_217 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Shin],
    [.Qof, .He, .Lamed, .Tav],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Vav, .Kaf, .Tav, .Vav, .Bet],
    [.Yod, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Mem, .Tav]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 33 ∧ verseTotal .Hebrew v0_217 = 3093 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:11 (Pym 50, 3706). -/
def v0_218 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Kaf, .Dalet, .Resh, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Kaf, .Mem, .Shin, .Mem, .Resh, .Vav, .Tav],
    [.Nun, .Tet, .Vav, .Ayin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Alef, .Samekh, .Pe, .Vav, .Tav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Resh, .Ayin, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 50 ∧ verseTotal .Hebrew v0_218 = 3706 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:12 (Pym 48, 3855). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Mem, .He, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Zayin, .He, .Resh],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Alef, .Yod, .NunFinal],
    [.Qof, .TsadiFinal],
    [.Vav, .Lamed, .He, .Gimel],
    [.He, .Resh, .Bet, .He],
    [.Yod, .Gimel, .Ayin, .Tav],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 48 ∧ verseTotal .Hebrew v0_219 = 3855 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:13 (Pym 47, 3217). -/
def v0_220 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .PeFinal],
    [.Dalet, .Bet, .Resh],
    [.He, .Kaf, .Lamed],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Shin, .Mem, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 47 ∧ verseTotal .Hebrew v0_220 = 3217 := ⟨rfl, rfl⟩

/-- Ecclesiastes 12:14 (Pym 42, 2146). -/
def v0_221 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Nun, .Ayin, .Lamed, .MemFinal],
    [.Alef, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Resh, .Ayin]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 42 ∧ verseTotal .Hebrew v0_221 = 2146 := ⟨rfl, rfl⟩
