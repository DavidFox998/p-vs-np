/-!
# The Tapestry — Tanakh 04-Num, part 1 of 4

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


/-- Numbers 1:1 (Pym 70, 4547). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 70 ∧ verseTotal .Hebrew v0_0 = 4547 := ⟨rfl, rfl⟩

/-- Numbers 1:2 (Pym 57, 6060). -/
def v0_1 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 57 ∧ verseTotal .Hebrew v0_1 = 6060 := ⟨rfl, rfl⟩

/-- Numbers 1:3 (Pym 52, 4267). -/
def v0_2 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 52 ∧ verseTotal .Hebrew v0_2 = 4267 := ⟨rfl, rfl⟩

/-- Numbers 1:4 (Pym 37, 2889). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Yod, .Shin],
    [.Resh, .Alef, .Shin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 37 ∧ verseTotal .Hebrew v0_3 = 2889 := ⟨rfl, rfl⟩

/-- Numbers 1:5 (Pym 46, 3485). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Tsadi, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Shin, .Dalet, .Yod, .Alef, .Vav, .Resh]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 46 ∧ verseTotal .Hebrew v0_4 = 3485 := ⟨rfl, rfl⟩

/-- Numbers 1:6 (Pym 21, 1579). -/
def v0_5 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Resh, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 21 ∧ verseTotal .Hebrew v0_5 = 1579 := ⟨rfl, rfl⟩

/-- Numbers 1:7 (Pym 19, 702). -/
def v0_6 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 19 ∧ verseTotal .Hebrew v0_6 = 702 := ⟨rfl, rfl⟩

/-- Numbers 1:8 (Pym 17, 1809). -/
def v0_7 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Ayin, .Resh]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 17 ∧ verseTotal .Hebrew v0_7 = 1809 := ⟨rfl, rfl⟩

/-- Numbers 1:9 (Pym 16, 309). -/
def v0_8 : VerseOf .Hebrew := [
    [.Lamed, .Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .NunFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 16 ∧ verseTotal .Hebrew v0_8 = 309 := ⟨rfl, rfl⟩

/-- Numbers 1:10 (Pym 47, 2223). -/
def v0_9 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet],
    [.Lamed, .Mem, .Nun, .Shin, .He],
    [.Gimel, .Mem, .Lamed, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Pe, .Dalet, .He, .Tsadi, .Vav, .Resh]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 47 ∧ verseTotal .Hebrew v0_9 = 2223 := ⟨rfl, rfl⟩

/-- Numbers 1:11 (Pym 18, 438). -/
def v0_10 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Bet, .Yod, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Ayin, .Nun, .Yod]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 18 ∧ verseTotal .Hebrew v0_10 = 438 := ⟨rfl, rfl⟩

/-- Numbers 1:12 (Pym 17, 866). -/
def v0_11 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .NunFinal],
    [.Alef, .Het, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 17 ∧ verseTotal .Hebrew v0_11 = 866 := ⟨rfl, rfl⟩

/-- Numbers 1:13 (Pym 16, 1117). -/
def v0_12 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Ayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Resh, .NunFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 16 ∧ verseTotal .Hebrew v0_12 = 1117 := ⟨rfl, rfl⟩

/-- Numbers 1:14 (Pym 15, 381). -/
def v0_13 : VerseOf .Hebrew := [
    [.Lamed, .Gimel, .Dalet],
    [.Alef, .Lamed, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Ayin, .Vav, .Alef, .Lamed]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 15 ∧ verseTotal .Hebrew v0_13 = 381 := ⟨rfl, rfl⟩

/-- Numbers 1:15 (Pym 17, 1121). -/
def v0_14 : VerseOf .Hebrew := [
    [.Lamed, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Het, .Yod, .Resh, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Yod, .Nun, .NunFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 17 ∧ verseTotal .Hebrew v0_14 = 1121 := ⟨rfl, rfl⟩

/-- Numbers 1:16 (Pym 41, 2934). -/
def v0_15 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Qof, .Resh, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Mem, .Tet, .Vav, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 41 ∧ verseTotal .Hebrew v0_15 = 2934 := ⟨rfl, rfl⟩

/-- Numbers 1:17 (Pym 36, 2986). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Bet, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Tav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 36 ∧ verseTotal .Hebrew v0_16 = 2986 := ⟨rfl, rfl⟩

/-- Numbers 1:18 (Pym 82, 6620). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.He, .Qof, .He, .Yod, .Lamed, .Vav],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Yod, .Tav, .Yod, .Lamed, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav, .MemFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 82 ∧ verseTotal .Hebrew v0_17 = 6620 := ⟨rfl, rfl⟩

/-- Numbers 1:19 (Pym 31, 2012). -/
def v0_18 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 31 ∧ verseTotal .Hebrew v0_18 = 2012 := ⟨rfl, rfl⟩

/-- Numbers 1:20 (Pym 87, 7187). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Kaf, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 87 ∧ verseTotal .Hebrew v0_19 = 7187 := ⟨rfl, rfl⟩

/-- Numbers 1:21 (Pym 36, 2428). -/
def v0_20 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Shin, .Shin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 36 ∧ verseTotal .Hebrew v0_20 = 2428 := ⟨rfl, rfl⟩

/-- Numbers 1:22 (Pym 80, 6824). -/
def v0_21 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Pe, .Qof, .Dalet, .Yod, .Vav],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 80 ∧ verseTotal .Hebrew v0_21 = 6824 := ⟨rfl, rfl⟩

/-- Numbers 1:23 (Pym 36, 3162). -/
def v0_22 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Tav, .Shin, .Ayin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 36 ∧ verseTotal .Hebrew v0_22 = 3162 := ⟨rfl, rfl⟩

/-- Numbers 1:24 (Pym 60, 5352). -/
def v0_23 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 60 ∧ verseTotal .Hebrew v0_23 = 5352 := ⟨rfl, rfl⟩

/-- Numbers 1:25 (Pym 39, 2580). -/
def v0_24 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 39 ∧ verseTotal .Hebrew v0_24 = 2580 := ⟨rfl, rfl⟩

/-- Numbers 1:26 (Pym 62, 5369). -/
def v0_25 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 62 ∧ verseTotal .Hebrew v0_25 = 5369 := ⟨rfl, rfl⟩

/-- Numbers 1:27 (Pym 36, 2223). -/
def v0_26 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 36 ∧ verseTotal .Hebrew v0_26 = 2223 := ⟨rfl, rfl⟩

/-- Numbers 1:28 (Pym 62, 6169). -/
def v0_27 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 62 ∧ verseTotal .Hebrew v0_27 = 6169 := ⟨rfl, rfl⟩

/-- Numbers 1:29 (Pym 38, 2672). -/
def v0_28 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 38 ∧ verseTotal .Hebrew v0_28 = 2672 := ⟨rfl, rfl⟩

/-- Numbers 1:30 (Pym 62, 5434). -/
def v0_29 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 62 ∧ verseTotal .Hebrew v0_29 = 5434 := ⟨rfl, rfl⟩

/-- Numbers 1:31 (Pym 37, 2036). -/
def v0_30 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 37 ∧ verseTotal .Hebrew v0_30 = 2036 := ⟨rfl, rfl⟩

/-- Numbers 1:32 (Pym 70, 5918). -/
def v0_31 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 70 ∧ verseTotal .Hebrew v0_31 = 5918 := ⟨rfl, rfl⟩

/-- Numbers 1:33 (Pym 32, 1889). -/
def v0_32 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 32 ∧ verseTotal .Hebrew v0_32 = 1889 := ⟨rfl, rfl⟩

/-- Numbers 1:34 (Pym 62, 5740). -/
def v0_33 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 62 ∧ verseTotal .Hebrew v0_33 = 5740 := ⟨rfl, rfl⟩

/-- Numbers 1:35 (Pym 33, 2412). -/
def v0_34 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 33 ∧ verseTotal .Hebrew v0_34 = 2412 := ⟨rfl, rfl⟩

/-- Numbers 1:36 (Pym 62, 5491). -/
def v0_35 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 62 ∧ verseTotal .Hebrew v0_35 = 5491 := ⟨rfl, rfl⟩

/-- Numbers 1:37 (Pym 37, 2351). -/
def v0_36 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 37 ∧ verseTotal .Hebrew v0_36 = 2351 := ⟨rfl, rfl⟩

/-- Numbers 1:38 (Pym 59, 5393). -/
def v0_37 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 59 ∧ verseTotal .Hebrew v0_37 = 5393 := ⟨rfl, rfl⟩

/-- Numbers 1:39 (Pym 32, 2369). -/
def v0_38 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Dalet, .NunFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 32 ∧ verseTotal .Hebrew v0_38 = 2369 := ⟨rfl, rfl⟩

/-- Numbers 1:40 (Pym 60, 5840). -/
def v0_39 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 60 ∧ verseTotal .Hebrew v0_39 = 5840 := ⟨rfl, rfl⟩

/-- Numbers 1:41 (Pym 34, 2078). -/
def v0_40 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 34 ∧ verseTotal .Hebrew v0_40 = 2078 := ⟨rfl, rfl⟩

/-- Numbers 1:42 (Pym 61, 5879). -/
def v0_41 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 61 ∧ verseTotal .Hebrew v0_41 = 5879 := ⟨rfl, rfl⟩

/-- Numbers 1:43 (Pym 37, 2769). -/
def v0_42 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 37 ∧ verseTotal .Hebrew v0_42 = 2769 := ⟨rfl, rfl⟩

/-- Numbers 1:44 (Pym 62, 4972). -/
def v0_43 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.He, .Yod, .Vav]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 62 ∧ verseTotal .Hebrew v0_43 = 4972 := ⟨rfl, rfl⟩

/-- Numbers 1:45 (Pym 58, 3780). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 58 ∧ verseTotal .Hebrew v0_44 = 3780 := ⟨rfl, rfl⟩

/-- Numbers 1:46 (Pym 46, 3886). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 46 ∧ verseTotal .Hebrew v0_45 = 3886 := ⟨rfl, rfl⟩

/-- Numbers 1:47 (Pym 27, 1718). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 27 ∧ verseTotal .Hebrew v0_46 = 1718 := ⟨rfl, rfl⟩

/-- Numbers 1:48 (Pym 18, 895). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 18 ∧ verseTotal .Hebrew v0_47 = 895 := ⟨rfl, rfl⟩

/-- Numbers 1:49 (Pym 40, 3848). -/
def v0_48 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Tet, .He],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Qof, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 40 ∧ verseTotal .Hebrew v0_48 = 3848 := ⟨rfl, rfl⟩

/-- Numbers 1:50 (Pym 90, 6269). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.He, .Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .He],
    [.Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Tav, .He, .Vav],
    [.Vav, .Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Het, .Nun, .Vav]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 90 ∧ verseTotal .Hebrew v0_49 = 6269 := ⟨rfl, rfl⟩

/-- Numbers 1:51 (Pym 59, 3863). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Samekh, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Vav, .Resh, .Yod, .Dalet, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Bet, .Het, .Nun, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Qof, .Yod, .Mem, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Zayin, .Resh],
    [.He, .Qof, .Resh, .Bet],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 59 ∧ verseTotal .Hebrew v0_50 = 3863 := ⟨rfl, rfl⟩

/-- Numbers 1:52 (Pym 38, 2216). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Mem, .Het, .Nun, .He, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Dalet, .Gimel, .Lamed, .Vav],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 38 ∧ verseTotal .Hebrew v0_51 = 2216 := ⟨rfl, rfl⟩

/-- Numbers 1:53 (Pym 72, 5597). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Het, .Nun, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Ayin, .Dalet, .Vav, .Tav]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 72 ∧ verseTotal .Hebrew v0_52 = 5597 := ⟨rfl, rfl⟩

/-- Numbers 1:54 (Pym 36, 2885). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 36 ∧ verseTotal .Hebrew v0_53 = 2885 := ⟨rfl, rfl⟩

/-- Numbers 2:1 (Pym 25, 1188). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 25 ∧ verseTotal .Hebrew v0_54 = 1188 := ⟨rfl, rfl⟩

/-- Numbers 2:2 (Pym 53, 3250). -/
def v0_55 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Dalet, .Gimel, .Lamed, .Vav],
    [.Bet, .Alef, .Tav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Yod, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Yod, .Het, .Nun, .Vav]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 53 ∧ verseTotal .Hebrew v0_55 = 3250 := ⟨rfl, rfl⟩

/-- Numbers 2:3 (Pym 60, 2392). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Nun, .Yod, .MemFinal],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 60 ∧ verseTotal .Hebrew v0_56 = 2392 := ⟨rfl, rfl⟩

/-- Numbers 2:4 (Pym 33, 2220). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 33 ∧ verseTotal .Hebrew v0_57 = 2220 := ⟨rfl, rfl⟩

/-- Numbers 2:5 (Pym 43, 3357). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Tet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Ayin, .Resh]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 43 ∧ verseTotal .Hebrew v0_58 = 3357 := ⟨rfl, rfl⟩

/-- Numbers 2:6 (Pym 34, 1830). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 34 ∧ verseTotal .Hebrew v0_59 = 1830 := ⟨rfl, rfl⟩

/-- Numbers 2:7 (Pym 32, 887). -/
def v0_60 : VerseOf .Hebrew := [
    [.Mem, .Tet, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .NunFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 32 ∧ verseTotal .Hebrew v0_60 = 887 := ⟨rfl, rfl⟩

/-- Numbers 2:8 (Pym 33, 1929). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 33 ∧ verseTotal .Hebrew v0_61 = 1929 := ⟨rfl, rfl⟩

/-- Numbers 2:9 (Pym 66, 4719). -/
def v0_62 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Alef, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Nun, .He],
    [.Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 66 ∧ verseTotal .Hebrew v0_62 = 4719 := ⟨rfl, rfl⟩

/-- Numbers 2:10 (Pym 51, 3095). -/
def v0_63 : VerseOf .Hebrew := [
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Tsadi, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Shin, .Dalet, .Yod, .Alef, .Vav, .Resh]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 51 ∧ verseTotal .Hebrew v0_63 = 3095 := ⟨rfl, rfl⟩

/-- Numbers 2:11 (Pym 32, 2157). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .Vav],
    [.Shin, .Shin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 32 ∧ verseTotal .Hebrew v0_64 = 2157 := ⟨rfl, rfl⟩

/-- Numbers 2:12 (Pym 47, 2759). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Vav, .Nun, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Tet, .He],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Shin, .Dalet, .Yod]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 47 ∧ verseTotal .Hebrew v0_65 = 2759 := ⟨rfl, rfl⟩

/-- Numbers 2:13 (Pym 33, 2723). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Ayin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 33 ∧ verseTotal .Hebrew v0_66 = 2723 := ⟨rfl, rfl⟩

/-- Numbers 2:14 (Pym 29, 1073). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Alef, .Lamed, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 29 ∧ verseTotal .Hebrew v0_67 = 1073 := ⟨rfl, rfl⟩

/-- Numbers 2:15 (Pym 39, 2600). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 39 ∧ verseTotal .Hebrew v0_68 = 2600 := ⟨rfl, rfl⟩

/-- Numbers 2:16 (Pym 67, 4012). -/
def v0_69 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Het, .Dalet],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 67 ∧ verseTotal .Hebrew v0_69 = 4012 := ⟨rfl, rfl⟩

/-- Numbers 2:17 (Pym 58, 2831). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Ayin],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Mem, .Het, .Nun, .He],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Mem, .Het, .Nun, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Het, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .Dalet, .Gimel, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 58 ∧ verseTotal .Hebrew v0_70 = 2831 := ⟨rfl, rfl⟩

/-- Numbers 2:18 (Pym 49, 2517). -/
def v0_71 : VerseOf .Hebrew := [
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 49 ∧ verseTotal .Hebrew v0_71 = 2517 := ⟨rfl, rfl⟩

/-- Numbers 2:19 (Pym 29, 1585). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 29 ∧ verseTotal .Hebrew v0_72 = 1585 := ⟨rfl, rfl⟩

/-- Numbers 2:20 (Pym 39, 1976). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Gimel, .Mem, .Lamed, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Pe, .Dalet, .He, .Tsadi, .Vav, .Resh]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 39 ∧ verseTotal .Hebrew v0_73 = 1976 := ⟨rfl, rfl⟩

/-- Numbers 2:21 (Pym 31, 2044). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 31 ∧ verseTotal .Hebrew v0_74 = 2044 := ⟨rfl, rfl⟩

/-- Numbers 2:22 (Pym 35, 1079). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Bet, .Yod, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Ayin, .Nun, .Yod]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 35 ∧ verseTotal .Hebrew v0_75 = 1079 := ⟨rfl, rfl⟩

/-- Numbers 2:23 (Pym 34, 2226). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 34 ∧ verseTotal .Hebrew v0_76 = 2226 := ⟨rfl, rfl⟩

/-- Numbers 2:24 (Pym 54, 3709). -/
def v0_77 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Mem, .Nun, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 54 ∧ verseTotal .Hebrew v0_77 = 3709 := ⟨rfl, rfl⟩

/-- Numbers 2:25 (Pym 44, 2277). -/
def v0_78 : VerseOf .Hebrew := [
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Dalet, .NunFinal],
    [.Tsadi, .Pe, .Nun, .He],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Alef, .Het, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 44 ∧ verseTotal .Hebrew v0_78 = 2277 := ⟨rfl, rfl⟩

/-- Numbers 2:26 (Pym 32, 2342). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 32 ∧ verseTotal .Hebrew v0_79 = 2342 := ⟨rfl, rfl⟩

/-- Numbers 2:27 (Pym 40, 2336). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Ayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Resh, .NunFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 40 ∧ verseTotal .Hebrew v0_80 = 2336 := ⟨rfl, rfl⟩

/-- Numbers 2:28 (Pym 33, 1604). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 33 ∧ verseTotal .Hebrew v0_81 = 1604 := ⟨rfl, rfl⟩

/-- Numbers 2:29 (Pym 34, 2180). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Het, .Yod, .Resh, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Yod, .Nun, .NunFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 34 ∧ verseTotal .Hebrew v0_82 = 2180 := ⟨rfl, rfl⟩

/-- Numbers 2:30 (Pym 34, 2226). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 34 ∧ verseTotal .Hebrew v0_83 = 2226 := ⟨rfl, rfl⟩

/-- Numbers 2:31 (Pym 59, 3541). -/
def v0_84 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Dalet, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Het, .Resh, .Nun, .He],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Lamed, .Dalet, .Gimel, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 59 ∧ verseTotal .Hebrew v0_84 = 3541 := ⟨rfl, rfl⟩

/-- Numbers 2:32 (Pym 75, 6600). -/
def v0_85 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.He, .Mem, .Het, .Nun, .Tav],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 75 ∧ verseTotal .Hebrew v0_85 = 6600 := ⟨rfl, rfl⟩

/-- Numbers 2:33 (Pym 42, 3148). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 42 ∧ verseTotal .Hebrew v0_86 = 3148 := ⟨rfl, rfl⟩

/-- Numbers 2:34 (Pym 71, 5073). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Het, .Nun, .Vav],
    [.Lamed, .Dalet, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .NunFinal],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 71 ∧ verseTotal .Hebrew v0_87 = 5073 := ⟨rfl, rfl⟩

/-- Numbers 3:1 (Pym 40, 2862). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 40 ∧ verseTotal .Hebrew v0_88 = 2862 := ⟨rfl, rfl⟩

/-- Numbers 3:2 (Pym 41, 2391). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 41 ∧ verseTotal .Hebrew v0_89 = 2391 := ⟨rfl, rfl⟩

/-- Numbers 3:3 (Pym 39, 2364). -/
def v0_90 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Het, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Yod, .Dalet, .MemFinal],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 39 ∧ verseTotal .Hebrew v0_90 = 2364 := ⟨rfl, rfl⟩

/-- Numbers 3:4 (Pym 93, 4020). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Qof, .Resh, .Bet, .MemFinal],
    [.Alef, .Shin],
    [.Zayin, .Resh, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Yod, .Tav, .Mem, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 93 ∧ verseTotal .Hebrew v0_91 = 4020 := ⟨rfl, rfl⟩

/-- Numbers 3:5 (Pym 18, 895). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 18 ∧ verseTotal .Hebrew v0_92 = 895 := ⟨rfl, rfl⟩

/-- Numbers 3:6 (Pym 41, 3565). -/
def v0_93 : VerseOf .Hebrew := [
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Mem, .Tet, .He],
    [.Lamed, .Vav, .Yod],
    [.Vav, .He, .Ayin, .Mem, .Dalet, .Tav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Shin, .Resh, .Tav, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 41 ∧ verseTotal .Hebrew v0_93 = 3565 := ⟨rfl, rfl⟩

/-- Numbers 3:7 (Pym 53, 5184). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 53 ∧ verseTotal .Hebrew v0_94 = 5184 := ⟨rfl, rfl⟩

/-- Numbers 3:8 (Pym 50, 4607). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 50 ∧ verseTotal .Hebrew v0_95 = 4607 := ⟨rfl, rfl⟩

/-- Numbers 3:9 (Pym 49, 3965). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Nun, .Tav, .Vav, .Nun, .MemFinal],
    [.Nun, .Tav, .Vav, .Nun, .MemFinal],
    [.He, .Mem, .He],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 49 ∧ verseTotal .Hebrew v0_96 = 3965 := ⟨rfl, rfl⟩

/-- Numbers 3:10 (Pym 42, 4171). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Tav, .Pe, .Qof, .Dalet],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .He, .Nun, .Tav, .MemFinal],
    [.Vav, .He, .Zayin, .Resh],
    [.He, .Qof, .Resh, .Bet],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 42 ∧ verseTotal .Hebrew v0_97 = 4171 := ⟨rfl, rfl⟩

/-- Numbers 3:11 (Pym 18, 895). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 18 ∧ verseTotal .Hebrew v0_98 = 895 := ⟨rfl, rfl⟩

/-- Numbers 3:12 (Pym 66, 4660). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .He],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Pe, .Tet, .Resh],
    [.Resh, .Het, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 66 ∧ verseTotal .Hebrew v0_99 = 4660 := ⟨rfl, rfl⟩

/-- Numbers 3:13 (Pym 76, 3841). -/
def v0_100 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Yod],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 76 ∧ verseTotal .Hebrew v0_100 = 3841 := ⟨rfl, rfl⟩

/-- Numbers 3:14 (Pym 27, 1273). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 27 ∧ verseTotal .Hebrew v0_101 = 1273 := ⟨rfl, rfl⟩

/-- Numbers 3:15 (Pym 47, 3932). -/
def v0_102 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Tav, .Pe, .Qof, .Dalet, .MemFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 47 ∧ verseTotal .Hebrew v0_102 = 3932 := ⟨rfl, rfl⟩

/-- Numbers 3:16 (Pym 26, 1824). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 26 ∧ verseTotal .Hebrew v0_103 = 1824 := ⟨rfl, rfl⟩

/-- Numbers 3:17 (Pym 33, 2489). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Bet, .Shin, .Mem, .Tav, .MemFinal],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Vav, .Qof, .He, .Tav],
    [.Vav, .Mem, .Resh, .Resh, .Yod]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 33 ∧ verseTotal .Hebrew v0_104 = 2489 := ⟨rfl, rfl⟩

/-- Numbers 3:18 (Pym 32, 2825). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Yod]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 32 ∧ verseTotal .Hebrew v0_105 = 2825 := ⟨rfl, rfl⟩

/-- Numbers 3:19 (Pym 34, 2522). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 34 ∧ verseTotal .Hebrew v0_106 = 2522 := ⟨rfl, rfl⟩

/-- Numbers 3:20 (Pym 46, 3711). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Mem, .Het, .Lamed, .Yod],
    [.Vav, .Mem, .Vav, .Shin, .Yod],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 46 ∧ verseTotal .Hebrew v0_107 = 3711 := ⟨rfl, rfl⟩

/-- Numbers 3:21 (Pym 43, 4250). -/
def v0_108 : VerseOf .Hebrew := [
    [.Lamed, .Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Lamed, .Bet, .Nun, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 43 ∧ verseTotal .Hebrew v0_108 = 4250 := ⟨rfl, rfl⟩

/-- Numbers 3:22 (Pym 50, 3426). -/
def v0_109 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 50 ∧ verseTotal .Hebrew v0_109 = 3426 := ⟨rfl, rfl⟩

/-- Numbers 3:23 (Pym 27, 2159). -/
def v0_110 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Het, .Nun, .Vav],
    [.Yod, .Mem, .He]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 27 ∧ verseTotal .Hebrew v0_110 = 2159 := ⟨rfl, rfl⟩

/-- Numbers 3:24 (Pym 26, 1669). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Lamed, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Lamed, .Alef, .Lamed]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 26 ∧ verseTotal .Hebrew v0_111 = 1669 := ⟨rfl, rfl⟩

/-- Numbers 3:25 (Pym 51, 3128). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .He, .Alef, .He, .Lamed],
    [.Mem, .Kaf, .Samekh, .He, .Vav],
    [.Vav, .Mem, .Samekh, .KafFinal],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 51 ∧ verseTotal .Hebrew v0_112 = 3128 := ⟨rfl, rfl⟩

/-- Numbers 3:26 (Pym 61, 4730). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Lamed, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Pe, .Tav, .Het],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Tav, .Resh, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 61 ∧ verseTotal .Hebrew v0_113 = 4730 := ⟨rfl, rfl⟩

/-- Numbers 3:27 (Pym 68, 6393). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .He, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Ayin, .Mem, .Resh, .Mem, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Tsadi, .He, .Resh, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Bet, .Resh, .Nun, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Ayin, .Zayin, .Yod, .Alef, .Lamed, .Yod],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .He, .Tav, .Yod]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 68 ∧ verseTotal .Hebrew v0_114 = 6393 := ⟨rfl, rfl⟩

/-- Numbers 3:28 (Pym 50, 5157). -/
def v0_115 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Shin, .Mem, .Nun, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 50 ∧ verseTotal .Hebrew v0_115 = 5157 := ⟨rfl, rfl⟩

/-- Numbers 3:29 (Pym 30, 2719). -/
def v0_116 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Tav, .Yod, .Mem, .Nun, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 30 ∧ verseTotal .Hebrew v0_116 = 2719 := ⟨rfl, rfl⟩

/-- Numbers 3:30 (Pym 34, 2591). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Tsadi, .Pe, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 34 ∧ verseTotal .Hebrew v0_117 = 2591 := ⟨rfl, rfl⟩

/-- Numbers 3:31 (Pym 62, 5063). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.He, .Alef, .Resh, .NunFinal],
    [.Vav, .He, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .He, .Mem, .Nun, .Resh, .He],
    [.Vav, .He, .Mem, .Zayin, .Bet, .Het, .Tav],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .He, .Mem, .Samekh, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 62 ∧ verseTotal .Hebrew v0_118 = 5063 := ⟨rfl, rfl⟩

/-- Numbers 3:32 (Pym 46, 4008). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Lamed, .Vav, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Pe, .Qof, .Dalet, .Tav],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 46 ∧ verseTotal .Hebrew v0_119 = 4008 := ⟨rfl, rfl⟩

/-- Numbers 3:33 (Pym 40, 3955). -/
def v0_120 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Resh, .Resh, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Het, .Lamed, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Vav, .Shin, .Yod],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Resh, .Resh, .Yod]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 40 ∧ verseTotal .Hebrew v0_120 = 3955 := ⟨rfl, rfl⟩

/-- Numbers 3:34 (Pym 42, 3117). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 42 ∧ verseTotal .Hebrew v0_121 = 3117 := ⟨rfl, rfl⟩

/-- Numbers 3:35 (Pym 52, 3584). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Resh, .Resh, .Yod],
    [.Tsadi, .Vav, .Resh, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Het, .Yod, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Het, .Nun, .Vav],
    [.Tsadi, .Pe, .Nun, .He]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 52 ∧ verseTotal .Hebrew v0_122 = 3584 := ⟨rfl, rfl⟩

/-- Numbers 3:36 (Pym 60, 4222). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Qof, .Resh, .Shin, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .Vav],
    [.Vav, .Ayin, .Mem, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 60 ∧ verseTotal .Hebrew v0_123 = 4222 := ⟨rfl, rfl⟩

/-- Numbers 3:37 (Pym 34, 2194). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Dalet, .Tav, .MemFinal],
    [.Vav, .Mem, .Yod, .Tav, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 34 ∧ verseTotal .Hebrew v0_124 = 2194 := ⟨rfl, rfl⟩

/-- Numbers 3:38 (Pym 89, 6733). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Qof, .Dalet, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Zayin, .Resh],
    [.He, .Qof, .Resh, .Bet],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 89 ∧ verseTotal .Hebrew v0_125 = 6733 := ⟨rfl, rfl⟩

/-- Numbers 3:39 (Pym 70, 4716). -/
def v0_126 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 70 ∧ verseTotal .Hebrew v0_126 = 4716 := ⟨rfl, rfl⟩

/-- Numbers 3:40 (Pym 58, 4398). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Pe, .Qof, .Dalet],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Resh],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Tav, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 58 ∧ verseTotal .Hebrew v0_127 = 4398 := ⟨rfl, rfl⟩

/-- Numbers 3:41 (Pym 72, 5931). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Resh],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .He, .Mem, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Bet, .He, .Mem, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 72 ∧ verseTotal .Hebrew v0_128 = 5931 := ⟨rfl, rfl⟩

/-- Numbers 3:42 (Pym 38, 2878). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Resh],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 38 ∧ verseTotal .Hebrew v0_129 = 2878 := ⟨rfl, rfl⟩

/-- Numbers 3:43 (Pym 69, 5185). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 69 ∧ verseTotal .Hebrew v0_130 = 5185 := ⟨rfl, rfl⟩

/-- Numbers 3:44 (Pym 18, 895). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 18 ∧ verseTotal .Hebrew v0_131 = 895 := ⟨rfl, rfl⟩

/-- Numbers 3:45 (Pym 65, 4776). -/
def v0_132 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .He, .Mem, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Bet, .He, .Mem, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 65 ∧ verseTotal .Hebrew v0_132 = 4776 := ⟨rfl, rfl⟩

/-- Numbers 3:46 (Pym 53, 3363). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Dalet, .Vav, .Yod, .Yod],
    [.He, .Shin, .Lamed, .Shin, .He],
    [.Vav, .He, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.He, .Ayin, .Dalet, .Pe, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 53 ∧ verseTotal .Hebrew v0_133 = 3363 := ⟨rfl, rfl⟩

/-- Numbers 3:47 (Pym 47, 5628). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Het, .Mem, .Shin, .Tav],
    [.Het, .Mem, .Shin, .Tav],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Tav, .Qof, .Het],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Resh, .He],
    [.He, .Shin, .Qof, .Lamed]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 47 ∧ verseTotal .Hebrew v0_134 = 5628 := ⟨rfl, rfl⟩

/-- Numbers 3:48 (Pym 34, 1782). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Pe, .Dalet, .Vav, .Yod, .Yod],
    [.He, .Ayin, .Dalet, .Pe, .Yod, .MemFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 34 ∧ verseTotal .Hebrew v0_135 = 1782 := ⟨rfl, rfl⟩

/-- Numbers 3:49 (Pym 39, 2126). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.He, .Pe, .Dalet, .Yod, .Vav, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.He, .Ayin, .Dalet, .Pe, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Dalet, .Vav, .Yod, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 39 ∧ verseTotal .Hebrew v0_136 = 2126 := ⟨rfl, rfl⟩

/-- Numbers 3:50 (Pym 53, 5026). -/
def v0_137 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Tav],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 53 ∧ verseTotal .Hebrew v0_137 = 5026 := ⟨rfl, rfl⟩

/-- Numbers 3:51 (Pym 52, 3511). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.He, .Pe, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 52 ∧ verseTotal .Hebrew v0_138 = 3511 := ⟨rfl, rfl⟩

/-- Numbers 4:1 (Pym 25, 1188). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 25 ∧ verseTotal .Hebrew v0_139 = 1188 := ⟨rfl, rfl⟩

/-- Numbers 4:2 (Pym 39, 4177). -/
def v0_140 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 39 ∧ verseTotal .Hebrew v0_140 = 4177 := ⟨rfl, rfl⟩

/-- Numbers 4:3 (Pym 55, 3399). -/
def v0_141 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Kaf, .Lamed],
    [.Bet, .Alef],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 55 ∧ verseTotal .Hebrew v0_141 = 3399 := ⟨rfl, rfl⟩

/-- Numbers 4:4 (Pym 30, 2472). -/
def v0_142 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 30 ∧ verseTotal .Hebrew v0_142 = 2472 := ⟨rfl, rfl⟩

/-- Numbers 4:5 (Pym 52, 3312). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Bet, .Nun, .Samekh, .Ayin],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Pe, .Resh, .Kaf, .Tav],
    [.He, .Mem, .Samekh, .KafFinal],
    [.Vav, .Kaf, .Samekh, .Vav],
    [.Bet, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 52 ∧ verseTotal .Hebrew v0_143 = 3312 := ⟨rfl, rfl⟩

/-- Numbers 4:6 (Pym 49, 3838). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Samekh, .Vav, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Tav, .Het, .Shin],
    [.Vav, .Pe, .Resh, .Shin, .Vav],
    [.Bet, .Gimel, .Dalet],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Shin, .Mem, .Vav],
    [.Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 49 ∧ verseTotal .Hebrew v0_144 = 3838 := ⟨rfl, rfl⟩

/-- Numbers 4:7 (Pym 84, 7899). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Pe, .Resh, .Shin, .Vav],
    [.Bet, .Gimel, .Dalet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Qof, .Ayin, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Qof, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Shin, .Vav, .Tav],
    [.He, .Nun, .Samekh, .KafFinal],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 84 ∧ verseTotal .Hebrew v0_145 = 7899 := ⟨rfl, rfl⟩

/-- Numbers 4:8 (Pym 49, 4407). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Gimel, .Dalet],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Kaf, .Samekh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Vav, .Resh],
    [.Tav, .Het, .Shin],
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 49 ∧ verseTotal .Hebrew v0_146 = 4407 := ⟨rfl, rfl⟩

/-- Numbers 4:9 (Pym 78, 7797). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Bet, .Gimel, .Dalet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Kaf, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Nun, .Resh, .Tav],
    [.He, .Mem, .Alef, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Qof, .Het, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Het, .Tav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Shin, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Lamed, .He],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 78 ∧ verseTotal .Hebrew v0_147 = 7797 := ⟨rfl, rfl⟩

/-- Numbers 4:10 (Pym 40, 3252). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .He],
    [.Alef, .Lamed],
    [.Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Vav, .Resh],
    [.Tav, .Het, .Shin],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Vav, .Tet]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 40 ∧ verseTotal .Hebrew v0_148 = 3252 := ⟨rfl, rfl⟩

/-- Numbers 4:11 (Pym 51, 4022). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Zayin, .He, .Bet],
    [.Yod, .Pe, .Resh, .Shin, .Vav],
    [.Bet, .Gimel, .Dalet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Kaf, .Samekh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Vav, .Resh],
    [.Tav, .Het, .Shin],
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 51 ∧ verseTotal .Hebrew v0_149 = 4022 := ⟨rfl, rfl⟩

/-- Numbers 4:12 (Pym 74, 7155). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Shin, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Bet, .MemFinal],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Gimel, .Dalet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Kaf, .Samekh, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Vav, .Resh],
    [.Tav, .Het, .Shin],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Vav, .Tet]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 74 ∧ verseTotal .Hebrew v0_150 = 7155 := ⟨rfl, rfl⟩

/-- Numbers 4:13 (Pym 29, 1840). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Shin, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Pe, .Resh, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Gimel, .Dalet],
    [.Alef, .Resh, .Gimel, .Mem, .NunFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 29 ∧ verseTotal .Hebrew v0_151 = 1840 := ⟨rfl, rfl⟩

/-- Numbers 4:14 (Pym 101, 8900). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Lamed, .Gimel, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Pe, .Resh, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Samekh, .Vav, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Tav, .Het, .Shin],
    [.Vav, .Shin, .Mem, .Vav],
    [.Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 101 ∧ verseTotal .Hebrew v0_152 = 8900 := ⟨rfl, rfl⟩

/-- Numbers 4:15 (Pym 102, 6659). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .Samekh, .Tav],
    [.Alef, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Bet, .Nun, .Samekh, .Ayin],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Mem, .Tav, .Vav],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Alef],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 102 ∧ verseTotal .Hebrew v0_153 = 6659 := ⟨rfl, rfl⟩

/-- Numbers 4:16 (Pym 86, 6609). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Alef, .Vav, .Resh],
    [.Vav, .Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Het, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Pe, .Qof, .Dalet, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Kaf, .Lamed, .Yod, .Vav]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 86 ∧ verseTotal .Hebrew v0_154 = 6609 := ⟨rfl, rfl⟩

/-- Numbers 4:17 (Pym 25, 1188). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 25 ∧ verseTotal .Hebrew v0_155 = 1188 := ⟨rfl, rfl⟩

/-- Numbers 4:18 (Pym 32, 3684). -/
def v0_156 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 32 ∧ verseTotal .Hebrew v0_156 = 3684 := ⟨rfl, rfl⟩

/-- Numbers 4:19 (Pym 78, 6133). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tav, .Vav],
    [.Bet, .Gimel, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Shin, .Alef, .Vav]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 78 ∧ verseTotal .Hebrew v0_157 = 6133 := ⟨rfl, rfl⟩

/-- Numbers 4:20 (Pym 26, 2077). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Kaf, .Bet, .Lamed, .Ayin],
    [.Alef, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Mem, .Tav, .Vav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 26 ∧ verseTotal .Hebrew v0_158 = 2077 := ⟨rfl, rfl⟩

/-- Numbers 4:21 (Pym 18, 895). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 18 ∧ verseTotal .Hebrew v0_159 = 895 := ⟨rfl, rfl⟩

/-- Numbers 4:22 (Pym 35, 3745). -/
def v0_160 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 35 ∧ verseTotal .Hebrew v0_160 = 3745 := ⟨rfl, rfl⟩

/-- Numbers 4:23 (Pym 64, 3807). -/
def v0_161 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Tav, .Pe, .Qof, .Dalet],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Ayin, .Bet, .Dalet, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 64 ∧ verseTotal .Hebrew v0_161 = 3807 := ⟨rfl, rfl⟩

/-- Numbers 4:24 (Pym 27, 2763). -/
def v0_162 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Vav, .Lamed, .Mem, .Shin, .Alef]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 27 ∧ verseTotal .Hebrew v0_162 = 2763 := ⟨rfl, rfl⟩

/-- Numbers 4:25 (Pym 70, 5410). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Mem, .Kaf, .Samekh, .He, .Vav],
    [.Vav, .Mem, .Kaf, .Samekh, .He],
    [.He, .Tav, .Het, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 70 ∧ verseTotal .Hebrew v0_163 = 5410 := ⟨rfl, rfl⟩

/-- Numbers 4:26 (Pym 92, 7717). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Qof, .Lamed, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Tav, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 92 ∧ verseTotal .Hebrew v0_164 = 7717 := ⟨rfl, rfl⟩

/-- Numbers 4:27 (Pym 72, 5748). -/
def v0_165 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Shin, .Alef, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.Bet, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Alef, .MemFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 72 ∧ verseTotal .Hebrew v0_165 = 5748 := ⟨rfl, rfl⟩

/-- Numbers 4:28 (Pym 54, 4581). -/
def v0_166 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 54 ∧ verseTotal .Hebrew v0_166 = 4581 := ⟨rfl, rfl⟩

/-- Numbers 4:29 (Pym 29, 3320). -/
def v0_167 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Tav, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 29 ∧ verseTotal .Hebrew v0_167 = 3320 := ⟨rfl, rfl⟩

/-- Numbers 4:30 (Pym 60, 4107). -/
def v0_168 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Tav, .Pe, .Qof, .Dalet, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 60 ∧ verseTotal .Hebrew v0_168 = 4107 := ⟨rfl, rfl⟩

/-- Numbers 4:31 (Pym 58, 4015). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Shin, .Alef, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Qof, .Resh, .Shin, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .Vav],
    [.Vav, .Ayin, .Mem, .Vav, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 58 ∧ verseTotal .Hebrew v0_169 = 4015 := ⟨rfl, rfl⟩

/-- Numbers 4:32 (Pym 76, 6147). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Dalet, .Tav, .MemFinal],
    [.Vav, .Mem, .Yod, .Tav, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .Bet, .Shin, .Mem, .Tav],
    [.Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Shin, .Alef, .MemFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 76 ∧ verseTotal .Hebrew v0_170 = 6147 := ⟨rfl, rfl⟩

/-- Numbers 4:33 (Pym 53, 4033). -/
def v0_171 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 53 ∧ verseTotal .Hebrew v0_171 = 4033 := ⟨rfl, rfl⟩

/-- Numbers 4:34 (Pym 49, 4040). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 49 ∧ verseTotal .Hebrew v0_172 = 4040 := ⟨rfl, rfl⟩

/-- Numbers 4:35 (Pym 51, 2613). -/
def v0_173 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 51 ∧ verseTotal .Hebrew v0_173 = 2613 := ⟨rfl, rfl⟩

/-- Numbers 4:36 (Pym 36, 2558). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 36 ∧ verseTotal .Hebrew v0_174 = 2558 := ⟨rfl, rfl⟩

/-- Numbers 4:37 (Pym 60, 3742). -/
def v0_175 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Bet, .Dalet],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 60 ∧ verseTotal .Hebrew v0_175 = 3742 := ⟨rfl, rfl⟩

/-- Numbers 4:38 (Pym 31, 2622). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 31 ∧ verseTotal .Hebrew v0_176 = 2622 := ⟨rfl, rfl⟩

/-- Numbers 4:39 (Pym 51, 2613). -/
def v0_177 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 51 ∧ verseTotal .Hebrew v0_177 = 2613 := ⟨rfl, rfl⟩

/-- Numbers 4:40 (Pym 44, 3959). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 44 ∧ verseTotal .Hebrew v0_178 = 3959 := ⟨rfl, rfl⟩

/-- Numbers 4:41 (Pym 57, 3482). -/
def v0_179 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Bet, .Dalet],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 57 ∧ verseTotal .Hebrew v0_179 = 3482 := ⟨rfl, rfl⟩

/-- Numbers 4:42 (Pym 33, 3329). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 33 ∧ verseTotal .Hebrew v0_180 = 3329 := ⟨rfl, rfl⟩

/-- Numbers 4:43 (Pym 51, 2613). -/
def v0_181 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 51 ∧ verseTotal .Hebrew v0_181 = 2613 := ⟨rfl, rfl⟩

/-- Numbers 4:44 (Pym 33, 2862). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 33 ∧ verseTotal .Hebrew v0_182 = 2862 := ⟨rfl, rfl⟩

/-- Numbers 4:45 (Pym 48, 3445). -/
def v0_183 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 48 ∧ verseTotal .Hebrew v0_183 = 3445 := ⟨rfl, rfl⟩

/-- Numbers 4:46 (Pym 56, 4780). -/
def v0_184 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 56 ∧ verseTotal .Hebrew v0_184 = 4780 := ⟨rfl, rfl⟩

/-- Numbers 4:47 (Pym 62, 3865). -/
def v0_185 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.Mem, .Shin, .Alef],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 62 ∧ verseTotal .Hebrew v0_185 = 3865 := ⟨rfl, rfl⟩

/-- Numbers 4:48 (Pym 34, 2474). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Nun, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 34 ∧ verseTotal .Hebrew v0_186 = 2474 := ⟨rfl, rfl⟩

/-- Numbers 4:49 (Pym 62, 4445). -/
def v0_187 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Qof, .Dalet],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Shin, .Alef, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 62 ∧ verseTotal .Hebrew v0_187 = 4445 := ⟨rfl, rfl⟩

/-- Numbers 5:1 (Pym 18, 895). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 18 ∧ verseTotal .Hebrew v0_188 = 895 := ⟨rfl, rfl⟩

/-- Numbers 5:2 (Pym 46, 2705). -/
def v0_189 : VerseOf .Hebrew := [
    [.Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .Lamed],
    [.Tsadi, .Resh, .Vav, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef],
    [.Lamed, .Nun, .Pe, .Shin]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 46 ∧ verseTotal .Hebrew v0_189 = 2705 := ⟨rfl, rfl⟩

/-- Numbers 5:3 (Pym 62, 4391). -/
def v0_190 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Kaf, .Resh],
    [.Ayin, .Dalet],
    [.Nun, .Qof, .Bet, .He],
    [.Tav, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Tav, .Shin, .Lamed, .Het, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 62 ∧ verseTotal .Hebrew v0_190 = 4391 := ⟨rfl, rfl⟩

/-- Numbers 5:4 (Pym 65, 4358). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 65 ∧ verseTotal .Hebrew v0_191 = 4358 := ⟨rfl, rfl⟩

/-- Numbers 5:5 (Pym 18, 895). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 18 ∧ verseTotal .Hebrew v0_192 = 895 := ⟨rfl, rfl⟩

/-- Numbers 5:6 (Pym 63, 3580). -/
def v0_193 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .Mem, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 63 ∧ verseTotal .Hebrew v0_193 = 3580 := ⟨rfl, rfl⟩

/-- Numbers 5:7 (Pym 62, 6193). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Mem, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Het, .Mem, .Yod, .Shin, .Tav, .Vav],
    [.Yod, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Alef, .Shin, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 62 ∧ verseTotal .Hebrew v0_194 = 6193 := ⟨rfl, rfl⟩

/-- Numbers 5:8 (Pym 70, 3490). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Gimel, .Alef, .Lamed],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.He, .Alef, .Shin, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Shin, .MemFinal],
    [.He, .Mem, .Vav, .Shin, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 70 ∧ verseTotal .Hebrew v0_195 = 3490 := ⟨rfl, rfl⟩

/-- Numbers 5:9 (Pym 42, 2804). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 42 ∧ verseTotal .Hebrew v0_196 = 2804 := ⟨rfl, rfl⟩

/-- Numbers 5:10 (Pym 36, 2648). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 36 ∧ verseTotal .Hebrew v0_197 = 2648 := ⟨rfl, rfl⟩

/-- Numbers 5:11 (Pym 18, 895). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 18 ∧ verseTotal .Hebrew v0_198 = 895 := ⟨rfl, rfl⟩

/-- Numbers 5:12 (Pym 48, 3935). -/
def v0_199 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Tet, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Bet, .Vav],
    [.Mem, .Ayin, .Lamed]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 48 ∧ verseTotal .Hebrew v0_199 = 3935 := ⟨rfl, rfl⟩

/-- Numbers 5:13 (Pym 65, 4616). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Kaf, .Bet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .He],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Nun, .Ayin, .Lamed, .MemFinal],
    [.Mem, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Nun, .Samekh, .Tav, .Resh, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Nun, .Tet, .Mem, .Alef, .He],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Pe, .Shin, .He]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 65 ∧ verseTotal .Hebrew v0_200 = 4616 := ⟨rfl, rfl⟩

/-- Numbers 5:14 (Pym 71, 4340). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Qof, .Nun, .Alef, .He],
    [.Vav, .Qof, .Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Tet, .Mem, .Alef, .He],
    [.Alef, .Vav],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Qof, .Nun, .Alef, .He],
    [.Vav, .Qof, .Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Mem, .Alef, .He]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 71 ∧ verseTotal .Hebrew v0_201 = 4340 := ⟨rfl, rfl⟩

/-- Numbers 5:15 (Pym 111, 8407). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Ayin, .Shin, .Yod, .Resh, .Tav],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Qof, .Mem, .Het],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .He],
    [.Kaf, .Yod],
    [.Mem, .Nun, .Het, .Tav],
    [.Qof, .Nun, .Alef, .Tav],
    [.He, .Vav, .Alef],
    [.Mem, .Nun, .Het, .Tav],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Mem, .Zayin, .Kaf, .Resh, .Tav],
    [.Ayin, .Vav, .NunFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 111 ∧ verseTotal .Hebrew v0_202 = 8407 := ⟨rfl, rfl⟩

/-- Numbers 5:16 (Pym 27, 1135). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Ayin, .Mem, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 27 ∧ verseTotal .Hebrew v0_203 = 1135 := ⟨rfl, rfl⟩

/-- Numbers 5:17 (Pym 64, 4037). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Qof, .Resh, .Qof, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 64 ∧ verseTotal .Hebrew v0_204 = 4037 := ⟨rfl, rfl⟩

/-- Numbers 5:18 (Pym 96, 6635). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod, .He],
    [.Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav],
    [.He, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Mem, .Nun, .Het, .Tav],
    [.Qof, .Nun, .Alef, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Yod, .Dalet],
    [.He, .Kaf, .He, .NunFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Mem, .Yod],
    [.He, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Alef, .Resh, .Resh, .Yod, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 96 ∧ verseTotal .Hebrew v0_205 = 6635 := ⟨rfl, rfl⟩

/-- Numbers 5:19 (Pym 79, 5672). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Yod, .Ayin],
    [.Alef, .Tav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Bet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Tet, .Yod, .Tav],
    [.Tet, .Mem, .Alef, .He],
    [.Tav, .Het, .Tav],
    [.Alef, .Yod, .Shin, .KafFinal],
    [.He, .Nun, .Qof, .Yod],
    [.Mem, .Mem, .Yod],
    [.He, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Alef, .Resh, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 79 ∧ verseTotal .Hebrew v0_206 = 5672 := ⟨rfl, rfl⟩

/-- Numbers 5:20 (Pym 50, 5246). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Tet, .Yod, .Tav],
    [.Tav, .Het, .Tav],
    [.Alef, .Yod, .Shin, .KafFinal],
    [.Vav, .Kaf, .Yod],
    [.Nun, .Tet, .Mem, .Alef, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Kaf, .Bet, .Tav, .Vav],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Yod, .Shin, .KafFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 50 ∧ verseTotal .Hebrew v0_207 = 5246 := ⟨rfl, rfl⟩

/-- Numbers 5:21 (Pym 92, 7237). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Yod, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Bet, .Shin, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Shin, .He],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .Bet, .Ayin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Tav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Kaf, .KafFinal],
    [.Nun, .Pe, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Tsadi, .Bet, .He]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 92 ∧ verseTotal .Hebrew v0_208 = 7237 := ⟨rfl, rfl⟩

/-- Numbers 5:22 (Pym 55, 2549). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Mem, .Alef, .Resh, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Mem, .Ayin, .Yod, .KafFinal],
    [.Lamed, .Tsadi, .Bet, .Vav, .Tav],
    [.Bet, .Tet, .NunFinal],
    [.Vav, .Lamed, .Nun, .Pe, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Mem, .NunFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 55 ∧ verseTotal .Hebrew v0_209 = 2549 := ⟨rfl, rfl⟩

/-- Numbers 5:23 (Pym 35, 2163). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Bet],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Vav, .Mem, .Het, .He],
    [.Alef, .Lamed],
    [.Mem, .Yod],
    [.He, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 35 ∧ verseTotal .Hebrew v0_210 = 2163 := ⟨rfl, rfl⟩

/-- Numbers 5:24 (Pym 49, 3303). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Qof, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Alef, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .He],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Mem, .Alef, .Resh, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 49 ∧ verseTotal .Hebrew v0_211 = 3303 := ⟨rfl, rfl⟩

/-- Numbers 5:25 (Pym 62, 3722). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Yod, .Dalet],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav],
    [.He, .Qof, .Nun, .Alef, .Tav],
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 62 ∧ verseTotal .Hebrew v0_212 = 3722 := ⟨rfl, rfl⟩

/-- Numbers 5:26 (Pym 55, 3783). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Mem, .TsadiFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Nun, .Het, .He],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Kaf, .Resh, .Tav, .He],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Shin, .Qof, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 55 ∧ verseTotal .Hebrew v0_213 = 3783 := ⟨rfl, rfl⟩

/-- Numbers 5:27 (Pym 96, 5618). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Qof, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Alef, .MemFinal],
    [.Nun, .Tet, .Mem, .Alef, .He],
    [.Vav, .Tav, .Mem, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Alef, .Yod, .Shin, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .He],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Mem, .Alef, .Resh, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Bet, .Tav, .He],
    [.Bet, .Tet, .Nun, .He],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.Yod, .Resh, .Kaf, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Alef, .Lamed, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .He]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 96 ∧ verseTotal .Hebrew v0_214 = 5618 := ⟨rfl, rfl⟩

/-- Numbers 5:28 (Pym 36, 1907). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Mem, .Alef, .He],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tet, .He, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Nun, .Qof, .Tav, .He],
    [.Vav, .Nun, .Zayin, .Resh, .Ayin, .He],
    [.Zayin, .Resh, .Ayin]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 36 ∧ verseTotal .Hebrew v0_215 = 1907 := ⟨rfl, rfl⟩

/-- Numbers 5:29 (Pym 35, 4726). -/
def v0_216 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Qof, .Nun, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Tet, .He],
    [.Alef, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Nun, .Tet, .Mem, .Alef, .He]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 35 ∧ verseTotal .Hebrew v0_216 = 4726 := ⟨rfl, rfl⟩

/-- Numbers 5:30 (Pym 76, 6261). -/
def v0_217 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Qof, .Nun, .Alef, .He],
    [.Vav, .Qof, .Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 76 ∧ verseTotal .Hebrew v0_217 = 6261 := ⟨rfl, rfl⟩

/-- Numbers 5:31 (Pym 30, 2210). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .He, .Alef, .Shin, .He],
    [.He, .He, .Vav, .Alef],
    [.Tav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 30 ∧ verseTotal .Hebrew v0_218 = 2210 := ⟨rfl, rfl⟩

/-- Numbers 6:1 (Pym 18, 895). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 18 ∧ verseTotal .Hebrew v0_219 = 895 := ⟨rfl, rfl⟩

/-- Numbers 6:2 (Pym 57, 3451). -/
def v0_220 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Lamed, .Alef],
    [.Lamed, .Nun, .Dalet, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Nun, .Zayin, .Yod, .Resh],
    [.Lamed, .He, .Zayin, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 57 ∧ verseTotal .Hebrew v0_220 = 3451 := ⟨rfl, rfl⟩

/-- Numbers 6:3 (Pym 71, 5121). -/
def v0_221 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Yod, .Zayin, .Yod, .Resh],
    [.Het, .Mem, .TsadiFinal],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Het, .Mem, .TsadiFinal],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Shin, .Resh, .Tav],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Tav, .He],
    [.Vav, .Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Lamed, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 71 ∧ verseTotal .Hebrew v0_221 = 5121 := ⟨rfl, rfl⟩

/-- Numbers 6:4 (Pym 45, 2217). -/
def v0_222 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Gimel, .Pe, .NunFinal],
    [.He, .Yod, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Tsadi, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Zayin, .Gimel],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 45 ∧ verseTotal .Hebrew v0_222 = 2217 := ⟨rfl, rfl⟩

/-- Numbers 6:5 (Pym 69, 5539). -/
def v0_223 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Nun, .Dalet, .Resh],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Tav, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Lamed, .Alef, .Tav],
    [.He, .Yod, .Mem, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Zayin, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Gimel, .Dalet, .Lamed],
    [.Pe, .Resh, .Ayin],
    [.Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 69 ∧ verseTotal .Hebrew v0_223 = 5539 := ⟨rfl, rfl⟩

/-- Numbers 6:6 (Pym 27, 1408). -/
def v0_224 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Zayin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Mem, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 27 ∧ verseTotal .Hebrew v0_224 = 1408 := ⟨rfl, rfl⟩

/-- Numbers 6:7 (Pym 50, 2232). -/
def v0_225 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef, .Mem, .Vav],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Alef, .Het, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Mem, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 50 ∧ verseTotal .Hebrew v0_225 = 2232 := ⟨rfl, rfl⟩

/-- Numbers 6:8 (Pym 20, 845). -/
def v0_226 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 20 ∧ verseTotal .Hebrew v0_226 = 845 := ⟨rfl, rfl⟩

/-- Numbers 6:9 (Pym 65, 4735). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Mem, .Vav, .Tav],
    [.Mem, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Pe, .Tav, .Ayin],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Resh, .Alef, .Shin],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Vav, .Gimel, .Lamed, .Het],
    [.Resh, .Alef, .Shin, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tet, .He, .Resh, .Tav, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .Gimel, .Lamed, .Het, .Nun, .Vav]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 65 ∧ verseTotal .Hebrew v0_227 = 4735 := ⟨rfl, rfl⟩

/-- Numbers 6:10 (Pym 51, 3138). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Yod, .Bet, .Alef],
    [.Shin, .Tav, .Yod],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 51 ∧ verseTotal .Hebrew v0_228 = 3138 := ⟨rfl, rfl⟩

/-- Numbers 6:11 (Pym 63, 3985). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Ayin, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Vav, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 63 ∧ verseTotal .Hebrew v0_229 = 3985 := ⟨rfl, rfl⟩

/-- Numbers 6:12 (Pym 63, 3719). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Kaf, .Bet, .Shin],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Alef, .Shin, .MemFinal],
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Tet, .Mem, .Alef],
    [.Nun, .Zayin, .Resh, .Vav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 63 ∧ verseTotal .Hebrew v0_230 = 3719 := ⟨rfl, rfl⟩

/-- Numbers 6:13 (Pym 47, 3649). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Nun, .Zayin, .Yod, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Yod, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 47 ∧ verseTotal .Hebrew v0_231 = 3649 := ⟨rfl, rfl⟩

/-- Numbers 6:14 (Pym 79, 6748). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Shin],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Bet, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Bet, .Tav],
    [.Shin, .Nun, .Tav, .He],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 79 ∧ verseTotal .Hebrew v0_232 = 6748 := ⟨rfl, rfl⟩

/-- Numbers 6:15 (Pym 54, 4907). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Samekh, .Lamed, .Tav],
    [.Het, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Resh, .Qof, .Yod, .Qof, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Mem, .Shin, .Het, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 54 ∧ verseTotal .Hebrew v0_233 = 4907 := ⟨rfl, rfl⟩

/-- Numbers 6:16 (Pym 36, 2718). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Tav, .Vav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 36 ∧ verseTotal .Hebrew v0_234 = 2718 := ⟨rfl, rfl⟩

/-- Numbers 6:17 (Pym 55, 3971). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Yod, .Ayin, .Shin, .He],
    [.Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Samekh, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Samekh, .Kaf, .Vav]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 55 ∧ verseTotal .Hebrew v0_235 = 3971 := ⟨rfl, rfl⟩

/-- Numbers 6:18 (Pym 68, 6670). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Lamed, .Het],
    [.He, .Nun, .Zayin, .Yod, .Resh],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Vav, .Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Shin],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Het, .Tav],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 68 ∧ verseTotal .Hebrew v0_236 = 6670 := ⟨rfl, rfl⟩

/-- Numbers 6:19 (Pym 79, 5430). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .Resh, .Ayin],
    [.Bet, .Shin, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Yod, .Lamed],
    [.Vav, .Het, .Lamed, .Tav],
    [.Mem, .Tsadi, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Lamed],
    [.Vav, .Resh, .Qof, .Yod, .Qof],
    [.Mem, .Tsadi, .He],
    [.Alef, .Het, .Dalet],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.He, .Nun, .Zayin, .Yod, .Resh],
    [.Alef, .Het, .Resh],
    [.He, .Tav, .Gimel, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Nun, .Zayin, .Resh, .Vav]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 79 ∧ verseTotal .Hebrew v0_237 = 5430 := ⟨rfl, rfl⟩

/-- Numbers 6:20 (Pym 75, 5042). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Het, .Zayin, .He],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Vav, .Qof],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Shin, .Tav, .He],
    [.He, .Nun, .Zayin, .Yod, .Resh],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 75 ∧ verseTotal .Hebrew v0_238 = 5042 := ⟨rfl, rfl⟩

/-- Numbers 6:21 (Pym 77, 7397). -/
def v0_239 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Nun, .Zayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Resh],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav],
    [.Kaf, .Pe, .Yod],
    [.Nun, .Dalet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Resh],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.Tav, .Vav, .Resh, .Tav],
    [.Nun, .Zayin, .Resh, .Vav]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 77 ∧ verseTotal .Hebrew v0_239 = 7397 := ⟨rfl, rfl⟩

/-- Numbers 6:22 (Pym 18, 895). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 18 ∧ verseTotal .Hebrew v0_240 = 895 := ⟨rfl, rfl⟩

/-- Numbers 6:23 (Pym 44, 2848). -/
def v0_241 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Tav, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Vav, .Resh],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 44 ∧ verseTotal .Hebrew v0_241 = 2848 := ⟨rfl, rfl⟩

/-- Numbers 6:24 (Pym 15, 854). -/
def v0_242 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Mem, .Resh, .KafFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 15 ∧ verseTotal .Hebrew v0_242 = 854 := ⟨rfl, rfl⟩

/-- Numbers 6:25 (Pym 20, 538). -/
def v0_243 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Het, .Nun, .KafFinal]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 20 ∧ verseTotal .Hebrew v0_243 = 538 := ⟨rfl, rfl⟩

/-- Numbers 6:26 (Pym 25, 1326). -/
def v0_244 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 25 ∧ verseTotal .Hebrew v0_244 = 1326 := ⟨rfl, rfl⟩

/-- Numbers 6:27 (Pym 28, 2136). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .Kaf, .MemFinal]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 28 ∧ verseTotal .Hebrew v0_245 = 2136 := ⟨rfl, rfl⟩

/-- Numbers 7:1 (Pym 83, 6269). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Kaf, .Lamed, .Vav, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Yod, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Shin, .Het, .MemFinal],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 83 ∧ verseTotal .Hebrew v0_246 = 6269 := ⟨rfl, rfl⟩

/-- Numbers 7:2 (Pym 55, 4035). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.He, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Mem, .Tet, .Tav],
    [.He, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 55 ∧ verseTotal .Hebrew v0_247 = 4035 := ⟨rfl, rfl⟩

/-- Numbers 7:3 (Pym 82, 6352). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Shin],
    [.Ayin, .Gimel, .Lamed, .Tav],
    [.Tsadi, .Bet],
    [.Vav, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Qof, .Resh],
    [.Ayin, .Gimel, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Resh],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Vav, .Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 82 ∧ verseTotal .Hebrew v0_248 = 6352 := ⟨rfl, rfl⟩

/-- Numbers 7:4 (Pym 18, 930). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 18 ∧ verseTotal .Hebrew v0_249 = 930 := ⟨rfl, rfl⟩

/-- Numbers 7:5 (Pym 54, 4088). -/
def v0_250 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 54 ∧ verseTotal .Hebrew v0_250 = 4088 := ⟨rfl, rfl⟩

/-- Numbers 7:6 (Pym 36, 3127). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 36 ∧ verseTotal .Hebrew v0_251 = 3127 := ⟨rfl, rfl⟩

/-- Numbers 7:7 (Pym 42, 4783). -/
def v0_252 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Ayin, .Gimel, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Kaf, .Pe, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 42 ∧ verseTotal .Hebrew v0_252 = 4783 := ⟨rfl, rfl⟩

/-- Numbers 7:8 (Pym 60, 5415). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.He, .Ayin, .Gimel, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Nun, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Kaf, .Pe, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 60 ∧ verseTotal .Hebrew v0_253 = 5415 := ⟨rfl, rfl⟩

/-- Numbers 7:9 (Pym 35, 3013). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.Bet, .Kaf, .Tav, .PeFinal],
    [.Yod, .Shin, .Alef, .Vav]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 35 ∧ verseTotal .Hebrew v0_254 = 3013 := ⟨rfl, rfl⟩

/-- Numbers 7:10 (Pym 64, 4264). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Nun, .Kaf, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.He, .Nun, .Shin, .Yod, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 64 ∧ verseTotal .Hebrew v0_255 = 4264 := ⟨rfl, rfl⟩

/-- Numbers 7:11 (Pym 59, 3270). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .MemFinal],
    [.Lamed, .Het, .Nun, .Kaf, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 59 ∧ verseTotal .Hebrew v0_256 = 3270 := ⟨rfl, rfl⟩

/-- Numbers 7:12 (Pym 49, 2523). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Qof, .Resh, .Yod, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 49 ∧ verseTotal .Hebrew v0_257 = 2523 := ⟨rfl, rfl⟩

/-- Numbers 7:13 (Pym 83, 6737). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 83 ∧ verseTotal .Hebrew v0_258 = 6737 := ⟨rfl, rfl⟩

/-- Numbers 7:14 (Pym 20, 1883). -/
def v0_259 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 20 ∧ verseTotal .Hebrew v0_259 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:15 (Pym 32, 1979). -/
def v0_260 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 32 ∧ verseTotal .Hebrew v0_260 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:16 (Pym 16, 1168). -/
def v0_261 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 16 ∧ verseTotal .Hebrew v0_261 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:17 (Pym 70, 4645). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 70 ∧ verseTotal .Hebrew v0_262 = 4645 := ⟨rfl, rfl⟩

/-- Numbers 7:18 (Pym 33, 2880). -/
def v0_263 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.He, .Qof, .Resh, .Yod, .Bet],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Ayin, .Resh],
    [.Nun, .Shin, .Yod, .Alef],
    [.Yod, .Shin, .Shin, .Kaf, .Resh]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 33 ∧ verseTotal .Hebrew v0_263 = 2880 := ⟨rfl, rfl⟩

/-- Numbers 7:19 (Pym 88, 7439). -/
def v0_264 : VerseOf .Hebrew := [
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 88 ∧ verseTotal .Hebrew v0_264 = 7439 := ⟨rfl, rfl⟩

/-- Numbers 7:20 (Pym 20, 1883). -/
def v0_265 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 20 ∧ verseTotal .Hebrew v0_265 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:21 (Pym 32, 1979). -/
def v0_266 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 32 ∧ verseTotal .Hebrew v0_266 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:22 (Pym 16, 1168). -/
def v0_267 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 16 ∧ verseTotal .Hebrew v0_267 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:23 (Pym 68, 4952). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Ayin, .Resh]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 68 ∧ verseTotal .Hebrew v0_268 = 4952 := ⟨rfl, rfl⟩

/-- Numbers 7:24 (Pym 33, 1445). -/
def v0_269 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .NunFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 33 ∧ verseTotal .Hebrew v0_269 = 1445 := ⟨rfl, rfl⟩

/-- Numbers 7:25 (Pym 82, 6731). -/
def v0_270 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 82 ∧ verseTotal .Hebrew v0_270 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:26 (Pym 20, 1883). -/
def v0_271 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 20 ∧ verseTotal .Hebrew v0_271 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:27 (Pym 32, 1979). -/
def v0_272 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 32 ∧ verseTotal .Hebrew v0_272 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:28 (Pym 16, 1168). -/
def v0_273 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 16 ∧ verseTotal .Hebrew v0_273 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:29 (Pym 66, 4181). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .NunFinal]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 66 ∧ verseTotal .Hebrew v0_274 = 4181 := ⟨rfl, rfl⟩

/-- Numbers 7:30 (Pym 37, 1977). -/
def v0_275 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Tsadi, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Shin, .Dalet, .Yod, .Alef, .Vav, .Resh]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 37 ∧ verseTotal .Hebrew v0_275 = 1977 := ⟨rfl, rfl⟩

/-- Numbers 7:31 (Pym 82, 6731). -/
def v0_276 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 82 ∧ verseTotal .Hebrew v0_276 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:32 (Pym 20, 1883). -/
def v0_277 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 20 ∧ verseTotal .Hebrew v0_277 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:33 (Pym 32, 1979). -/
def v0_278 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 32 ∧ verseTotal .Hebrew v0_278 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:34 (Pym 16, 1168). -/
def v0_279 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 16 ∧ verseTotal .Hebrew v0_279 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:35 (Pym 70, 4907). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Tsadi, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Shin, .Dalet, .Yod, .Alef, .Vav, .Resh]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 70 ∧ verseTotal .Hebrew v0_280 = 4907 := ⟨rfl, rfl⟩

/-- Numbers 7:36 (Pym 38, 2433). -/
def v0_281 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Resh, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 38 ∧ verseTotal .Hebrew v0_281 = 2433 := ⟨rfl, rfl⟩

/-- Numbers 7:37 (Pym 82, 6731). -/
def v0_282 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 82 ∧ verseTotal .Hebrew v0_282 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:38 (Pym 20, 1883). -/
def v0_283 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 20 ∧ verseTotal .Hebrew v0_283 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:39 (Pym 32, 1979). -/
def v0_284 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 32 ∧ verseTotal .Hebrew v0_284 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:40 (Pym 16, 1168). -/
def v0_285 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 16 ∧ verseTotal .Hebrew v0_285 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:41 (Pym 71, 5080). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Resh, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 71 ∧ verseTotal .Hebrew v0_286 = 5080 := ⟨rfl, rfl⟩

/-- Numbers 7:42 (Pym 30, 1477). -/
def v0_287 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Alef, .Lamed, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Ayin, .Vav, .Alef, .Lamed]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 30 ∧ verseTotal .Hebrew v0_287 = 1477 := ⟨rfl, rfl⟩

/-- Numbers 7:43 (Pym 82, 6731). -/
def v0_288 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 82 ∧ verseTotal .Hebrew v0_288 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:44 (Pym 20, 1883). -/
def v0_289 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 20 ∧ verseTotal .Hebrew v0_289 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:45 (Pym 32, 1979). -/
def v0_290 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 32 ∧ verseTotal .Hebrew v0_290 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:46 (Pym 16, 1168). -/
def v0_291 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 16 ∧ verseTotal .Hebrew v0_291 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:47 (Pym 68, 4341). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Ayin, .Vav, .Alef, .Lamed]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 68 ∧ verseTotal .Hebrew v0_292 = 4341 := ⟨rfl, rfl⟩

/-- Numbers 7:48 (Pym 37, 1877). -/
def v0_293 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 37 ∧ verseTotal .Hebrew v0_293 = 1877 := ⟨rfl, rfl⟩

/-- Numbers 7:49 (Pym 82, 6731). -/
def v0_294 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 82 ∧ verseTotal .Hebrew v0_294 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:50 (Pym 20, 1883). -/
def v0_295 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 20 ∧ verseTotal .Hebrew v0_295 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:51 (Pym 32, 1979). -/
def v0_296 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 32 ∧ verseTotal .Hebrew v0_296 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:52 (Pym 16, 1168). -/
def v0_297 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 16 ∧ verseTotal .Hebrew v0_297 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:53 (Pym 70, 4635). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 70 ∧ verseTotal .Hebrew v0_298 = 4635 := ⟨rfl, rfl⟩

/-- Numbers 7:54 (Pym 36, 1872). -/
def v0_299 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Gimel, .Mem, .Lamed, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Pe, .Dalet, .He],
    [.Tsadi, .Vav, .Resh]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 36 ∧ verseTotal .Hebrew v0_299 = 1872 := ⟨rfl, rfl⟩

/-- Numbers 7:55 (Pym 82, 6731). -/
def v0_300 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 82 ∧ verseTotal .Hebrew v0_300 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:56 (Pym 20, 1883). -/
def v0_301 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 20 ∧ verseTotal .Hebrew v0_301 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:57 (Pym 32, 1979). -/
def v0_302 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 32 ∧ verseTotal .Hebrew v0_302 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:58 (Pym 16, 1168). -/
def v0_303 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 16 ∧ verseTotal .Hebrew v0_303 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:59 (Pym 70, 4548). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Gimel, .Mem, .Lamed, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Pe, .Dalet, .He],
    [.Tsadi, .Vav, .Resh]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 70 ∧ verseTotal .Hebrew v0_304 = 4548 := ⟨rfl, rfl⟩

/-- Numbers 7:60 (Pym 35, 1714). -/
def v0_305 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Bet, .Yod, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Ayin, .Nun, .Yod]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 35 ∧ verseTotal .Hebrew v0_305 = 1714 := ⟨rfl, rfl⟩

/-- Numbers 7:61 (Pym 82, 6731). -/
def v0_306 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 82 ∧ verseTotal .Hebrew v0_306 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:62 (Pym 20, 1883). -/
def v0_307 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 20 ∧ verseTotal .Hebrew v0_307 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:63 (Pym 32, 1979). -/
def v0_308 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 32 ∧ verseTotal .Hebrew v0_308 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:64 (Pym 16, 1168). -/
def v0_309 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 16 ∧ verseTotal .Hebrew v0_309 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:65 (Pym 68, 4253). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Ayin, .Nun, .Yod]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 68 ∧ verseTotal .Hebrew v0_310 = 4253 := ⟨rfl, rfl⟩

/-- Numbers 7:66 (Pym 34, 1942). -/
def v0_311 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Alef, .Het, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 34 ∧ verseTotal .Hebrew v0_311 = 1942 := ⟨rfl, rfl⟩

/-- Numbers 7:67 (Pym 82, 6731). -/
def v0_312 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 82 ∧ verseTotal .Hebrew v0_312 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:68 (Pym 20, 1883). -/
def v0_313 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 20 ∧ verseTotal .Hebrew v0_313 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:69 (Pym 32, 1979). -/
def v0_314 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 32 ∧ verseTotal .Hebrew v0_314 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:70 (Pym 16, 1168). -/
def v0_315 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 16 ∧ verseTotal .Hebrew v0_315 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:71 (Pym 70, 4779). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Shin, .Dalet, .Yod]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 70 ∧ verseTotal .Hebrew v0_316 = 4779 := ⟨rfl, rfl⟩

/-- Numbers 7:72 (Pym 37, 3004). -/
def v0_317 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Ayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Resh, .NunFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 37 ∧ verseTotal .Hebrew v0_317 = 3004 := ⟨rfl, rfl⟩

/-- Numbers 7:73 (Pym 82, 6731). -/
def v0_318 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 82 ∧ verseTotal .Hebrew v0_318 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:74 (Pym 20, 1883). -/
def v0_319 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 20 ∧ verseTotal .Hebrew v0_319 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:75 (Pym 32, 1979). -/
def v0_320 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 32 ∧ verseTotal .Hebrew v0_320 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:76 (Pym 16, 1168). -/
def v0_321 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 16 ∧ verseTotal .Hebrew v0_321 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:77 (Pym 68, 4583). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Pe, .Gimel, .Ayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Resh, .NunFinal]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 68 ∧ verseTotal .Hebrew v0_322 = 4583 := ⟨rfl, rfl⟩

/-- Numbers 7:78 (Pym 38, 2628). -/
def v0_323 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Het, .Yod, .Resh, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Yod, .Nun, .NunFinal]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 38 ∧ verseTotal .Hebrew v0_323 = 2628 := ⟨rfl, rfl⟩

/-- Numbers 7:79 (Pym 82, 6731). -/
def v0_324 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed, .He],
    [.Mem, .Zayin, .Resh, .Qof],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 82 ∧ verseTotal .Hebrew v0_324 = 6731 := ⟨rfl, rfl⟩

/-- Numbers 7:80 (Pym 20, 1883). -/
def v0_325 : VerseOf .Hebrew := [
    [.Kaf, .PeFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .He],
    [.Qof, .Tet, .Resh, .Tav]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 20 ∧ verseTotal .Hebrew v0_325 = 1883 := ⟨rfl, rfl⟩

/-- Numbers 7:81 (Pym 32, 1979). -/
def v0_326 : VerseOf .Hebrew := [
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 32 ∧ verseTotal .Hebrew v0_326 = 1979 := ⟨rfl, rfl⟩

/-- Numbers 7:82 (Pym 16, 1168). -/
def v0_327 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 16 ∧ verseTotal .Hebrew v0_327 = 1168 := ⟨rfl, rfl⟩

/-- Numbers 7:83 (Pym 67, 4518). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Resh, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Yod, .Nun, .NunFinal]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 67 ∧ verseTotal .Hebrew v0_328 = 4518 := ⟨rfl, rfl⟩

/-- Numbers 7:84 (Pym 81, 8706). -/
def v0_329 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Het, .Nun, .Kaf, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Mem, .Alef, .Tav],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Ayin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Mem, .Zayin, .Resh, .Qof, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 81 ∧ verseTotal .Hebrew v0_329 = 8706 := ⟨rfl, rfl⟩

/-- Numbers 7:85 (Pym 68, 4527). -/
def v0_330 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.He, .Qof, .Ayin, .Resh, .He],
    [.He, .Alef, .Het, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.He, .Mem, .Zayin, .Resh, .Qof],
    [.He, .Alef, .Het, .Dalet],
    [.Kaf, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 68 ∧ verseTotal .Hebrew v0_330 = 4527 := ⟨rfl, rfl⟩

/-- Numbers 7:86 (Pym 61, 6368). -/
def v0_331 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Qof, .Tet, .Resh, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.He, .Kaf, .PeFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Kaf, .Lamed],
    [.Zayin, .He, .Bet],
    [.He, .Kaf, .Pe, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 61 ∧ verseTotal .Hebrew v0_331 = 6368 := ⟨rfl, rfl⟩

/-- Numbers 7:87 (Pym 78, 7287). -/
def v0_332 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Bet, .Qof, .Resh],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Shin, .Ayin, .Yod, .Resh, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 78 ∧ verseTotal .Hebrew v0_332 = 7287 := ⟨rfl, rfl⟩

/-- Numbers 7:88 (Pym 85, 7305). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Qof, .Resh],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.Het, .Nun, .Kaf, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 85 ∧ verseTotal .Hebrew v0_333 = 7305 := ⟨rfl, rfl⟩

/-- Numbers 7:89 (Pym 84, 5631). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.He, .Qof, .Vav, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 84 ∧ verseTotal .Hebrew v0_334 = 5631 := ⟨rfl, rfl⟩

/-- Numbers 8:1 (Pym 18, 895). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 18 ∧ verseTotal .Hebrew v0_335 = 895 := ⟨rfl, rfl⟩

/-- Numbers 8:2 (Pym 58, 4983). -/
def v0_336 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .He, .Ayin, .Lamed, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Nun, .Vav, .Resh, .He],
    [.Yod, .Alef, .Yod, .Resh, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Nun, .Resh, .Vav, .Tav]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 58 ∧ verseTotal .Hebrew v0_336 = 4983 := ⟨rfl, rfl⟩

/-- Numbers 8:3 (Pym 49, 3434). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Nun, .Vav, .Resh, .He],
    [.He, .Ayin, .Lamed, .He],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 49 ∧ verseTotal .Hebrew v0_337 = 3434 := ⟨rfl, rfl⟩

/-- Numbers 8:4 (Pym 71, 5221). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Mem, .Nun, .Resh, .He],
    [.Mem, .Qof, .Shin, .He],
    [.Zayin, .He, .Bet],
    [.Ayin, .Dalet],
    [.Yod, .Resh, .Kaf, .He],
    [.Ayin, .Dalet],
    [.Pe, .Resh, .Het, .He],
    [.Mem, .Qof, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 71 ∧ verseTotal .Hebrew v0_338 = 5221 := ⟨rfl, rfl⟩

/-- Numbers 8:5 (Pym 18, 895). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 18 ∧ verseTotal .Hebrew v0_339 = 895 := ⟨rfl, rfl⟩

/-- Numbers 8:6 (Pym 29, 2730). -/
def v0_340 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tet, .He, .Resh, .Tav],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 29 ∧ verseTotal .Hebrew v0_340 = 2730 := ⟨rfl, rfl⟩

/-- Numbers 8:7 (Pym 64, 3855). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Tet, .He, .Resh, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Yod],
    [.Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Tav, .Ayin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .MemFinal],
    [.Vav, .Kaf, .Bet, .Samekh, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Tet, .He, .Resh, .Vav]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 64 ∧ verseTotal .Hebrew v0_341 = 3855 := ⟨rfl, rfl⟩

/-- Numbers 8:8 (Pym 49, 4205). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Vav, .Mem, .Nun, .Het, .Tav, .Vav],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Pe, .Resh],
    [.Shin, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Tav, .Qof, .Het],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 49 ∧ verseTotal .Hebrew v0_342 = 4205 := ⟨rfl, rfl⟩

/-- Numbers 8:9 (Pym 45, 3605). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Qof, .He, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 45 ∧ verseTotal .Hebrew v0_343 = 3605 := ⟨rfl, rfl⟩

/-- Numbers 8:10 (Pym 48, 2797). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Samekh, .Mem, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 48 ∧ verseTotal .Hebrew v0_344 = 2797 := ⟨rfl, rfl⟩

/-- Numbers 8:11 (Pym 58, 3716). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 58 ∧ verseTotal .Hebrew v0_345 = 3716 := ⟨rfl, rfl⟩

/-- Numbers 8:12 (Pym 68, 3964). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Samekh, .Mem, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 68 ∧ verseTotal .Hebrew v0_346 = 3964 := ⟨rfl, rfl⟩

/-- Numbers 8:13 (Pym 48, 3266). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Dalet, .Tav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .He, .Nun, .Pe, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 48 ∧ verseTotal .Hebrew v0_347 = 3266 := ⟨rfl, rfl⟩

/-- Numbers 8:14 (Pym 36, 2166). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Dalet, .Lamed, .Tav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 36 ∧ verseTotal .Hebrew v0_348 = 2166 := ⟨rfl, rfl⟩

/-- Numbers 8:15 (Pym 50, 3652). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Tet, .He, .Resh, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Nun, .Pe, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 50 ∧ verseTotal .Hebrew v0_349 = 3652 := ⟨rfl, rfl⟩

/-- Numbers 8:16 (Pym 66, 6034). -/
def v0_350 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Lamed, .Yod],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Pe, .Tet, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Het, .MemFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 66 ∧ verseTotal .Hebrew v0_350 = 6034 := ⟨rfl, rfl⟩

/-- Numbers 8:17 (Pym 63, 3804). -/
def v0_351 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 63 ∧ verseTotal .Hebrew v0_351 = 3804 := ⟨rfl, rfl⟩

/-- Numbers 8:18 (Pym 29, 2298). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 29 ∧ verseTotal .Hebrew v0_352 = 2298 := ⟨rfl, rfl⟩

/-- Numbers 8:19 (Pym 118, 8299). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Gimel, .PeFinal],
    [.Bet, .Gimel, .Shin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 118 ∧ verseTotal .Hebrew v0_353 = 8299 := ⟨rfl, rfl⟩

/-- Numbers 8:20 (Pym 70, 4926). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 70 ∧ verseTotal .Hebrew v0_354 = 4926 := ⟨rfl, rfl⟩

/-- Numbers 8:21 (Pym 67, 3290). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Tet, .Alef, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Bet, .Samekh, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Nun, .PeFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Tet, .He, .Resh, .MemFinal]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 67 ∧ verseTotal .Hebrew v0_355 = 3290 := ⟨rfl, rfl⟩

/-- Numbers 8:22 (Pym 82, 4352). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Bet, .Alef, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 82 ∧ verseTotal .Hebrew v0_356 = 4352 := ⟨rfl, rfl⟩

/-- Numbers 8:23 (Pym 18, 895). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 18 ∧ verseTotal .Hebrew v0_357 = 895 := ⟨rfl, rfl⟩

/-- Numbers 8:24 (Pym 54, 3466). -/
def v0_358 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Tsadi, .Bet, .Alef],
    [.Bet, .Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 54 ∧ verseTotal .Hebrew v0_358 = 3466 := ⟨rfl, rfl⟩

/-- Numbers 8:25 (Pym 35, 1591). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Yod, .Shin, .Vav, .Bet],
    [.Mem, .Tsadi, .Bet, .Alef],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 35 ∧ verseTotal .Hebrew v0_359 = 1591 := ⟨rfl, rfl⟩

/-- Numbers 8:26 (Pym 57, 5202). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Tav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Vav, .Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Kaf, .Kaf, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Mem, .Resh, .Tav, .MemFinal]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 57 ∧ verseTotal .Hebrew v0_360 = 5202 := ⟨rfl, rfl⟩

/-- Numbers 9:1 (Pym 60, 4543). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 60 ∧ verseTotal .Hebrew v0_361 = 4543 := ⟨rfl, rfl⟩

/-- Numbers 9:2 (Pym 25, 1677). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Vav]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 25 ∧ verseTotal .Hebrew v0_362 = 1677 := ⟨rfl, rfl⟩

/-- Numbers 9:3 (Pym 66, 5235). -/
def v0_363 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Het, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 66 ∧ verseTotal .Hebrew v0_363 = 5235 := ⟨rfl, rfl⟩

/-- Numbers 9:4 (Pym 26, 2154). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.He, .Pe, .Samekh, .Het]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 26 ∧ verseTotal .Hebrew v0_364 = 2154 := ⟨rfl, rfl⟩

/-- Numbers 9:5 (Pym 82, 6013). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 82 ∧ verseTotal .Hebrew v0_365 = 6013 := ⟨rfl, rfl⟩

/-- Numbers 9:6 (Pym 80, 4036). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 80 ∧ verseTotal .Hebrew v0_366 = 4036 := ⟨rfl, rfl⟩

/-- Numbers 9:7 (Pym 80, 4600). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Nun, .Gimel, .Resh, .Ayin],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Ayin, .Dalet, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 80 ∧ verseTotal .Hebrew v0_367 = 4600 := ⟨rfl, rfl⟩

/-- Numbers 9:8 (Pym 35, 1492). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Alef, .Shin, .Mem, .Ayin, .He],
    [.Mem, .He],
    [.Yod, .Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 35 ∧ verseTotal .Hebrew v0_368 = 1492 := ⟨rfl, rfl⟩

/-- Numbers 9:9 (Pym 18, 895). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 18 ∧ verseTotal .Hebrew v0_369 = 895 := ⟨rfl, rfl⟩

/-- Numbers 9:10 (Pym 70, 4235). -/
def v0_370 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Tet, .Mem, .Alef],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Alef, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Resh, .Het, .Qof, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Vav],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 70 ∧ verseTotal .Hebrew v0_370 = 4235 := ⟨rfl, rfl⟩

/-- Numbers 9:11 (Pym 54, 3971). -/
def v0_371 : VerseOf .Hebrew := [
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Mem, .Resh, .Resh, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .He, .Vav]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 54 ∧ verseTotal .Hebrew v0_371 = 3971 := ⟨rfl, rfl⟩

/-- Numbers 9:12 (Pym 47, 3357). -/
def v0_372 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Yod, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Tsadi, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Resh, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Het, .Qof, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 47 ∧ verseTotal .Hebrew v0_372 = 3357 := ⟨rfl, rfl⟩

/-- Numbers 9:13 (Pym 94, 5189). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Vav, .Het, .Dalet, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .He],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.He, .Qof, .Resh, .Yod, .Bet],
    [.Bet, .Mem, .Ayin, .Dalet, .Vav],
    [.Het, .Tet, .Alef, .Vav],
    [.Yod, .Shin, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 94 ∧ verseTotal .Hebrew v0_373 = 5189 := ⟨rfl, rfl⟩

/-- Numbers 9:14 (Pym 73, 4530). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Gimel, .Resh],
    [.Vav, .Ayin, .Shin, .He],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Het, .Qof, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Vav, .Kaf, .Mem, .Shin, .Pe, .Tet, .Vav],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Het, .Qof, .He],
    [.Alef, .Het, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.Vav, .Lamed, .Alef, .Zayin, .Resh, .Het],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 73 ∧ verseTotal .Hebrew v0_374 = 4530 := ⟨rfl, rfl⟩

/-- Numbers 9:15 (Pym 66, 4424). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Kaf, .Samekh, .He],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Alef, .He, .Lamed],
    [.He, .Ayin, .Dalet, .Tav],
    [.Vav, .Bet, .Ayin, .Resh, .Bet],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 66 ∧ verseTotal .Hebrew v0_375 = 4424 := ⟨rfl, rfl⟩

/-- Numbers 9:16 (Pym 30, 1503). -/
def v0_376 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Yod, .Kaf, .Samekh, .Nun, .Vav],
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 30 ∧ verseTotal .Hebrew v0_376 = 1503 := ⟨rfl, rfl⟩

/-- Numbers 9:17 (Pym 71, 4638). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Yod],
    [.He, .Ayin, .Lamed, .Tav],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Shin, .MemFinal],
    [.Yod, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 71 ∧ verseTotal .Hebrew v0_377 = 4638 := ⟨rfl, rfl⟩

/-- Numbers 9:18 (Pym 60, 3016). -/
def v0_378 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Het, .Nun, .Vav]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 60 ∧ verseTotal .Hebrew v0_378 = 3016 := ⟨rfl, rfl⟩

/-- Numbers 9:19 (Pym 57, 4031). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Alef, .Resh, .Yod, .KafFinal],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 57 ∧ verseTotal .Hebrew v0_379 = 4031 := ⟨rfl, rfl⟩

/-- Numbers 9:20 (Pym 54, 2675). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 54 ∧ verseTotal .Hebrew v0_380 = 2675 := ⟨rfl, rfl⟩

/-- Numbers 9:21 (Pym 66, 3254). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Mem, .Ayin, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Nun, .Samekh, .Ayin, .Vav],
    [.Alef, .Vav],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .Nun, .Samekh, .Ayin, .Vav]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 66 ∧ verseTotal .Hebrew v0_381 = 3254 := ⟨rfl, rfl⟩

/-- Numbers 9:22 (Pym 72, 3502). -/
def v0_382 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Het, .Dalet, .Shin],
    [.Alef, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .He, .Alef, .Resh, .Yod, .KafFinal],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Vav, .Bet, .He, .Ayin, .Lamed, .Tav, .Vav],
    [.Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 72 ∧ verseTotal .Hebrew v0_382 = 3502 := ⟨rfl, rfl⟩

/-- Numbers 9:23 (Pym 54, 3188). -/
def v0_383 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 54 ∧ verseTotal .Hebrew v0_383 = 3188 := ⟨rfl, rfl⟩

/-- Numbers 10:1 (Pym 18, 895). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 18 ∧ verseTotal .Hebrew v0_384 = 895 := ⟨rfl, rfl⟩

/-- Numbers 10:2 (Pym 56, 5398). -/
def v0_385 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Shin, .Tav, .Yod],
    [.Het, .Tsadi, .Vav, .Tsadi, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Qof, .Shin, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Qof, .Resh, .Alef],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Lamed, .Mem, .Samekh, .Ayin],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Nun, .Vav, .Tav]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 56 ∧ verseTotal .Hebrew v0_385 = 5398 := ⟨rfl, rfl⟩

/-- Numbers 10:3 (Pym 36, 1651). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .He, .NunFinal],
    [.Vav, .Nun, .Vav, .Ayin, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 36 ∧ verseTotal .Hebrew v0_386 = 1651 := ⟨rfl, rfl⟩

/-- Numbers 10:4 (Pym 42, 2836). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Alef, .Het, .Tav],
    [.Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Vav, .Nun, .Vav, .Ayin, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 42 ∧ verseTotal .Hebrew v0_387 = 2836 := ⟨rfl, rfl⟩

/-- Numbers 10:5 (Pym 31, 2660). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Ayin, .Tav, .MemFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Vav, .Nun, .Samekh, .Ayin, .Vav],
    [.He, .Mem, .Het, .Nun, .Vav, .Tav],
    [.He, .Het, .Nun, .Yod, .MemFinal],
    [.Qof, .Dalet, .Mem, .He]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 31 ∧ verseTotal .Hebrew v0_388 = 2660 := ⟨rfl, rfl⟩

/-- Numbers 10:6 (Pym 53, 5298). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Ayin, .Tav, .MemFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .Nun, .Samekh, .Ayin, .Vav],
    [.He, .Mem, .Het, .Nun, .Vav, .Tav],
    [.He, .Het, .Nun, .Yod, .MemFinal],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Lamed, .Mem, .Samekh, .Ayin, .Yod, .He, .MemFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 53 ∧ verseTotal .Hebrew v0_389 = 5298 := ⟨rfl, rfl⟩

/-- Numbers 10:7 (Pym 26, 2398). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Qof, .He, .Yod, .Lamed],
    [.Alef, .Tav],
    [.He, .Qof, .He, .Lamed],
    [.Tav, .Tav, .Qof, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Resh, .Yod, .Ayin, .Vav]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 26 ∧ verseTotal .Hebrew v0_390 = 2398 := ⟨rfl, rfl⟩

/-- Numbers 10:8 (Pym 48, 3341). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 48 ∧ verseTotal .Hebrew v0_391 = 3341 := ⟨rfl, rfl⟩

/-- Numbers 10:9 (Pym 79, 5809). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Resh],
    [.He, .Tsadi, .Resh, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Resh, .Ayin, .Tav, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Nun, .Zayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Vav, .Shin, .Ayin, .Tav, .MemFinal],
    [.Mem, .Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 79 ∧ verseTotal .Hebrew v0_392 = 5809 := ⟨rfl, rfl⟩

/-- Numbers 10:10 (Pym 101, 5919). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Het, .Tav, .Kaf, .MemFinal],
    [.Vav, .Bet, .Mem, .Vav, .Ayin, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Resh, .Alef, .Shin, .Yod],
    [.Het, .Dalet, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Qof, .Ayin, .Tav, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 101 ∧ verseTotal .Hebrew v0_393 = 5919 := ⟨rfl, rfl⟩

/-- Numbers 10:11 (Pym 50, 4127). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.Nun, .Ayin, .Lamed, .He],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 50 ∧ verseTotal .Hebrew v0_394 = 4127 := ⟨rfl, rfl⟩

/-- Numbers 10:12 (Pym 47, 2566). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Samekh, .Ayin, .Yod, .He, .MemFinal],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Kaf, .NunFinal],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 47 ∧ verseTotal .Hebrew v0_395 = 2566 := ⟨rfl, rfl⟩

/-- Numbers 10:13 (Pym 25, 1287). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 25 ∧ verseTotal .Hebrew v0_396 = 1287 := ⟨rfl, rfl⟩

/-- Numbers 10:14 (Pym 51, 2346). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Dalet, .Gimel, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 51 ∧ verseTotal .Hebrew v0_397 = 2346 := ⟨rfl, rfl⟩

/-- Numbers 10:15 (Pym 28, 2094). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .Ayin, .Resh]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 28 ∧ verseTotal .Hebrew v0_398 = 2094 := ⟨rfl, rfl⟩

/-- Numbers 10:16 (Pym 28, 600). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 28 ∧ verseTotal .Hebrew v0_399 = 600 := ⟨rfl, rfl⟩
