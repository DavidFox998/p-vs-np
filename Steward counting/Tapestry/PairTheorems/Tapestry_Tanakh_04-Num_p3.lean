/-!
# The Tapestry — Tanakh 04-Num, part 3 of 4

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


/-- Numbers 22:30 (Pym 79, 5255). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Tav, .Nun, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Bet, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Ayin, .Vav, .Dalet, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .He, .Samekh, .Kaf, .NunFinal],
    [.He, .Samekh, .Kaf, .Nun, .Tav, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Kaf, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 79 ∧ verseTotal .Hebrew v2_0 = 5255 := ⟨rfl, rfl⟩

/-- Numbers 22:31 (Pym 67, 3497). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tsadi, .Bet],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Het, .Resh, .Bet, .Vav],
    [.Shin, .Lamed, .Pe, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Dalet],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Alef, .Pe, .Yod, .Vav]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 67 ∧ verseTotal .Hebrew v2_1 = 3497 := ⟨rfl, rfl⟩

/-- Numbers 22:32 (Pym 72, 4420). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Tav, .Nun, .KafFinal],
    [.Zayin, .He],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .Shin, .Tet, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Tet],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 72 ∧ verseTotal .Hebrew v2_2 = 4420 := ⟨rfl, rfl⟩

/-- Numbers 22:33 (Pym 67, 5783). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef, .Nun, .Yod],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Vav, .Tav, .Tet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Zayin, .He],
    [.Shin, .Lamed, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Nun, .Tet, .Tav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .Kaf, .He],
    [.He, .Resh, .Gimel, .Tav, .Yod],
    [.Vav, .Alef, .Vav, .Tav, .He],
    [.He, .Het, .Yod, .Yod, .Tav, .Yod]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 67 ∧ verseTotal .Hebrew v2_3 = 5783 := ⟨rfl, rfl⟩

/-- Numbers 22:34 (Pym 72, 4383). -/
def v2_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Nun, .Tsadi, .Bet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Vav, .Bet, .He],
    [.Lamed, .Yod]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 72 ∧ verseTotal .Hebrew v2_4 = 4383 := ⟨rfl, rfl⟩

/-- Numbers 22:35 (Pym 73, 4614). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Pe, .Samekh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Bet, .Lamed, .Qof]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 73 ∧ verseTotal .Hebrew v2_5 = 4614 := ⟨rfl, rfl⟩

/-- Numbers 22:36 (Pym 60, 3624). -/
def v2_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .Lamed, .Qof],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Gimel, .Bet, .Vav, .Lamed]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 60 ∧ verseTotal .Hebrew v2_6 = 3624 := ⟨rfl, rfl⟩

/-- Numbers 22:37 (Pym 62, 2998). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed, .Yod],
    [.He, .Alef, .Mem, .Nun, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Kaf, .Bet, .Dalet, .KafFinal]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 62 ∧ verseTotal .Hebrew v2_7 = 2998 := ⟨rfl, rfl⟩

/-- Numbers 22:38 (Pym 71, 3861). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.He, .Nun, .He],
    [.Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Tav, .He],
    [.He, .Yod, .Kaf, .Vav, .Lamed],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Pe, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .Dalet, .Bet, .Resh]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 71 ∧ verseTotal .Hebrew v2_8 = 3861 := ⟨rfl, rfl⟩

/-- Numbers 22:39 (Pym 26, 1689). -/
def v2_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Lamed, .Qof],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Het, .Tsadi, .Vav, .Tav]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 26 ∧ verseTotal .Hebrew v2_9 = 1689 := ⟨rfl, rfl⟩

/-- Numbers 22:40 (Pym 37, 2634). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Bet, .Lamed, .Qof],
    [.Bet, .Qof, .Resh],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Lamed, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 37 ∧ verseTotal .Hebrew v2_10 = 2634 := ⟨rfl, rfl⟩

/-- Numbers 22:41 (Pym 47, 2718). -/
def v2_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .He, .Vav],
    [.Bet, .Mem, .Vav, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Shin, .MemFinal],
    [.Qof, .Tsadi, .He],
    [.He, .Ayin, .MemFinal]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 47 ∧ verseTotal .Hebrew v2_11 = 2718 := ⟨rfl, rfl⟩

/-- Numbers 23:1 (Pym 58, 2823). -/
def v2_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.Bet, .Nun, .He],
    [.Lamed, .Yod],
    [.Bet, .Zayin, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Mem, .Zayin, .Bet, .Het, .Tav],
    [.Vav, .He, .Kaf, .NunFinal],
    [.Lamed, .Yod],
    [.Bet, .Zayin, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 58 ∧ verseTotal .Hebrew v2_12 = 2823 := ⟨rfl, rfl⟩

/-- Numbers 23:2 (Pym 41, 2169). -/
def v2_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Lamed, .Qof],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.Vav, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Pe, .Resh],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Bet, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 41 ∧ verseTotal .Hebrew v2_13 = 2169 := ⟨rfl, rfl⟩

/-- Numbers 23:3 (Pym 73, 4341). -/
def v2_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Qof],
    [.He, .Tav, .Yod, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav, .KafFinal],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Qof, .Resh, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Mem, .He],
    [.Yod, .Resh, .Alef, .Nun, .Yod],
    [.Vav, .He, .Gimel, .Dalet, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Pe, .Yod]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 73 ∧ verseTotal .Hebrew v2_14 = 4341 := ⟨rfl, rfl⟩

/-- Numbers 23:4 (Pym 56, 3707). -/
def v2_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .Tav],
    [.Ayin, .Resh, .Kaf, .Tav, .Yod],
    [.Vav, .Alef, .Ayin, .Lamed],
    [.Pe, .Resh],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Bet, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 56 ∧ verseTotal .Hebrew v2_15 = 3707 := ⟨rfl, rfl⟩

/-- Numbers 23:5 (Pym 38, 2187). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Pe, .Yod],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.Vav, .Kaf, .He],
    [.Tav, .Dalet, .Bet, .Resh]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 38 ∧ verseTotal .Hebrew v2_16 = 2187 := ⟨rfl, rfl⟩

/-- Numbers 23:6 (Pym 34, 1806). -/
def v2_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 34 ∧ verseTotal .Hebrew v2_17 = 1806 := ⟨rfl, rfl⟩

/-- Numbers 23:7 (Pym 66, 3486). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Yod, .Nun, .Het, .Nun, .Yod],
    [.Bet, .Lamed, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .He, .Resh, .Resh, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Lamed, .Kaf, .He],
    [.Alef, .Resh, .He],
    [.Lamed, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Lamed, .Kaf, .He],
    [.Zayin, .Ayin, .Mem, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 66 ∧ verseTotal .Hebrew v2_18 = 3486 := ⟨rfl, rfl⟩

/-- Numbers 23:8 (Pym 28, 660). -/
def v2_19 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Qof, .Bet],
    [.Lamed, .Alef],
    [.Qof, .Bet, .He],
    [.Alef, .Lamed],
    [.Vav, .Mem, .He],
    [.Alef, .Zayin, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Zayin, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 28 ∧ verseTotal .Hebrew v2_19 = 660 := ⟨rfl, rfl⟩

/-- Numbers 23:9 (Pym 53, 3662). -/
def v2_20 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Resh, .Alef, .Shin],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Alef, .Nun, .Vav],
    [.Vav, .Mem, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Alef, .Shin, .Vav, .Resh, .Nun, .Vav],
    [.He, .NunFinal],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Dalet],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Vav, .Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Het, .Shin, .Bet]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 53 ∧ verseTotal .Hebrew v2_20 = 3662 := ⟨rfl, rfl⟩

/-- Numbers 23:10 (Pym 56, 5684). -/
def v2_21 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Mem, .Nun, .He],
    [.Ayin, .Pe, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Mem, .Samekh, .Pe, .Resh],
    [.Alef, .Tav],
    [.Resh, .Bet, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Mem, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Tav, .Yod],
    [.Kaf, .Mem, .He, .Vav]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 56 ∧ verseTotal .Hebrew v2_21 = 5684 := ⟨rfl, rfl⟩

/-- Numbers 23:11 (Pym 46, 3060). -/
def v2_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Yod],
    [.Lamed, .Qof, .Bet],
    [.Alef, .Yod, .Bet, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Bet, .Resh, .KafFinal]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 46 ∧ verseTotal .Hebrew v2_22 = 3060 := ⟨rfl, rfl⟩

/-- Numbers 23:12 (Pym 39, 2993). -/
def v2_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .Shin, .Mem, .Resh],
    [.Lamed, .Dalet, .Bet, .Resh]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 39 ∧ verseTotal .Hebrew v2_23 = 2993 := ⟨rfl, rfl⟩

/-- Numbers 23:13 (Pym 70, 5143). -/
def v2_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Lamed, .Qof],
    [.Lamed, .KafFinal],
    [.Nun, .Alef],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Alef, .Nun, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Pe, .Samekh],
    [.Qof, .Tsadi, .He, .Vav],
    [.Tav, .Resh, .Alef, .He],
    [.Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Vav, .Qof, .Bet, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 70 ∧ verseTotal .Hebrew v2_24 = 5143 := ⟨rfl, rfl⟩

/-- Numbers 23:14 (Pym 51, 2753). -/
def v2_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Shin, .Dalet, .He],
    [.Tsadi, .Pe, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Samekh, .Gimel, .He],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Mem, .Zayin, .Bet, .Het, .Tav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Pe, .Resh],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Bet, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 51 ∧ verseTotal .Hebrew v2_25 = 2753 := ⟨rfl, rfl⟩

/-- Numbers 23:15 (Pym 34, 1990). -/
def v2_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.He, .Tav, .Yod, .Tsadi, .Bet],
    [.Kaf, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav, .KafFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Qof, .Resh, .He],
    [.Kaf, .He]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 34 ∧ verseTotal .Hebrew v2_26 = 1990 := ⟨rfl, rfl⟩

/-- Numbers 23:16 (Pym 45, 2540). -/
def v2_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Pe, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.Vav, .Kaf, .He],
    [.Tav, .Dalet, .Bet, .Resh]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 45 ∧ verseTotal .Hebrew v2_27 = 2540 := ⟨rfl, rfl⟩

/-- Numbers 23:17 (Pym 51, 2555). -/
def v2_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Nun, .Vav],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav, .Vav],
    [.Vav, .Shin, .Resh, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Lamed, .Qof],
    [.Mem, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 51 ∧ verseTotal .Hebrew v2_28 = 2555 := ⟨rfl, rfl⟩

/-- Numbers 23:18 (Pym 38, 2234). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .MemFinal],
    [.Bet, .Lamed, .Qof],
    [.Vav, .Shin, .Mem, .Ayin],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Ayin, .Dalet, .Yod],
    [.Bet, .Nun, .Vav],
    [.Tsadi, .Pe, .Resh]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 38 ∧ verseTotal .Hebrew v2_29 = 2234 := ⟨rfl, rfl⟩

/-- Numbers 23:19 (Pym 51, 2179). -/
def v2_30 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .Zayin, .Bet],
    [.Vav, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Het, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Mem, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Yod, .Mem, .Nun, .He]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 51 ∧ verseTotal .Hebrew v2_30 = 2179 := ⟨rfl, rfl⟩

/-- Numbers 23:20 (Pym 24, 1463). -/
def v2_31 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Bet, .Resh, .KafFinal],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Vav, .Bet, .Resh, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .He]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 24 ∧ verseTotal .Hebrew v2_31 = 1463 := ⟨rfl, rfl⟩

/-- Numbers 23:21 (Pym 52, 2598). -/
def v2_32 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .Tet],
    [.Alef, .Vav, .NunFinal],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Alef, .He],
    [.Ayin, .Mem, .Lamed],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Tav, .Resh, .Vav, .Ayin, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Vav]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 52 ∧ verseTotal .Hebrew v2_32 = 2598 := ⟨rfl, rfl⟩

/-- Numbers 23:22 (Pym 25, 1891). -/
def v2_33 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Mem, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Tav, .Vav, .Ayin, .Pe, .Tav],
    [.Resh, .Alef, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 25 ∧ verseTotal .Hebrew v2_33 = 1891 := ⟨rfl, rfl⟩

/-- Numbers 23:23 (Pym 50, 3169). -/
def v2_34 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Het, .Shin],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Samekh, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Ayin, .Tav],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .He],
    [.Pe, .Ayin, .Lamed],
    [.Alef, .Lamed]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 50 ∧ verseTotal .Hebrew v2_34 = 3169 := ⟨rfl, rfl⟩

/-- Numbers 23:24 (Pym 50, 3052). -/
def v2_35 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed, .Bet, .Yod, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Vav, .Kaf, .Alef, .Resh, .Yod],
    [.Yod, .Tav, .Nun, .Shin, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Dalet],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Dalet, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Yod, .Shin, .Tav, .He]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 50 ∧ verseTotal .Hebrew v2_35 = 3052 := ⟨rfl, rfl⟩

/-- Numbers 23:25 (Pym 38, 2270). -/
def v2_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Gimel, .MemFinal],
    [.Qof, .Bet],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Bet, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Resh, .Kaf, .Nun, .Vav]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 38 ∧ verseTotal .Hebrew v2_36 = 2270 := ⟨rfl, rfl⟩

/-- Numbers 23:26 (Pym 54, 3258). -/
def v2_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.He, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Ayin, .Shin, .He]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 54 ∧ verseTotal .Hebrew v2_37 = 3258 := ⟨rfl, rfl⟩

/-- Numbers 23:27 (Pym 61, 2957). -/
def v2_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Alef, .Qof, .Het, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Tav, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 61 ∧ verseTotal .Hebrew v2_38 = 2957 := ⟨rfl, rfl⟩

/-- Numbers 23:28 (Pym 37, 2851). -/
def v2_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Ayin, .Vav, .Resh],
    [.He, .Nun, .Shin, .Qof, .PeFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Shin, .Yod, .Mem, .NunFinal]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 37 ∧ verseTotal .Hebrew v2_39 = 2851 := ⟨rfl, rfl⟩

/-- Numbers 23:29 (Pym 58, 2823). -/
def v2_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.Bet, .Nun, .He],
    [.Lamed, .Yod],
    [.Bet, .Zayin, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Mem, .Zayin, .Bet, .Het, .Tav],
    [.Vav, .He, .Kaf, .NunFinal],
    [.Lamed, .Yod],
    [.Bet, .Zayin, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 58 ∧ verseTotal .Hebrew v2_40 = 2823 := ⟨rfl, rfl⟩

/-- Numbers 23:30 (Pym 33, 1924). -/
def v2_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Lamed, .Qof],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Pe, .Resh],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Bet, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 33 ∧ verseTotal .Hebrew v2_41 = 1924 := ⟨rfl, rfl⟩

/-- Numbers 24:1 (Pym 72, 4545). -/
def v2_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Kaf, .Pe, .Ayin, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Nun, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Nun, .Yod, .Vav]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 72 ∧ verseTotal .Hebrew v2_42 = 4545 := ⟨rfl, rfl⟩

/-- Numbers 24:2 (Pym 51, 3729). -/
def v2_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Kaf, .NunFinal],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 51 ∧ verseTotal .Hebrew v2_43 = 3729 := ⟨rfl, rfl⟩

/-- Numbers 24:3 (Pym 41, 2695). -/
def v2_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Bet, .Ayin, .Resh],
    [.Vav, .Nun, .Alef, .MemFinal],
    [.He, .Gimel, .Bet, .Resh],
    [.Shin, .Tav, .MemFinal],
    [.He, .Ayin, .Yod, .NunFinal]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 41 ∧ verseTotal .Hebrew v2_44 = 2695 := ⟨rfl, rfl⟩

/-- Numbers 24:4 (Pym 39, 2083). -/
def v2_45 : VerseOf .Hebrew := [
    [.Nun, .Alef, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Mem, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Het, .Zayin, .He],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Het, .Zayin, .He],
    [.Nun, .Pe, .Lamed],
    [.Vav, .Gimel, .Lamed, .Vav, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 39 ∧ verseTotal .Hebrew v2_45 = 2083 := ⟨rfl, rfl⟩

/-- Numbers 24:5 (Pym 26, 1691). -/
def v2_46 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tet, .Bet, .Vav],
    [.Alef, .He, .Lamed, .Yod, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Shin, .Kaf, .Nun, .Tav, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 26 ∧ verseTotal .Hebrew v2_46 = 1691 := ⟨rfl, rfl⟩

/-- Numbers 24:6 (Pym 45, 1810). -/
def v2_47 : VerseOf .Hebrew := [
    [.Kaf, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tet, .Yod, .Vav],
    [.Kaf, .Gimel, .Nun, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .He, .Resh],
    [.Kaf, .Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 45 ∧ verseTotal .Hebrew v2_47 = 1810 := ⟨rfl, rfl⟩

/-- Numbers 24:7 (Pym 46, 2512). -/
def v2_48 : VerseOf .Hebrew := [
    [.Yod, .Zayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Dalet, .Lamed, .Yod, .Vav],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Mem, .Alef, .Gimel, .Gimel],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Tav, .Nun, .Shin, .Alef],
    [.Mem, .Lamed, .Kaf, .Tav, .Vav]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 46 ∧ verseTotal .Hebrew v2_48 = 2512 := ⟨rfl, rfl⟩

/-- Numbers 24:8 (Pym 58, 3465). -/
def v2_49 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Mem, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Tav, .Vav, .Ayin, .Pe, .Tav],
    [.Resh, .Alef, .MemFinal],
    [.Lamed, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Tsadi, .Resh, .Yod, .Vav],
    [.Vav, .Ayin, .Tsadi, .Mem, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Gimel, .Resh, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod, .Vav],
    [.Yod, .Mem, .Het, .TsadiFinal]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 58 ∧ verseTotal .Hebrew v2_49 = 3465 := ⟨rfl, rfl⟩

/-- Numbers 24:9 (Pym 44, 2542). -/
def v2_50 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Ayin],
    [.Shin, .Kaf, .Bet],
    [.Kaf, .Alef, .Resh, .Yod],
    [.Vav, .Kaf, .Lamed, .Bet, .Yod, .Alef],
    [.Mem, .Yod],
    [.Yod, .Qof, .Yod, .Mem, .Nun, .Vav],
    [.Mem, .Bet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Vav, .Alef, .Resh, .Resh, .Yod, .KafFinal],
    [.Alef, .Resh, .Vav, .Resh]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 44 ∧ verseTotal .Hebrew v2_50 = 2542 := ⟨rfl, rfl⟩

/-- Numbers 24:10 (Pym 74, 4623). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Samekh, .Pe, .Qof],
    [.Alef, .Tav],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Qof],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Qof, .Bet],
    [.Alef, .Yod, .Bet, .Yod],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Bet, .Resh, .KafFinal],
    [.Zayin, .He],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 74 ∧ verseTotal .Hebrew v2_51 = 4623 := ⟨rfl, rfl⟩

/-- Numbers 24:11 (Pym 46, 2046). -/
def v2_52 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Resh, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.Alef, .Kaf, .Bet, .Dalet, .KafFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Nun, .Ayin, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 46 ∧ verseTotal .Hebrew v2_52 = 2046 := ⟨rfl, rfl⟩

/-- Numbers 24:12 (Pym 46, 2960). -/
def v2_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Qof],
    [.He, .Lamed, .Alef],
    [.Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 46 ∧ verseTotal .Hebrew v2_53 = 2960 := ⟨rfl, rfl⟩

/-- Numbers 24:13 (Pym 78, 4798). -/
def v2_54 : VerseOf .Hebrew := [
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
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Alef, .Vav],
    [.Resh, .Ayin, .He],
    [.Mem, .Lamed, .Bet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Dalet, .Bet, .Resh]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 78 ∧ verseTotal .Hebrew v2_54 = 4798 := ⟨rfl, rfl⟩

/-- Numbers 24:14 (Pym 52, 2957). -/
def v2_55 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Lamed, .Kaf, .He],
    [.Alef, .Yod, .Ayin, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Ayin, .Mem, .KafFinal],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 52 ∧ verseTotal .Hebrew v2_55 = 2957 := ⟨rfl, rfl⟩

/-- Numbers 24:15 (Pym 41, 2695). -/
def v2_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Bet, .Ayin, .Resh],
    [.Vav, .Nun, .Alef, .MemFinal],
    [.He, .Gimel, .Bet, .Resh],
    [.Shin, .Tav, .MemFinal],
    [.He, .Ayin, .Yod, .NunFinal]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 41 ∧ verseTotal .Hebrew v2_56 = 2695 := ⟨rfl, rfl⟩

/-- Numbers 24:16 (Pym 48, 2312). -/
def v2_57 : VerseOf .Hebrew := [
    [.Nun, .Alef, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Mem, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Dalet, .Ayin, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Mem, .Het, .Zayin, .He],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Het, .Zayin, .He],
    [.Nun, .Pe, .Lamed],
    [.Vav, .Gimel, .Lamed, .Vav, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 48 ∧ verseTotal .Hebrew v2_57 = 2312 := ⟨rfl, rfl⟩

/-- Numbers 24:17 (Pym 72, 5312). -/
def v2_58 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Alef, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tav, .He],
    [.Alef, .Shin, .Vav, .Resh, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Resh, .Vav, .Bet],
    [.Dalet, .Resh, .KafFinal],
    [.Kaf, .Vav, .Kaf, .Bet],
    [.Mem, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Qof, .MemFinal],
    [.Shin, .Bet, .Tet],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Het, .TsadiFinal],
    [.Pe, .Alef, .Tav, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Qof, .Resh, .Qof, .Resh],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Shin, .Tav]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 72 ∧ verseTotal .Hebrew v2_58 = 5312 := ⟨rfl, rfl⟩

/-- Numbers 24:18 (Pym 41, 2712). -/
def v2_59 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Yod, .Resh, .Shin, .He],
    [.Vav, .He, .Yod, .He],
    [.Yod, .Resh, .Shin, .He],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .He],
    [.Het, .Yod, .Lamed]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 41 ∧ verseTotal .Hebrew v2_59 = 2712 := ⟨rfl, rfl⟩

/-- Numbers 24:19 (Pym 23, 1304). -/
def v2_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .He, .Alef, .Bet, .Yod, .Dalet],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Mem, .Ayin, .Yod, .Resh]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 23 ∧ verseTotal .Hebrew v2_60 = 1304 := ⟨rfl, rfl⟩

/-- Numbers 24:20 (Pym 49, 3740). -/
def v2_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .Vav],
    [.Ayin, .Dalet, .Yod],
    [.Alef, .Bet, .Dalet]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 49 ∧ verseTotal .Hebrew v2_61 = 3740 := ⟨rfl, rfl⟩

/-- Numbers 24:21 (Pym 44, 3260). -/
def v2_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Qof, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Mem, .Vav, .Shin, .Bet, .KafFinal],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Bet, .Samekh, .Lamed, .Ayin],
    [.Qof, .Nun, .KafFinal]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 44 ∧ verseTotal .Hebrew v2_62 = 3260 := ⟨rfl, rfl⟩

/-- Numbers 24:22 (Pym 27, 1911). -/
def v2_63 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Bet, .Ayin, .Resh],
    [.Qof, .Yod, .NunFinal],
    [.Ayin, .Dalet],
    [.Mem, .He],
    [.Alef, .Shin, .Vav, .Resh],
    [.Tav, .Shin, .Bet, .KafFinal]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 27 ∧ verseTotal .Hebrew v2_63 = 1911 := ⟨rfl, rfl⟩

/-- Numbers 24:23 (Pym 28, 1467). -/
def v2_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Vav, .Yod],
    [.Mem, .Yod],
    [.Yod, .Het, .Yod, .He],
    [.Mem, .Shin, .Mem, .Vav],
    [.Alef, .Lamed]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 28 ∧ verseTotal .Hebrew v2_64 = 1467 := ⟨rfl, rfl⟩

/-- Numbers 24:24 (Pym 38, 1865). -/
def v2_65 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Kaf, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Nun, .Vav],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Ayin, .Nun, .Vav],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Dalet, .Yod],
    [.Alef, .Bet, .Dalet]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 38 ∧ verseTotal .Hebrew v2_65 = 1865 := ⟨rfl, rfl⟩

/-- Numbers 24:25 (Pym 35, 1394). -/
def v2_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Mem, .Qof, .Mem, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Lamed, .Qof],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 35 ∧ verseTotal .Hebrew v2_66 = 1394 := ⟨rfl, rfl⟩

/-- Numbers 25:1 (Pym 36, 2420). -/
def v2_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Zayin, .Nun, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Vav, .Tav],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 36 ∧ verseTotal .Hebrew v2_67 = 2420 := ⟨rfl, rfl⟩

/-- Numbers 25:2 (Pym 42, 2104). -/
def v2_68 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef, .NunFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Zayin, .Bet, .Het, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He, .NunFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .NunFinal]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 42 ∧ verseTotal .Hebrew v2_68 = 2104 := ⟨rfl, rfl⟩

/-- Numbers 25:3 (Pym 34, 2053). -/
def v2_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Mem, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 34 ∧ verseTotal .Hebrew v2_69 = 2053 := ⟨rfl, rfl⟩

/-- Numbers 25:4 (Pym 68, 4506). -/
def v2_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Vav, .Qof, .Ayin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Nun, .Gimel, .Dalet],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Yod, .Shin, .Bet],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 68 ∧ verseTotal .Hebrew v2_70 = 4506 := ⟨rfl, rfl⟩

/-- Numbers 25:5 (Pym 46, 3192). -/
def v2_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Shin, .Pe, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Resh, .Gimel, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.He, .Nun, .Tsadi, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Pe, .Ayin, .Vav, .Resh]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 46 ∧ verseTotal .Hebrew v2_71 = 3192 := ⟨rfl, rfl⟩

/-- Numbers 25:6 (Pym 83, 4907). -/
def v2_72 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef],
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Yod, .Tav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Mem, .He],
    [.Bet, .Kaf, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 83 ∧ verseTotal .Hebrew v2_72 = 4907 := ⟨rfl, rfl⟩

/-- Numbers 25:7 (Pym 49, 2273). -/
def v2_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Resh, .Mem, .Het],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 49 ∧ verseTotal .Hebrew v2_73 = 2273 := ⟨rfl, rfl⟩

/-- Numbers 25:8 (Pym 77, 6500). -/
def v2_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Het, .Resh],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Qof, .Bet, .He],
    [.Vav, .Yod, .Dalet, .Qof, .Resh],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Qof, .Bet, .Tav, .He],
    [.Vav, .Tav, .Ayin, .Tsadi, .Resh],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 77 ∧ verseTotal .Hebrew v2_74 = 6500 := ⟨rfl, rfl⟩

/-- Numbers 25:9 (Pym 29, 1677). -/
def v2_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Bet, .Mem, .Gimel, .Pe, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 29 ∧ verseTotal .Hebrew v2_75 = 1677 := ⟨rfl, rfl⟩

/-- Numbers 25:10 (Pym 18, 895). -/
def v2_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 18 ∧ verseTotal .Hebrew v2_76 = 895 := ⟨rfl, rfl⟩

/-- Numbers 25:11 (Pym 84, 6538). -/
def v2_77 : VerseOf .Hebrew := [
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Het, .Mem, .Tav, .Yod],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Qof, .Nun, .Alef, .Vav],
    [.Alef, .Tav],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Qof, .Nun, .Alef, .Tav, .Yod]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 84 ∧ verseTotal .Hebrew v2_77 = 6538 := ⟨rfl, rfl⟩

/-- Numbers 25:12 (Pym 26, 2391). -/
def v2_78 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 26 ∧ verseTotal .Hebrew v2_78 = 2391 := ⟨rfl, rfl⟩

/-- Numbers 25:13 (Pym 60, 4800). -/
def v2_79 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Kaf, .He, .Nun, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .Alef],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 60 ∧ verseTotal .Hebrew v2_79 = 4800 := ⟨rfl, rfl⟩

/-- Numbers 25:14 (Pym 55, 4401). -/
def v2_80 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Yod, .Tav],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Samekh, .Lamed, .Vav, .Alef],
    [.Nun, .Shin, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Lamed, .Shin, .Mem, .Ayin, .Nun, .Yod]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 55 ∧ verseTotal .Hebrew v2_80 = 4401 := ⟨rfl, rfl⟩

/-- Numbers 25:15 (Pym 47, 3464). -/
def v2_81 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.He, .Alef, .Shin, .He],
    [.He, .Mem, .Kaf, .He],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Yod, .Tav],
    [.Kaf, .Zayin, .Bet, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Vav, .Resh],
    [.Resh, .Alef, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Bet, .Mem, .Dalet, .Yod, .NunFinal],
    [.He, .Vav, .Alef]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 47 ∧ verseTotal .Hebrew v2_81 = 3464 := ⟨rfl, rfl⟩

/-- Numbers 25:16 (Pym 18, 895). -/
def v2_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 18 ∧ verseTotal .Hebrew v2_82 = 895 := ⟨rfl, rfl⟩

/-- Numbers 25:17 (Pym 23, 1984). -/
def v2_83 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 23 ∧ verseTotal .Hebrew v2_83 = 1984 := ⟨rfl, rfl⟩

/-- Numbers 25:18 (Pym 84, 4811). -/
def v2_84 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tsadi, .Resh, .Resh, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Kaf, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Kaf, .Lamed, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Zayin, .Bet, .Yod],
    [.Bet, .Tav],
    [.Nun, .Shin, .Yod, .Alef],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Alef, .Het, .Tav, .MemFinal],
    [.He, .Mem, .Kaf, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Pe, .Ayin, .Vav, .Resh]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 84 ∧ verseTotal .Hebrew v2_84 = 4811 := ⟨rfl, rfl⟩

/-- Numbers 25:19 (Pym 13, 383). -/
def v2_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Gimel, .Pe, .He]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 13 ∧ verseTotal .Hebrew v2_85 = 383 := ⟨rfl, rfl⟩

/-- Numbers 26:1 (Pym 36, 1663). -/
def v2_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 36 ∧ verseTotal .Hebrew v2_86 = 1663 := ⟨rfl, rfl⟩

/-- Numbers 26:2 (Pym 59, 5226). -/
def v2_87 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 59 ∧ verseTotal .Hebrew v2_87 = 5226 := ⟨rfl, rfl⟩

/-- Numbers 26:3 (Pym 44, 2984). -/
def v2_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 44 ∧ verseTotal .Hebrew v2_88 = 2984 := ⟨rfl, rfl⟩

/-- Numbers 26:4 (Pym 56, 4088). -/
def v2_89 : VerseOf .Hebrew := [
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 56 ∧ verseTotal .Hebrew v2_89 = 4088 := ⟨rfl, rfl⟩

/-- Numbers 26:5 (Pym 51, 3455). -/
def v2_90 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Nun, .Kaf, .Yod],
    [.Lamed, .Pe, .Lamed, .Vav, .Alef],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Pe, .Lamed, .Alef, .Yod]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 51 ∧ verseTotal .Hebrew v2_90 = 3455 := ⟨rfl, rfl⟩

/-- Numbers 26:6 (Pym 32, 2978). -/
def v2_91 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Tsadi, .Resh, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Tsadi, .Resh, .Vav, .Nun, .Yod],
    [.Lamed, .Kaf, .Resh, .Mem, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Kaf, .Resh, .Mem, .Yod]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 32 ∧ verseTotal .Hebrew v2_91 = 2978 := ⟨rfl, rfl⟩

/-- Numbers 26:7 (Pym 54, 4000). -/
def v2_92 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 54 ∧ verseTotal .Hebrew v2_92 = 4000 := ⟨rfl, rfl⟩

/-- Numbers 26:8 (Pym 13, 229). -/
def v2_93 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Pe, .Lamed, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Alef, .Bet]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 13 ∧ verseTotal .Hebrew v2_93 = 229 := ⟨rfl, rfl⟩

/-- Numbers 26:9 (Pym 81, 4940). -/
def v2_94 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Nun, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Dalet, .Tav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.He, .Vav, .Alef],
    [.Dalet, .Tav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Qof, .Resh, .Vav, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Ayin, .Dalet, .Tav],
    [.Qof, .Resh, .Het],
    [.Bet, .He, .Tsadi, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 81 ∧ verseTotal .Hebrew v2_94 = 4940 := ⟨rfl, rfl⟩

/-- Numbers 26:10 (Pym 67, 6025). -/
def v2_95 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Tav, .Het],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Pe, .Yod, .He],
    [.Vav, .Tav, .Bet, .Lamed, .Ayin],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Het],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Ayin, .Dalet, .He],
    [.Bet, .Alef, .Kaf, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Nun, .Samekh]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 67 ∧ verseTotal .Hebrew v2_95 = 6025 := ⟨rfl, rfl⟩

/-- Numbers 26:11 (Pym 12, 853). -/
def v2_96 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Lamed, .Alef],
    [.Mem, .Tav, .Vav]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 12 ∧ verseTotal .Hebrew v2_96 = 853 := ⟨rfl, rfl⟩

/-- Numbers 26:12 (Pym 65, 4699). -/
def v2_97 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Nun, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Nun, .Mem, .Vav, .Alef, .Lamed, .Yod],
    [.Lamed, .Yod, .Mem, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Lamed, .Yod, .Kaf, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Kaf, .Yod, .Nun, .Yod]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 65 ∧ verseTotal .Hebrew v2_97 = 4699 := ⟨rfl, rfl⟩

/-- Numbers 26:13 (Pym 30, 2850). -/
def v2_98 : VerseOf .Hebrew := [
    [.Lamed, .Zayin, .Resh, .Het],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Zayin, .Resh, .Het, .Yod],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Alef, .Vav, .Lamed, .Yod]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 30 ∧ verseTotal .Hebrew v2_98 = 2850 := ⟨rfl, rfl⟩

/-- Numbers 26:14 (Pym 33, 2973). -/
def v2_99 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Mem, .Ayin, .Nun, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 33 ∧ verseTotal .Hebrew v2_99 = 2973 := ⟨rfl, rfl⟩

/-- Numbers 26:15 (Pym 56, 4792). -/
def v2_100 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Tsadi, .Pe, .Vav, .Nun, .Yod],
    [.Lamed, .Het, .Gimel, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Gimel, .Yod],
    [.Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Vav, .Nun, .Yod]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 56 ∧ verseTotal .Hebrew v2_100 = 4792 := ⟨rfl, rfl⟩

/-- Numbers 26:16 (Pym 28, 2422). -/
def v2_101 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Zayin, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Zayin, .Nun, .Yod],
    [.Lamed, .Ayin, .Resh, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Ayin, .Resh, .Yod]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 28 ∧ verseTotal .Hebrew v2_101 = 2422 := ⟨rfl, rfl⟩

/-- Numbers 26:17 (Pym 33, 2642). -/
def v2_102 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Resh, .Vav, .Dalet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Resh, .Vav, .Dalet, .Yod],
    [.Lamed, .Alef, .Resh, .Alef, .Lamed, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Resh, .Alef, .Lamed, .Yod]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 33 ∧ verseTotal .Hebrew v2_102 = 2642 := ⟨rfl, rfl⟩

/-- Numbers 26:18 (Pym 37, 2437). -/
def v2_103 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 37 ∧ verseTotal .Hebrew v2_103 = 2437 := ⟨rfl, rfl⟩

/-- Numbers 26:19 (Pym 34, 1797). -/
def v2_104 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Resh],
    [.Vav, .Alef, .Vav, .Nun, .NunFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Ayin, .Resh],
    [.Vav, .Alef, .Vav, .Nun, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 34 ∧ verseTotal .Hebrew v2_104 = 1797 := ⟨rfl, rfl⟩

/-- Numbers 26:20 (Pym 62, 5531). -/
def v2_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Shin, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Lamed, .Nun, .Yod],
    [.Lamed, .Pe, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Pe, .Resh, .Tsadi, .Yod],
    [.Lamed, .Zayin, .Resh, .Het],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Zayin, .Resh, .Het, .Yod]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 62 ∧ verseTotal .Hebrew v2_105 = 5531 := ⟨rfl, rfl⟩

/-- Numbers 26:21 (Pym 43, 3079). -/
def v2_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.Lamed, .Het, .Tsadi, .Resh, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Tsadi, .Resh, .Nun, .Yod],
    [.Lamed, .Het, .Mem, .Vav, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Mem, .Vav, .Lamed, .Yod]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 43 ∧ verseTotal .Hebrew v2_106 = 3079 := ⟨rfl, rfl⟩

/-- Numbers 26:22 (Pym 40, 3108). -/
def v2_107 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Shin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 40 ∧ verseTotal .Hebrew v2_107 = 3108 := ⟨rfl, rfl⟩

/-- Numbers 26:23 (Pym 44, 4745). -/
def v2_108 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Tav, .Vav, .Lamed, .Ayin],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Tav, .Vav, .Lamed, .Ayin, .Yod],
    [.Lamed, .Pe, .Vav, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Pe, .Vav, .Nun, .Yod]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 44 ∧ verseTotal .Hebrew v2_108 = 4745 := ⟨rfl, rfl⟩

/-- Numbers 26:24 (Pym 32, 3562). -/
def v2_109 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Shin, .Vav, .Bet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Shin, .Vav, .Bet, .Yod],
    [.Lamed, .Shin, .Mem, .Resh, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Mem, .Resh, .Nun, .Yod]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 32 ∧ verseTotal .Hebrew v2_109 = 3562 := ⟨rfl, rfl⟩

/-- Numbers 26:25 (Pym 41, 4091). -/
def v2_110 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 41 ∧ verseTotal .Hebrew v2_110 = 4091 := ⟨rfl, rfl⟩

/-- Numbers 26:26 (Pym 62, 4528). -/
def v2_111 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Samekh, .Resh, .Dalet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Samekh, .Resh, .Dalet, .Yod],
    [.Lamed, .Alef, .Lamed, .Vav, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Lamed, .Nun, .Yod],
    [.Lamed, .Yod, .Het, .Lamed, .Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Het, .Lamed, .Alef, .Lamed, .Yod]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 62 ∧ verseTotal .Hebrew v2_111 = 4528 := ⟨rfl, rfl⟩

/-- Numbers 26:27 (Pym 37, 2805). -/
def v2_112 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Zayin, .Bet, .Vav, .Lamed, .Nun, .Yod],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 37 ∧ verseTotal .Hebrew v2_112 = 2805 := ⟨rfl, rfl⟩

/-- Numbers 26:28 (Pym 24, 1848). -/
def v2_113 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 24 ∧ verseTotal .Hebrew v2_113 = 1848 := ⟨rfl, rfl⟩

/-- Numbers 26:29 (Pym 55, 3796). -/
def v2_114 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Mem, .Kaf, .Yod, .Resh],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Kaf, .Yod, .Resh, .Yod],
    [.Vav, .Mem, .Kaf, .Yod, .Resh],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 55 ∧ verseTotal .Hebrew v2_114 = 3796 := ⟨rfl, rfl⟩

/-- Numbers 26:30 (Pym 41, 2773). -/
def v2_115 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Yod, .Ayin, .Zayin, .Resh],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Yod, .Ayin, .Zayin, .Resh, .Yod],
    [.Lamed, .Het, .Lamed, .Qof],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Lamed, .Qof, .Yod]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 41 ∧ verseTotal .Hebrew v2_115 = 2773 := ⟨rfl, rfl⟩

/-- Numbers 26:31 (Pym 33, 3492). -/
def v2_116 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh, .Yod, .Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Shin, .Resh, .Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Kaf, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Kaf, .Mem, .Yod]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 33 ∧ verseTotal .Hebrew v2_116 = 3492 := ⟨rfl, rfl⟩

/-- Numbers 26:32 (Pym 32, 3122). -/
def v2_117 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Yod, .Dalet, .Ayin],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .Dalet, .Ayin, .Yod],
    [.Vav, .Het, .Pe, .Resh],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Pe, .Resh, .Yod]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 32 ∧ verseTotal .Hebrew v2_117 = 3122 := ⟨rfl, rfl⟩

/-- Numbers 26:33 (Pym 63, 3349). -/
def v2_118 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Pe, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Shin, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Mem, .Het, .Lamed, .He],
    [.Vav, .Nun, .Ayin, .He],
    [.Het, .Gimel, .Lamed, .He],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Tav, .Resh, .Tsadi, .He]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 63 ∧ verseTotal .Hebrew v2_118 = 3349 := ⟨rfl, rfl⟩

/-- Numbers 26:34 (Pym 40, 3244). -/
def v2_119 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 40 ∧ verseTotal .Hebrew v2_119 = 3244 := ⟨rfl, rfl⟩

/-- Numbers 26:35 (Pym 63, 6788). -/
def v2_120 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Shin, .Vav, .Tav, .Lamed, .Het],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Tav, .Lamed, .Het, .Yod],
    [.Lamed, .Bet, .Kaf, .Resh],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Bet, .Kaf, .Resh, .Yod],
    [.Lamed, .Tav, .Het, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Tav, .Het, .Nun, .Yod]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 63 ∧ verseTotal .Hebrew v2_120 = 6788 := ⟨rfl, rfl⟩

/-- Numbers 26:36 (Pym 26, 2361). -/
def v2_121 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Vav, .Tav, .Lamed, .Het],
    [.Lamed, .Ayin, .Resh, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Ayin, .Resh, .Nun, .Yod]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 26 ∧ verseTotal .Hebrew v2_121 = 2361 := ⟨rfl, rfl⟩

/-- Numbers 26:37 (Pym 61, 4676). -/
def v2_122 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 61 ∧ verseTotal .Hebrew v2_122 = 4676 := ⟨rfl, rfl⟩

/-- Numbers 26:38 (Pym 63, 5119). -/
def v2_123 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Ayin],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Bet, .Lamed, .Ayin, .Yod],
    [.Lamed, .Alef, .Shin, .Bet, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Shin, .Bet, .Lamed, .Yod],
    [.Lamed, .Alef, .Het, .Yod, .Resh, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Het, .Yod, .Resh, .Mem, .Yod]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 63 ∧ verseTotal .Hebrew v2_123 = 5119 := ⟨rfl, rfl⟩

/-- Numbers 26:39 (Pym 33, 2946). -/
def v2_124 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Pe, .Vav, .Pe, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Vav, .Pe, .Mem, .Yod],
    [.Lamed, .Het, .Vav, .Pe, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Vav, .Pe, .Mem, .Yod]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 33 ∧ verseTotal .Hebrew v2_124 = 2946 := ⟨rfl, rfl⟩

/-- Numbers 26:40 (Pym 44, 2913). -/
def v2_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Ayin],
    [.Alef, .Resh, .Dalet],
    [.Vav, .Nun, .Ayin, .Mem, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Resh, .Dalet, .Yod],
    [.Lamed, .Nun, .Ayin, .Mem, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Nun, .Ayin, .Mem, .Yod]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 44 ∧ verseTotal .Hebrew v2_125 = 2913 := ⟨rfl, rfl⟩

/-- Numbers 26:41 (Pym 46, 3239). -/
def v2_126 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 46 ∧ verseTotal .Hebrew v2_126 = 3239 := ⟨rfl, rfl⟩

/-- Numbers 26:42 (Pym 48, 4447). -/
def v2_127 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Shin, .Vav, .Het, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Vav, .Het, .Mem, .Yod],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Dalet, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 48 ∧ verseTotal .Hebrew v2_127 = 4447 := ⟨rfl, rfl⟩

/-- Numbers 26:43 (Pym 42, 3287). -/
def v2_128 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Vav, .Het, .Mem, .Yod],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 42 ∧ verseTotal .Hebrew v2_128 = 3287 := ⟨rfl, rfl⟩

/-- Numbers 26:44 (Pym 60, 5491). -/
def v2_129 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Yod, .Mem, .Nun, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Mem, .Nun, .He],
    [.Lamed, .Yod, .Shin, .Vav, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Shin, .Vav, .Yod],
    [.Lamed, .Bet, .Resh, .Yod, .Ayin, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Bet, .Resh, .Yod, .Ayin, .Yod]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 60 ∧ verseTotal .Hebrew v2_129 = 5491 := ⟨rfl, rfl⟩

/-- Numbers 26:45 (Pym 43, 2807). -/
def v2_130 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Resh, .Yod, .Ayin, .He],
    [.Lamed, .Het, .Bet, .Resh],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Bet, .Resh, .Yod],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .Alef, .Lamed, .Yod]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 43 ∧ verseTotal .Hebrew v2_130 = 2807 := ⟨rfl, rfl⟩

/-- Numbers 26:46 (Pym 11, 1757). -/
def v2_131 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Resh, .Het]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 11 ∧ verseTotal .Hebrew v2_131 = 1757 := ⟨rfl, rfl⟩

/-- Numbers 26:47 (Pym 43, 3572). -/
def v2_132 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 43 ∧ verseTotal .Hebrew v2_132 = 3572 := ⟨rfl, rfl⟩

/-- Numbers 26:48 (Pym 48, 3682). -/
def v2_133 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Yod, .Het, .Tsadi, .Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Het, .Tsadi, .Alef, .Lamed, .Yod],
    [.Lamed, .Gimel, .Vav, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Gimel, .Vav, .Nun, .Yod]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 48 ∧ verseTotal .Hebrew v2_133 = 3682 := ⟨rfl, rfl⟩

/-- Numbers 26:49 (Pym 28, 3086). -/
def v2_134 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Tsadi, .Resh],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Yod, .Tsadi, .Resh, .Yod],
    [.Lamed, .Shin, .Lamed, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Lamed, .Mem, .Yod]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 28 ∧ verseTotal .Hebrew v2_134 = 3086 := ⟨rfl, rfl⟩

/-- Numbers 26:50 (Pym 50, 4096). -/
def v2_135 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 50 ∧ verseTotal .Hebrew v2_135 = 4096 := ⟨rfl, rfl⟩

/-- Numbers 26:51 (Pym 42, 3619). -/
def v2_136 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 42 ∧ verseTotal .Hebrew v2_136 = 3619 := ⟨rfl, rfl⟩

/-- Numbers 26:52 (Pym 18, 895). -/
def v2_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 18 ∧ verseTotal .Hebrew v2_137 = 895 := ⟨rfl, rfl⟩

/-- Numbers 26:53 (Pym 26, 2123). -/
def v2_138 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Lamed, .He],
    [.Tav, .Het, .Lamed, .Qof],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 26 ∧ verseTotal .Hebrew v2_138 = 2123 := ⟨rfl, rfl⟩

/-- Numbers 26:54 (Pym 46, 4096). -/
def v2_139 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Bet],
    [.Tav, .Resh, .Bet, .He],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Vav, .Lamed, .Mem, .Ayin, .Tet],
    [.Tav, .Mem, .Ayin, .Yod, .Tet],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Yod],
    [.Pe, .Qof, .Dalet, .Yod, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 46 ∧ verseTotal .Hebrew v2_139 = 4096 := ⟨rfl, rfl⟩

/-- Numbers 26:55 (Pym 35, 2885). -/
def v2_140 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Yod, .Het, .Lamed, .Qof],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Tav],
    [.Mem, .Tet, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Yod, .Nun, .Het, .Lamed, .Vav]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 35 ∧ verseTotal .Hebrew v2_140 = 2885 := ⟨rfl, rfl⟩

/-- Numbers 26:56 (Pym 27, 1879). -/
def v2_141 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Tav, .Het, .Lamed, .Qof],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Resh, .Bet],
    [.Lamed, .Mem, .Ayin, .Tet]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 27 ∧ verseTotal .Hebrew v2_141 = 1879 := ⟨rfl, rfl⟩

/-- Numbers 26:57 (Pym 66, 6822). -/
def v2_142 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Lamed, .Qof, .He, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Lamed, .Mem, .Resh, .Resh, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Resh, .Resh, .Yod]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 66 ∧ verseTotal .Hebrew v2_142 = 6822 := ⟨rfl, rfl⟩

/-- Numbers 26:58 (Pym 76, 7506). -/
def v2_143 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Lamed, .Vav, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Het, .Bet, .Resh, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Het, .Lamed, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Vav, .Shin, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .Resh, .Het, .Yod],
    [.Vav, .Qof, .He, .Tav],
    [.He, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Resh, .MemFinal]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 76 ∧ verseTotal .Hebrew v2_143 = 7506 := ⟨rfl, rfl⟩

/-- Numbers 26:59 (Pym 72, 6676). -/
def v2_144 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Yod, .Vav, .Kaf, .Bet, .Dalet],
    [.Bet, .Tav],
    [.Lamed, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav, .He],
    [.Lamed, .Lamed, .Vav, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Ayin, .Mem, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Tav, .MemFinal]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 72 ∧ verseTotal .Hebrew v2_144 = 6676 := ⟨rfl, rfl⟩

/-- Numbers 26:60 (Pym 39, 2998). -/
def v2_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 39 ∧ verseTotal .Hebrew v2_145 = 2998 := ⟨rfl, rfl⟩

/-- Numbers 26:61 (Pym 34, 1611). -/
def v2_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Bet, .He, .Qof, .Resh, .Yod, .Bet, .MemFinal],
    [.Alef, .Shin],
    [.Zayin, .Resh, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 34 ∧ verseTotal .Hebrew v2_146 = 1611 := ⟨rfl, rfl⟩

/-- Numbers 26:62 (Pym 88, 5927). -/
def v2_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Bet, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 88 ∧ verseTotal .Hebrew v2_147 = 5927 := ⟨rfl, rfl⟩

/-- Numbers 26:63 (Pym 57, 3981). -/
def v2_148 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 57 ∧ verseTotal .Hebrew v2_148 = 3981 := ⟨rfl, rfl⟩

/-- Numbers 26:64 (Pym 57, 3406). -/
def v2_149 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 57 ∧ verseTotal .Hebrew v2_149 = 3406 := ⟨rfl, rfl⟩

/-- Numbers 26:65 (Pym 61, 3486). -/
def v2_150 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Vav, .Tav],
    [.Yod, .Mem, .Tav, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh],
    [.Mem, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 61 ∧ verseTotal .Hebrew v2_150 = 3486 := ⟨rfl, rfl⟩

/-- Numbers 27:1 (Pym 90, 6480). -/
def v2_151 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Bet, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Pe, .Resh],
    [.Bet, .NunFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Mem, .Het, .Lamed, .He],
    [.Nun, .Ayin, .He],
    [.Vav, .Het, .Gimel, .Lamed, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Tav, .Resh, .Tsadi, .He]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 90 ∧ verseTotal .Hebrew v2_151 = 6480 := ⟨rfl, rfl⟩

/-- Numbers 27:2 (Pym 60, 3291). -/
def v2_152 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Nun, .Shin, .Yod, .Alef, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 60 ∧ verseTotal .Hebrew v2_152 = 3291 := ⟨rfl, rfl⟩

/-- Numbers 27:3 (Pym 70, 3125). -/
def v2_153 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Mem, .Tav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Dalet, .He],
    [.He, .Nun, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet, .Tav],
    [.Qof, .Resh, .Het],
    [.Kaf, .Yod],
    [.Bet, .Het, .Tet, .Alef, .Vav],
    [.Mem, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 70 ∧ verseTotal .Hebrew v2_153 = 3125 := ⟨rfl, rfl⟩

/-- Numbers 27:4 (Pym 55, 3324). -/
def v2_154 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .Gimel, .Resh, .Ayin],
    [.Shin, .MemFinal],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .NunFinal],
    [.Tav, .Nun, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Het, .Zayin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 55 ∧ verseTotal .Hebrew v2_154 = 3324 := ⟨rfl, rfl⟩

/-- Numbers 27:5 (Pym 23, 1739). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 23 ∧ verseTotal .Hebrew v2_155 = 1739 := ⟨rfl, rfl⟩

/-- Numbers 27:6 (Pym 18, 930). -/
def v2_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 18 ∧ verseTotal .Hebrew v2_156 = 930 := ⟨rfl, rfl⟩

/-- Numbers 27:7 (Pym 64, 5510). -/
def v2_157 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Het, .Zayin, .Tav],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Alef, .Bet, .Yod, .He, .NunFinal],
    [.Lamed, .He, .NunFinal]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 64 ∧ verseTotal .Hebrew v2_157 = 5510 := ⟨rfl, rfl⟩

/-- Numbers 27:8 (Pym 54, 4525). -/
def v2_158 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Bet, .NunFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Bet, .Tav, .Vav]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 54 ∧ verseTotal .Hebrew v2_158 = 4525 := ⟨rfl, rfl⟩

/-- Numbers 27:9 (Pym 27, 2392). -/
def v2_159 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .Tav],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Alef, .Het, .Yod, .Vav]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 27 ∧ verseTotal .Hebrew v2_159 = 2392 := ⟨rfl, rfl⟩

/-- Numbers 27:10 (Pym 32, 2062). -/
def v2_160 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Alef, .Het, .Yod],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 32 ∧ verseTotal .Hebrew v2_160 = 2062 := ⟨rfl, rfl⟩

/-- Numbers 27:11 (Pym 92, 8114). -/
def v2_161 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Shin, .Alef, .Resh, .Vav],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Vav, .Yod, .Resh, .Shin],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Het, .Qof, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 92 ∧ verseTotal .Hebrew v2_161 = 8114 := ⟨rfl, rfl⟩

/-- Numbers 27:12 (Pym 56, 4247). -/
def v2_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 56 ∧ verseTotal .Hebrew v2_162 = 4247 := ⟨rfl, rfl⟩

/-- Numbers 27:13 (Pym 42, 3252). -/
def v2_163 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Alef, .Samekh, .PeFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 42 ∧ verseTotal .Hebrew v2_163 = 3252 := ⟨rfl, rfl⟩

/-- Numbers 27:14 (Pym 65, 4780). -/
def v2_164 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Mem, .Resh, .Yod, .Tav, .MemFinal],
    [.Pe, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal],
    [.Bet, .Mem, .Resh, .Yod, .Bet, .Tav],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .He, .Qof, .Dalet, .Yod, .Shin, .Nun, .Yod],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.He, .MemFinal],
    [.Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 65 ∧ verseTotal .Hebrew v2_164 = 4780 := ⟨rfl, rfl⟩

/-- Numbers 27:15 (Pym 18, 895). -/
def v2_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 18 ∧ verseTotal .Hebrew v2_165 = 895 := ⟨rfl, rfl⟩

/-- Numbers 27:16 (Pym 32, 1962). -/
def v2_166 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Resh, .Vav, .Het, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 32 ∧ verseTotal .Hebrew v2_166 = 1962 := ⟨rfl, rfl⟩

/-- Numbers 27:17 (Pym 74, 4816). -/
def v2_167 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 74 ∧ verseTotal .Hebrew v2_167 = 4816 := ⟨rfl, rfl⟩

/-- Numbers 27:18 (Pym 55, 3878). -/
def v2_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Resh, .Vav, .Het],
    [.Bet, .Vav],
    [.Vav, .Samekh, .Mem, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 55 ∧ verseTotal .Hebrew v2_168 = 3878 := ⟨rfl, rfl⟩

/-- Numbers 27:19 (Pym 49, 2939). -/
def v2_169 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Dalet, .Tav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Tsadi, .Vav, .Yod, .Tav, .He],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 49 ∧ verseTotal .Hebrew v2_169 = 2939 := ⟨rfl, rfl⟩

/-- Numbers 27:20 (Pym 36, 2795). -/
def v2_170 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Mem, .He, .Vav, .Dalet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 36 ∧ verseTotal .Hebrew v2_170 = 2795 := ⟨rfl, rfl⟩

/-- Numbers 27:21 (Pym 86, 3692). -/
def v2_171 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Shin, .Alef, .Lamed],
    [.Lamed, .Vav],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.He, .Alef, .Vav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .Vav],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Yod, .Vav],
    [.Yod, .Bet, .Alef, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 86 ∧ verseTotal .Hebrew v2_171 = 3692 := ⟨rfl, rfl⟩

/-- Numbers 27:22 (Pym 63, 3711). -/
def v2_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 63 ∧ verseTotal .Hebrew v2_172 = 3711 := ⟨rfl, rfl⟩

/-- Numbers 27:23 (Pym 38, 1920). -/
def v2_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav, .He, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 38 ∧ verseTotal .Hebrew v2_173 = 1920 := ⟨rfl, rfl⟩

/-- Numbers 28:1 (Pym 18, 895). -/
def v2_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 18 ∧ verseTotal .Hebrew v2_174 = 895 := ⟨rfl, rfl⟩

/-- Numbers 28:2 (Pym 63, 4780). -/
def v2_175 : VerseOf .Hebrew := [
    [.Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Yod],
    [.Lamed, .Het, .Mem, .Yod],
    [.Lamed, .Alef, .Shin, .Yod],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Yod],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Vav]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 63 ∧ verseTotal .Hebrew v2_175 = 4780 := ⟨rfl, rfl⟩

/-- Numbers 28:3 (Pym 59, 4684). -/
def v2_176 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Zayin, .He],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 59 ∧ verseTotal .Hebrew v2_176 = 4684 := ⟨rfl, rfl⟩

/-- Numbers 28:4 (Pym 41, 4083). -/
def v2_177 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 41 ∧ verseTotal .Hebrew v2_177 = 4083 := ⟨rfl, rfl⟩

/-- Numbers 28:5 (Pym 42, 3767). -/
def v2_178 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Resh, .Yod, .Tav],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Samekh, .Lamed, .Tav],
    [.Lamed, .Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Kaf, .Tav, .Yod, .Tav],
    [.Resh, .Bet, .Yod, .Ayin, .Tav],
    [.He, .He, .Yod, .NunFinal]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 42 ∧ verseTotal .Hebrew v2_178 = 3767 := ⟨rfl, rfl⟩

/-- Numbers 28:6 (Pym 35, 2367). -/
def v2_179 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.He, .Ayin, .Shin, .Yod, .He],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 35 ∧ verseTotal .Hebrew v2_179 = 2367 := ⟨rfl, rfl⟩

/-- Numbers 28:7 (Pym 40, 2461). -/
def v2_180 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Kaf, .Vav],
    [.Resh, .Bet, .Yod, .Ayin, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Bet, .Qof, .Dalet, .Shin],
    [.He, .Samekh, .KafFinal],
    [.Nun, .Samekh, .KafFinal],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 40 ∧ verseTotal .Hebrew v2_180 = 2461 := ⟨rfl, rfl⟩

/-- Numbers 28:8 (Pym 58, 4681). -/
def v2_181 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Mem, .Nun, .Het, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Kaf, .Nun, .Samekh, .Kaf, .Vav],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 58 ∧ verseTotal .Hebrew v2_181 = 4681 := ⟨rfl, rfl⟩

/-- Numbers 28:9 (Pym 59, 4686). -/
def v2_182 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Vav]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 59 ∧ verseTotal .Hebrew v2_182 = 4686 := ⟨rfl, rfl⟩

/-- Numbers 28:10 (Pym 26, 3112). -/
def v2_183 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Tav],
    [.Shin, .Bet, .Tav],
    [.Bet, .Shin, .Bet, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Nun, .Samekh, .Kaf, .He]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 26 ∧ verseTotal .Hebrew v2_183 = 3112 := ⟨rfl, rfl⟩

/-- Numbers 28:11 (Pym 67, 4630). -/
def v2_184 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Alef, .Shin, .Yod],
    [.Het, .Dalet, .Shin, .Yod, .Kaf, .MemFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 67 ∧ verseTotal .Hebrew v2_184 = 4630 := ⟨rfl, rfl⟩

/-- Numbers 28:12 (Pym 68, 4880). -/
def v2_185 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Pe, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 68 ∧ verseTotal .Hebrew v2_185 = 4880 := ⟨rfl, rfl⟩

/-- Numbers 28:13 (Pym 52, 3441). -/
def v2_186 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh, .NunFinal],
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Samekh, .Lamed, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Ayin, .Lamed, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 52 ∧ verseTotal .Hebrew v2_186 = 3441 := ⟨rfl, rfl⟩

/-- Numbers 28:14 (Pym 75, 5328). -/
def v2_187 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Het, .Tsadi, .Yod],
    [.He, .He, .Yod, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Pe, .Resh],
    [.Vav, .Shin, .Lamed, .Yod, .Shin, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Vav, .Resh, .Bet, .Yod, .Ayin, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.Yod, .Yod, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Lamed, .Tav],
    [.Het, .Dalet, .Shin],
    [.Bet, .Het, .Dalet, .Shin, .Vav],
    [.Lamed, .Het, .Dalet, .Shin, .Yod],
    [.He, .Shin, .Nun, .He]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 75 ∧ verseTotal .Hebrew v2_187 = 5328 := ⟨rfl, rfl⟩

/-- Numbers 28:15 (Pym 41, 2816). -/
def v2_188 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Ayin, .Shin, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .Vav]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 41 ∧ verseTotal .Hebrew v2_188 = 2816 := ⟨rfl, rfl⟩

/-- Numbers 28:16 (Pym 35, 2334). -/
def v2_189 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 35 ∧ verseTotal .Hebrew v2_189 = 2334 := ⟨rfl, rfl⟩

/-- Numbers 28:17 (Pym 37, 2826). -/
def v2_190 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He],
    [.Het, .Gimel],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 37 ∧ verseTotal .Hebrew v2_190 = 2826 := ⟨rfl, rfl⟩

/-- Numbers 28:18 (Pym 34, 2794). -/
def v2_191 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 34 ∧ verseTotal .Hebrew v2_191 = 2794 := ⟨rfl, rfl⟩

/-- Numbers 28:19 (Pym 67, 4197). -/
def v2_192 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .He],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 67 ∧ verseTotal .Hebrew v2_192 = 4197 := ⟨rfl, rfl⟩

/-- Numbers 28:20 (Pym 49, 4997). -/
def v2_193 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh],
    [.Vav, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 49 ∧ verseTotal .Hebrew v2_193 = 4997 := ⟨rfl, rfl⟩

/-- Numbers 28:21 (Pym 33, 3576). -/
def v2_194 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Bet, .Ayin, .Tav],
    [.He, .Kaf, .Bet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 33 ∧ verseTotal .Hebrew v2_194 = 3576 := ⟨rfl, rfl⟩

/-- Numbers 28:22 (Pym 21, 1517). -/
def v2_195 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 21 ∧ verseTotal .Hebrew v2_195 = 1517 := ⟨rfl, rfl⟩

/-- Numbers 28:23 (Pym 32, 3586). -/
def v2_196 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 32 ∧ verseTotal .Hebrew v2_196 = 3586 := ⟨rfl, rfl⟩

/-- Numbers 28:24 (Pym 58, 4116). -/
def v2_197 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Lamed, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Ayin, .Shin, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .Vav]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 58 ∧ verseTotal .Hebrew v2_197 = 4116 := ⟨rfl, rfl⟩

/-- Numbers 28:25 (Pym 42, 2755). -/
def v2_198 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 42 ∧ verseTotal .Hebrew v2_198 = 2755 := ⟨rfl, rfl⟩

/-- Numbers 28:26 (Pym 72, 4340). -/
def v2_199 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .He, .Qof, .Resh, .Yod, .Bet, .Kaf, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Bet, .Ayin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 72 ∧ verseTotal .Hebrew v2_199 = 4340 := ⟨rfl, rfl⟩

/-- Numbers 28:27 (Pym 59, 3558). -/
def v2_200 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Shin, .Bet, .Ayin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 59 ∧ verseTotal .Hebrew v2_200 = 3558 := ⟨rfl, rfl⟩

/-- Numbers 28:28 (Pym 52, 4251). -/
def v2_201 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 52 ∧ verseTotal .Hebrew v2_201 = 4251 := ⟨rfl, rfl⟩

/-- Numbers 28:29 (Pym 29, 2801). -/
def v2_202 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Bet, .Ayin, .Tav],
    [.He, .Kaf, .Bet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 29 ∧ verseTotal .Hebrew v2_202 = 2801 := ⟨rfl, rfl⟩

/-- Numbers 28:30 (Pym 20, 1220). -/
def v2_203 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 20 ∧ verseTotal .Hebrew v2_203 = 1220 := ⟨rfl, rfl⟩

/-- Numbers 28:31 (Pym 41, 3163). -/
def v2_204 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .Tav, .Vav],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 41 ∧ verseTotal .Hebrew v2_204 = 3163 := ⟨rfl, rfl⟩

/-- Numbers 29:1 (Pym 65, 4225). -/
def v2_205 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 65 ∧ verseTotal .Hebrew v2_205 = 4225 := ⟨rfl, rfl⟩

/-- Numbers 29:2 (Pym 58, 3708). -/
def v2_206 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 58 ∧ verseTotal .Hebrew v2_206 = 3708 := ⟨rfl, rfl⟩

/-- Numbers 29:3 (Pym 44, 4215). -/
def v2_207 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 44 ∧ verseTotal .Hebrew v2_207 = 4215 := ⟨rfl, rfl⟩

/-- Numbers 29:4 (Pym 28, 2194). -/
def v2_208 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Bet, .Ayin, .Tav],
    [.He, .Kaf, .Bet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 28 ∧ verseTotal .Hebrew v2_208 = 2194 := ⟨rfl, rfl⟩

/-- Numbers 29:5 (Pym 25, 1644). -/
def v2_209 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 25 ∧ verseTotal .Hebrew v2_209 = 1644 := ⟨rfl, rfl⟩

/-- Numbers 29:6 (Pym 61, 4242). -/
def v2_210 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Het, .Dalet, .Shin],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 61 ∧ verseTotal .Hebrew v2_210 = 4242 := ⟨rfl, rfl⟩

/-- Numbers 29:7 (Pym 61, 5035). -/
def v2_211 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.He, .Zayin, .He],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Nun, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 61 ∧ verseTotal .Hebrew v2_211 = 5035 := ⟨rfl, rfl⟩

/-- Numbers 29:8 (Pym 65, 3726). -/
def v2_212 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 65 ∧ verseTotal .Hebrew v2_212 = 3726 := ⟨rfl, rfl⟩

/-- Numbers 29:9 (Pym 48, 4233). -/
def v2_213 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 48 ∧ verseTotal .Hebrew v2_213 = 4233 := ⟨rfl, rfl⟩

/-- Numbers 29:10 (Pym 29, 2801). -/
def v2_214 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Bet, .Ayin, .Tav],
    [.He, .Kaf, .Bet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 29 ∧ verseTotal .Hebrew v2_214 = 2801 := ⟨rfl, rfl⟩

/-- Numbers 29:11 (Pym 51, 3652). -/
def v2_215 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 51 ∧ verseTotal .Hebrew v2_215 = 3652 := ⟨rfl, rfl⟩

/-- Numbers 29:12 (Pym 73, 5416). -/
def v2_216 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .Het, .Gimel, .Tav, .MemFinal],
    [.Het, .Gimel],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 73 ∧ verseTotal .Hebrew v2_216 = 5416 := ⟨rfl, rfl⟩

/-- Numbers 29:13 (Pym 78, 6092). -/
def v2_217 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Qof, .Resh],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 78 ∧ verseTotal .Hebrew v2_217 = 6092 := ⟨rfl, rfl⟩

/-- Numbers 29:14 (Pym 73, 6292). -/
def v2_218 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Nun, .Yod],
    [.He, .Alef, .Yod, .Lamed, .MemFinal]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 73 ∧ verseTotal .Hebrew v2_218 = 6292 := ⟨rfl, rfl⟩

/-- Numbers 29:15 (Pym 33, 2878). -/
def v2_219 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 33 ∧ verseTotal .Hebrew v2_219 = 2878 := ⟨rfl, rfl⟩

/-- Numbers 29:16 (Pym 38, 2823). -/
def v2_220 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .He]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 38 ∧ verseTotal .Hebrew v2_220 = 2823 := ⟨rfl, rfl⟩

/-- Numbers 29:17 (Pym 58, 4741). -/
def v2_221 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 58 ∧ verseTotal .Hebrew v2_221 = 4741 := ⟨rfl, rfl⟩

/-- Numbers 29:18 (Pym 41, 2485). -/
def v2_222 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 41 ∧ verseTotal .Hebrew v2_222 = 2485 := ⟨rfl, rfl⟩

/-- Numbers 29:19 (Pym 41, 2879). -/
def v2_223 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 41 ∧ verseTotal .Hebrew v2_223 = 2879 := ⟨rfl, rfl⟩

/-- Numbers 29:20 (Pym 54, 5047). -/
def v2_224 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 54 ∧ verseTotal .Hebrew v2_224 = 5047 := ⟨rfl, rfl⟩

/-- Numbers 29:21 (Pym 41, 2485). -/
def v2_225 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 41 ∧ verseTotal .Hebrew v2_225 = 2485 := ⟨rfl, rfl⟩

/-- Numbers 29:22 (Pym 35, 2702). -/
def v2_226 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .He]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 35 ∧ verseTotal .Hebrew v2_226 = 2702 := ⟨rfl, rfl⟩

/-- Numbers 29:23 (Pym 51, 3914). -/
def v2_227 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 51 ∧ verseTotal .Hebrew v2_227 = 3914 := ⟨rfl, rfl⟩

/-- Numbers 29:24 (Pym 40, 2479). -/
def v2_228 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 40 ∧ verseTotal .Hebrew v2_228 = 2479 := ⟨rfl, rfl⟩

/-- Numbers 29:25 (Pym 38, 2823). -/
def v2_229 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .He]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 38 ∧ verseTotal .Hebrew v2_229 = 2823 := ⟨rfl, rfl⟩

/-- Numbers 29:26 (Pym 51, 4190). -/
def v2_230 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin, .He],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 51 ∧ verseTotal .Hebrew v2_230 = 4190 := ⟨rfl, rfl⟩

/-- Numbers 29:27 (Pym 41, 2485). -/
def v2_231 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 41 ∧ verseTotal .Hebrew v2_231 = 2485 := ⟨rfl, rfl⟩

/-- Numbers 29:28 (Pym 35, 2702). -/
def v2_232 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .He]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 35 ∧ verseTotal .Hebrew v2_232 = 2702 := ⟨rfl, rfl⟩

/-- Numbers 29:29 (Pym 49, 4052). -/
def v2_233 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 49 ∧ verseTotal .Hebrew v2_233 = 4052 := ⟨rfl, rfl⟩

/-- Numbers 29:30 (Pym 41, 2485). -/
def v2_234 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 41 ∧ verseTotal .Hebrew v2_234 = 2485 := ⟨rfl, rfl⟩

/-- Numbers 29:31 (Pym 35, 2706). -/
def v2_235 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 35 ∧ verseTotal .Hebrew v2_235 = 2706 := ⟨rfl, rfl⟩

/-- Numbers 29:32 (Pym 51, 3816). -/
def v2_236 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 51 ∧ verseTotal .Hebrew v2_236 = 3816 := ⟨rfl, rfl⟩

/-- Numbers 29:33 (Pym 41, 2515). -/
def v2_237 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .He, .MemFinal],
    [.Lamed, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 41 ∧ verseTotal .Hebrew v2_237 = 2515 := ⟨rfl, rfl⟩

/-- Numbers 29:34 (Pym 34, 2696). -/
def v2_238 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .He]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 34 ∧ verseTotal .Hebrew v2_238 = 2696 := ⟨rfl, rfl⟩

/-- Numbers 29:35 (Pym 38, 3172). -/
def v2_239 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Ayin, .Tsadi, .Resh, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 38 ∧ verseTotal .Hebrew v2_239 = 3172 := ⟨rfl, rfl⟩

/-- Numbers 29:36 (Pym 56, 3557). -/
def v2_240 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 56 ∧ verseTotal .Hebrew v2_240 = 3557 := ⟨rfl, rfl⟩

/-- Numbers 29:37 (Pym 37, 2389). -/
def v2_241 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Resh],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 37 ∧ verseTotal .Hebrew v2_241 = 2389 := ⟨rfl, rfl⟩

/-- Numbers 29:38 (Pym 35, 2702). -/
def v2_242 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He],
    [.Vav, .Nun, .Samekh, .Kaf, .He]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 35 ∧ verseTotal .Hebrew v2_242 = 2702 := ⟨rfl, rfl⟩

/-- Numbers 29:39 (Pym 70, 3908). -/
def v2_243 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Nun, .Dalet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Dalet, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Mem, .Nun, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Nun, .Samekh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 70 ∧ verseTotal .Hebrew v2_243 = 3908 := ⟨rfl, rfl⟩

/-- Numbers 30:1 (Pym 36, 2680). -/
def v2_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 36 ∧ verseTotal .Hebrew v2_244 = 2680 := ⟨rfl, rfl⟩

/-- Numbers 30:2 (Pym 48, 3324). -/
def v2_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 48 ∧ verseTotal .Hebrew v2_245 = 3324 := ⟨rfl, rfl⟩

/-- Numbers 30:3 (Pym 63, 3702). -/
def v2_246 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Vav],
    [.He, .Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Ayin, .He],
    [.Lamed, .Alef, .Samekh, .Resh],
    [.Alef, .Samekh, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Het, .Lamed],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 63 ∧ verseTotal .Hebrew v2_246 = 3702 := ⟨rfl, rfl⟩

/-- Numbers 30:4 (Pym 39, 2558). -/
def v2_247 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Tav, .Dalet, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Samekh, .Resh, .He],
    [.Alef, .Samekh, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Bet, .Nun, .Ayin, .Resh, .Yod, .He]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 39 ∧ verseTotal .Hebrew v2_247 = 2558 := ⟨rfl, rfl⟩

/-- Numbers 30:5 (Pym 78, 5496). -/
def v2_248 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Resh, .He],
    [.Vav, .Alef, .Samekh, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Vav, .He, .Het, .Resh, .Yod, .Shin],
    [.Lamed, .He],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Qof, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Resh, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Samekh, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Yod, .Qof, .Vav, .MemFinal]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 78 ∧ verseTotal .Hebrew v2_248 = 5496 := ⟨rfl, rfl⟩

/-- Numbers 30:6 (Pym 78, 3796). -/
def v2_249 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Nun, .Yod, .Alef],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Tav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Resh, .Yod, .He],
    [.Vav, .Alef, .Samekh, .Resh, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Lamed, .Het],
    [.Lamed, .He],
    [.Kaf, .Yod],
    [.He, .Nun, .Yod, .Alef],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Tav, .He]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 78 ∧ verseTotal .Hebrew v2_249 = 3796 := ⟨rfl, rfl⟩

/-- Numbers 30:7 (Pym 48, 3375). -/
def v2_250 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Yod, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .Nun, .Dalet, .Resh, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Vav],
    [.Mem, .Bet, .Tet, .Alef],
    [.Shin, .Pe, .Tav, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 48 ∧ verseTotal .Hebrew v2_250 = 3375 := ⟨rfl, rfl⟩

/-- Numbers 30:8 (Pym 55, 3921). -/
def v2_251 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Yod, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .He, .Het, .Resh, .Yod, .Shin],
    [.Lamed, .He],
    [.Vav, .Qof, .Mem, .Vav],
    [.Nun, .Dalet, .Resh, .Yod, .He],
    [.Vav, .Alef, .Samekh, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Yod, .Qof, .Mem, .Vav]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 55 ∧ verseTotal .Hebrew v2_251 = 3921 := ⟨rfl, rfl⟩

/-- Numbers 30:9 (Pym 75, 5612). -/
def v2_252 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Yod, .Shin, .He],
    [.Yod, .Nun, .Yod, .Alef],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .He, .Pe, .Resh],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Bet, .Tet, .Alef],
    [.Shin, .Pe, .Tav, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Lamed, .Het],
    [.Lamed, .He]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 75 ∧ verseTotal .Hebrew v2_252 = 5612 := ⟨rfl, rfl⟩

/-- Numbers 30:10 (Pym 38, 2529). -/
def v2_253 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Dalet, .Resh],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Gimel, .Resh, .Vav, .Shin, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 38 ∧ verseTotal .Hebrew v2_253 = 2529 := ⟨rfl, rfl⟩

/-- Numbers 30:11 (Pym 34, 2482). -/
def v2_254 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Yod, .Shin, .He],
    [.Nun, .Dalet, .Resh, .He],
    [.Alef, .Vav],
    [.Alef, .Samekh, .Resh, .He],
    [.Alef, .Samekh, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Bet, .Shin, .Bet, .Ayin, .He]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 34 ∧ verseTotal .Hebrew v2_254 = 2482 := ⟨rfl, rfl⟩

/-- Numbers 30:12 (Pym 58, 4035). -/
def v2_255 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .He, .Het, .Resh, .Shin],
    [.Lamed, .He],
    [.Lamed, .Alef],
    [.He, .Nun, .Yod, .Alef],
    [.Alef, .Tav, .He],
    [.Vav, .Qof, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Resh, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Samekh, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Yod, .Qof, .Vav, .MemFinal]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 58 ∧ verseTotal .Hebrew v2_255 = 4035 := ⟨rfl, rfl⟩

/-- Numbers 30:13 (Pym 75, 4869). -/
def v2_256 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Pe, .Resh],
    [.Yod, .Pe, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Shin, .Pe, .Tav, .Yod, .He],
    [.Lamed, .Nun, .Dalet, .Resh, .Yod, .He],
    [.Vav, .Lamed, .Alef, .Samekh, .Resh],
    [.Nun, .Pe, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Yod, .Shin, .He],
    [.He, .Pe, .Resh, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Lamed, .Het],
    [.Lamed, .He]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 75 ∧ verseTotal .Hebrew v2_256 = 4869 := ⟨rfl, rfl⟩

/-- Numbers 30:14 (Pym 42, 3573). -/
def v2_257 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Samekh, .Resh],
    [.Lamed, .Ayin, .Nun, .Tav],
    [.Nun, .Pe, .Shin],
    [.Alef, .Yod, .Shin, .He],
    [.Yod, .Qof, .Yod, .Mem, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .Shin, .He],
    [.Yod, .Pe, .Resh, .Nun, .Vav]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 42 ∧ verseTotal .Hebrew v2_257 = 3573 := ⟨rfl, rfl⟩

/-- Numbers 30:15 (Pym 82, 5501). -/
def v2_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Het, .Resh, .Shin],
    [.Yod, .Het, .Resh, .Yod, .Shin],
    [.Lamed, .He],
    [.Alef, .Yod, .Shin, .He],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Resh, .Yod, .He],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Samekh, .Resh, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Het, .Resh, .Shin],
    [.Lamed, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 82 ∧ verseTotal .Hebrew v2_258 = 5501 := ⟨rfl, rfl⟩

/-- Numbers 30:16 (Pym 30, 2587). -/
def v2_259 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Pe, .Resh],
    [.Yod, .Pe, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .He]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 30 ∧ verseTotal .Hebrew v2_259 = 2587 := ⟨rfl, rfl⟩

/-- Numbers 30:17 (Pym 56, 3953). -/
def v2_260 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Shin, .Tav, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Bet],
    [.Lamed, .Bet, .Tav, .Vav],
    [.Bet, .Nun, .Ayin, .Resh, .Yod, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 56 ∧ verseTotal .Hebrew v2_260 = 3953 := ⟨rfl, rfl⟩

/-- Numbers 31:1 (Pym 18, 895). -/
def v2_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 18 ∧ verseTotal .Hebrew v2_261 = 895 := ⟨rfl, rfl⟩

/-- Numbers 31:2 (Pym 38, 2904). -/
def v2_262 : VerseOf .Hebrew := [
    [.Nun, .Qof, .MemFinal],
    [.Nun, .Qof, .Mem, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Tav],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Tav, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .KafFinal]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 38 ∧ verseTotal .Hebrew v2_262 = 2904 := ⟨rfl, rfl⟩

/-- Numbers 31:3 (Pym 63, 3941). -/
def v2_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Het, .Lamed, .Tsadi, .Vav],
    [.Mem, .Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Lamed, .Tav, .Tav],
    [.Nun, .Qof, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 63 ∧ verseTotal .Hebrew v2_263 = 3941 := ⟨rfl, rfl⟩

/-- Numbers 31:4 (Pym 35, 2333). -/
def v2_264 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .PeFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Tet, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Het, .Vav],
    [.Lamed, .Tsadi, .Bet, .Alef]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 35 ∧ verseTotal .Hebrew v2_264 = 2333 := ⟨rfl, rfl⟩

/-- Numbers 31:5 (Pym 41, 2537). -/
def v2_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Samekh, .Resh, .Vav],
    [.Mem, .Alef, .Lamed, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed, .PeFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Lamed, .Vav, .Tsadi, .Yod],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 41 ∧ verseTotal .Hebrew v2_265 = 2537 := ⟨rfl, rfl⟩

/-- Numbers 31:6 (Pym 73, 5060). -/
def v2_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 73 ∧ verseTotal .Hebrew v2_266 = 5060 := ⟨rfl, rfl⟩

/-- Numbers 31:7 (Pym 39, 2220). -/
def v2_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .He, .Resh, .Gimel, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 39 ∧ verseTotal .Hebrew v2_267 = 2220 := ⟨rfl, rfl⟩

/-- Numbers 31:8 (Pym 85, 6473). -/
def v2_268 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Ayin, .Lamed],
    [.Het, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Resh, .Qof, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Resh, .Bet, .Ayin],
    [.Het, .Mem, .Shin, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.He, .Resh, .Gimel, .Vav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 85 ∧ verseTotal .Hebrew v2_268 = 6473 := ⟨rfl, rfl⟩

/-- Numbers 31:9 (Pym 61, 4531). -/
def v2_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Tet, .Pe, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .He, .Mem, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Qof, .Nun, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .MemFinal],
    [.Bet, .Zayin, .Zayin, .Vav]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 61 ∧ verseTotal .Hebrew v2_269 = 4531 := ⟨rfl, rfl⟩

/-- Numbers 31:10 (Pym 34, 3577). -/
def v2_270 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tet, .Yod, .Resh, .Tav, .MemFinal],
    [.Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v2_270_pair : verseCount .Hebrew v2_270 = 34 ∧ verseTotal .Hebrew v2_270 = 3577 := ⟨rfl, rfl⟩

/-- Numbers 31:11 (Pym 34, 1699). -/
def v2_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Lamed, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Qof, .Vav, .Het],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He]
  ]
theorem v2_271_pair : verseCount .Hebrew v2_271 = 34 ∧ verseTotal .Hebrew v2_271 = 1699 := ⟨rfl, rfl⟩

/-- Numbers 31:12 (Pym 88, 6006). -/
def v2_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Lamed, .Qof, .Vav, .Het],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav]
  ]
theorem v2_272_pair : verseCount .Hebrew v2_272 = 88 ∧ verseTotal .Hebrew v2_272 = 6006 := ⟨rfl, rfl⟩

/-- Numbers 31:13 (Pym 47, 2442). -/
def v2_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He]
  ]
theorem v2_273_pair : verseCount .Hebrew v2_273 = 47 ∧ verseTotal .Hebrew v2_273 = 2442 := ⟨rfl, rfl⟩

/-- Numbers 31:14 (Pym 52, 2947). -/
def v2_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Bet, .Alef],
    [.He, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v2_274_pair : verseCount .Hebrew v2_274 = 52 ∧ verseTotal .Hebrew v2_274 = 2947 := ⟨rfl, rfl⟩

/-- Numbers 31:15 (Pym 25, 1368). -/
def v2_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.He, .Het, .Yod, .Yod, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Nun, .Qof, .Bet, .He]
  ]
theorem v2_275_pair : verseCount .Hebrew v2_275 = 25 ∧ verseTotal .Hebrew v2_275 = 1368 := ⟨rfl, rfl⟩

/-- Numbers 31:16 (Pym 63, 3335). -/
def v2_276 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.He, .Nun, .He],
    [.He, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Bet, .Ayin, .Dalet, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_276_pair : verseCount .Hebrew v2_276 = 63 ∧ verseTotal .Hebrew v2_276 = 3335 := ⟨rfl, rfl⟩

/-- Numbers 31:17 (Pym 41, 3053). -/
def v2_277 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Resh, .Gimel, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Tet, .PeFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Shin, .Kaf, .Bet],
    [.Zayin, .Kaf, .Resh],
    [.He, .Resh, .Gimel, .Vav]
  ]
theorem v2_277_pair : verseCount .Hebrew v2_277 = 41 ∧ verseTotal .Hebrew v2_277 = 3053 := ⟨rfl, rfl⟩

/-- Numbers 31:18 (Pym 34, 1882). -/
def v2_278 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Tet, .PeFinal],
    [.Bet, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Shin, .Kaf, .Bet],
    [.Zayin, .Kaf, .Resh],
    [.He, .Het, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_278_pair : verseCount .Hebrew v2_278 = 34 ∧ verseTotal .Hebrew v2_278 = 1882 := ⟨rfl, rfl⟩

/-- Numbers 31:19 (Pym 78, 5414). -/
def v2_279 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Het, .Nun, .Vav],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Resh, .Gimel],
    [.Nun, .Pe, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Gimel, .Ayin],
    [.Bet, .Het, .Lamed, .Lamed],
    [.Tav, .Tav, .Het, .Tet, .Alef, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Shin, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_279_pair : verseCount .Hebrew v2_279 = 78 ∧ verseTotal .Hebrew v2_279 = 5414 := ⟨rfl, rfl⟩

/-- Numbers 31:20 (Pym 40, 2155). -/
def v2_280 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Gimel, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .TsadiFinal],
    [.Tav, .Tav, .Het, .Tet, .Alef, .Vav]
  ]
theorem v2_280_pair : verseCount .Hebrew v2_280 = 40 ∧ verseTotal .Hebrew v2_280 = 2155 := ⟨rfl, rfl⟩

/-- Numbers 31:21 (Pym 61, 4252). -/
def v2_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Het, .Qof, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_281_pair : verseCount .Hebrew v2_281 = 61 ∧ verseTotal .Hebrew v2_281 = 4252 := ⟨rfl, rfl⟩

/-- Numbers 31:22 (Pym 44, 4436). -/
def v2_282 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Pe, .Resh, .Tav]
  ]
theorem v2_282_pair : verseCount .Hebrew v2_282 = 44 ∧ verseTotal .Hebrew v2_282 = 4436 := ⟨rfl, rfl⟩

/-- Numbers 31:23 (Pym 64, 4528). -/
def v2_283 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef],
    [.Bet, .Alef, .Shin],
    [.Tav, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Tet, .He, .Resh],
    [.Alef, .KafFinal],
    [.Bet, .Mem, .Yod],
    [.Nun, .Dalet, .He],
    [.Yod, .Tav, .Het, .Tet, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Bet, .Alef, .Shin],
    [.Tav, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v2_283_pair : verseCount .Hebrew v2_283 = 64 ∧ verseTotal .Hebrew v2_283 = 4528 := ⟨rfl, rfl⟩

/-- Numbers 31:24 (Pym 43, 2485). -/
def v2_284 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Samekh, .Tav, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Tet, .He, .Resh, .Tav, .MemFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v2_284_pair : verseCount .Hebrew v2_284 = 43 ∧ verseTotal .Hebrew v2_284 = 2485 := ⟨rfl, rfl⟩

/-- Numbers 31:25 (Pym 18, 930). -/
def v2_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_285_pair : verseCount .Hebrew v2_285 = 18 ∧ verseTotal .Hebrew v2_285 = 930 := ⟨rfl, rfl⟩

/-- Numbers 31:26 (Pym 52, 3621). -/
def v2_286 : VerseOf .Hebrew := [
    [.Shin, .Alef],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Mem, .Lamed, .Qof, .Vav, .Het],
    [.He, .Shin, .Bet, .Yod],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v2_286_pair : verseCount .Hebrew v2_286 = 52 ∧ verseTotal .Hebrew v2_286 = 3621 := ⟨rfl, rfl⟩

/-- Numbers 31:27 (Pym 46, 2565). -/
def v2_287 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Qof, .Vav, .Het],
    [.Bet, .Yod, .NunFinal],
    [.Tav, .Pe, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v2_287_pair : verseCount .Hebrew v2_287 = 46 ∧ verseTotal .Hebrew v2_287 = 2565 := ⟨rfl, rfl⟩

/-- Numbers 31:28 (Pym 80, 4503). -/
def v2_288 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Mem, .Tav],
    [.Mem, .Kaf, .Samekh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Alef, .Het, .Dalet],
    [.Nun, .Pe, .Shin],
    [.Mem, .Het, .Mem, .Shin],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Mem, .NunFinal],
    [.He, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v2_288_pair : verseCount .Hebrew v2_288 = 80 ∧ verseTotal .Hebrew v2_288 = 4503 := ⟨rfl, rfl⟩

/-- Numbers 31:29 (Pym 35, 3493). -/
def v2_289 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Het, .Tsadi, .Yod, .Tav, .MemFinal],
    [.Tav, .Qof, .Het, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_289_pair : verseCount .Hebrew v2_289 = 35 ∧ verseTotal .Hebrew v2_289 = 3493 := ⟨rfl, rfl⟩

/-- Numbers 31:30 (Pym 96, 6920). -/
def v2_290 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Het, .Tsadi, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Qof, .Het],
    [.Alef, .Het, .Dalet],
    [.Alef, .Het, .Zayin],
    [.Mem, .NunFinal],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Mem, .NunFinal],
    [.He, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_290_pair : verseCount .Hebrew v2_290 = 96 ∧ verseTotal .Hebrew v2_290 = 6920 := ⟨rfl, rfl⟩

/-- Numbers 31:31 (Pym 33, 2519). -/
def v2_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_291_pair : verseCount .Hebrew v2_291 = 33 ∧ verseTotal .Hebrew v2_291 = 2519 := ⟨rfl, rfl⟩

/-- Numbers 31:32 (Pym 60, 4328). -/
def v2_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Lamed, .Qof, .Vav, .Het],
    [.Yod, .Tav, .Resh],
    [.He, .Bet, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Zayin, .Zayin, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Tsadi, .Bet, .Alef],
    [.Tsadi, .Alef, .NunFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v2_292_pair : verseCount .Hebrew v2_292 = 60 ∧ verseTotal .Hebrew v2_292 = 4328 := ⟨rfl, rfl⟩

/-- Numbers 31:33 (Pym 17, 1247). -/
def v2_293 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_293_pair : verseCount .Hebrew v2_293 = 17 ∧ verseTotal .Hebrew v2_293 = 1247 := ⟨rfl, rfl⟩

/-- Numbers 31:34 (Pym 17, 1084). -/
def v2_294 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_294_pair : verseCount .Hebrew v2_294 = 17 ∧ verseTotal .Hebrew v2_294 = 1084 := ⟨rfl, rfl⟩

/-- Numbers 31:35 (Pym 48, 3864). -/
def v2_295 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Shin, .Kaf, .Bet],
    [.Zayin, .Kaf, .Resh],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_295_pair : verseCount .Hebrew v2_295 = 48 ∧ verseTotal .Hebrew v2_295 = 3864 := ⟨rfl, rfl⟩

/-- Numbers 31:36 (Pym 67, 5209). -/
def v2_296 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Het, .Tsadi, .He],
    [.Het, .Lamed, .Qof],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Bet, .Alef],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_296_pair : verseCount .Hebrew v2_296 = 67 ∧ verseTotal .Hebrew v2_296 = 5209 := ⟨rfl, rfl⟩

/-- Numbers 31:37 (Pym 34, 2271). -/
def v2_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Kaf, .Samekh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_297_pair : verseCount .Hebrew v2_297 = 34 ∧ verseTotal .Hebrew v2_297 = 2271 := ⟨rfl, rfl⟩

/-- Numbers 31:38 (Pym 37, 2765). -/
def v2_298 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Shin, .Shin, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Kaf, .Samekh, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_298_pair : verseCount .Hebrew v2_298 = 37 ∧ verseTotal .Hebrew v2_298 = 2765 := ⟨rfl, rfl⟩

/-- Numbers 31:39 (Pym 40, 2787). -/
def v2_299 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Mem, .Kaf, .Samekh, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Het, .Dalet],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal]
  ]
theorem v2_299_pair : verseCount .Hebrew v2_299 = 40 ∧ verseTotal .Hebrew v2_299 = 2787 := ⟨rfl, rfl⟩

/-- Numbers 31:40 (Pym 39, 3505). -/
def v2_300 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Kaf, .Samekh, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin]
  ]
theorem v2_300_pair : verseCount .Hebrew v2_300 = 39 ∧ verseTotal .Hebrew v2_300 = 3505 := ⟨rfl, rfl⟩

/-- Numbers 31:41 (Pym 47, 4216). -/
def v2_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Samekh],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_301_pair : verseCount .Hebrew v2_301 = 47 ∧ verseTotal .Hebrew v2_301 = 4216 := ⟨rfl, rfl⟩

/-- Numbers 31:42 (Pym 38, 2790). -/
def v2_302 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Het, .Tsadi, .Yod, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Het, .Tsadi, .He],
    [.Mem, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Tsadi, .Bet, .Alef, .Yod, .MemFinal]
  ]
theorem v2_302_pair : verseCount .Hebrew v2_302 = 38 ∧ verseTotal .Hebrew v2_302 = 2790 := ⟨rfl, rfl⟩

/-- Numbers 31:43 (Pym 54, 4998). -/
def v2_303 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Mem, .Het, .Tsadi, .Tav],
    [.He, .Ayin, .Dalet, .He],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_303_pair : verseCount .Hebrew v2_303 = 54 ∧ verseTotal .Hebrew v2_303 = 4998 := ⟨rfl, rfl⟩

/-- Numbers 31:44 (Pym 16, 1710). -/
def v2_304 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Resh],
    [.Shin, .Shin, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_304_pair : verseCount .Hebrew v2_304 = 16 ∧ verseTotal .Hebrew v2_304 = 1710 := ⟨rfl, rfl⟩

/-- Numbers 31:45 (Pym 22, 1896). -/
def v2_305 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_305_pair : verseCount .Hebrew v2_305 = 22 ∧ verseTotal .Hebrew v2_305 = 1896 := ⟨rfl, rfl⟩

/-- Numbers 31:46 (Pym 16, 1767). -/
def v2_306 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_306_pair : verseCount .Hebrew v2_306 = 16 ∧ verseTotal .Hebrew v2_306 = 1767 := ⟨rfl, rfl⟩

/-- Numbers 31:47 (Pym 96, 7254). -/
def v2_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Mem, .Mem, .Het, .Tsadi, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Zayin],
    [.Alef, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_307_pair : verseCount .Hebrew v2_307 = 96 ∧ verseTotal .Hebrew v2_307 = 7254 := ⟨rfl, rfl⟩

/-- Numbers 31:48 (Pym 47, 3333). -/
def v2_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_308_pair : verseCount .Hebrew v2_308 = 47 ∧ verseTotal .Hebrew v2_308 = 3333 := ⟨rfl, rfl⟩

/-- Numbers 31:49 (Pym 57, 3784). -/
def v2_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Pe, .Qof, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Yod, .Shin]
  ]
theorem v2_309_pair : verseCount .Hebrew v2_309 = 57 ∧ verseTotal .Hebrew v2_309 = 3784 := ⟨rfl, rfl⟩

/-- Numbers 31:50 (Pym 74, 4669). -/
def v2_310 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef],
    [.Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Alef, .Tsadi, .Ayin, .Dalet, .He],
    [.Vav, .Tsadi, .Mem, .Yod, .Dalet],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Gimel, .Yod, .Lamed],
    [.Vav, .Kaf, .Vav, .Mem, .Zayin],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_310_pair : verseCount .Hebrew v2_310 = 74 ∧ verseTotal .Hebrew v2_310 = 4669 := ⟨rfl, rfl⟩

/-- Numbers 31:51 (Pym 36, 2289). -/
def v2_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Ayin, .Shin, .He]
  ]
theorem v2_311_pair : verseCount .Hebrew v2_311 = 36 ∧ verseTotal .Hebrew v2_311 = 2289 := ⟨rfl, rfl⟩

/-- Numbers 31:52 (Pym 77, 7034). -/
def v2_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Zayin, .He, .Bet],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Mem, .Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav]
  ]
theorem v2_312_pair : verseCount .Hebrew v2_312 = 77 ∧ verseTotal .Hebrew v2_312 = 7034 := ⟨rfl, rfl⟩

/-- Numbers 31:53 (Pym 17, 828). -/
def v2_313 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.Bet, .Zayin, .Zayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Vav]
  ]
theorem v2_313_pair : verseCount .Hebrew v2_313 = 17 ∧ verseTotal .Hebrew v2_313 = 828 := ⟨rfl, rfl⟩

/-- Numbers 31:54 (Pym 80, 4589). -/
def v2_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Mem, .Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_314_pair : verseCount .Hebrew v2_314 = 80 ∧ verseTotal .Hebrew v2_314 = 4589 := ⟨rfl, rfl⟩

/-- Numbers 32:1 (Pym 74, 3775). -/
def v2_315 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Nun, .He],
    [.Resh, .Bet],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Nun, .He],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Qof, .Nun, .He]
  ]
theorem v2_315_pair : verseCount .Hebrew v2_315 = 74 ∧ verseTotal .Hebrew v2_315 = 3775 := ⟨rfl, rfl⟩

/-- Numbers 32:2 (Pym 58, 2248). -/
def v2_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_316_pair : verseCount .Hebrew v2_316 = 58 ∧ verseTotal .Hebrew v2_316 = 2248 := ⟨rfl, rfl⟩

/-- Numbers 32:3 (Pym 44, 2405). -/
def v2_317 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .Resh, .Vav, .Tav],
    [.Vav, .Dalet, .Yod, .Bet, .NunFinal],
    [.Vav, .Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Nun, .Mem, .Resh, .He],
    [.Vav, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed, .Ayin, .Lamed, .He],
    [.Vav, .Shin, .Bet, .MemFinal],
    [.Vav, .Nun, .Bet, .Vav],
    [.Vav, .Bet, .Ayin, .NunFinal]
  ]
theorem v2_317_pair : verseCount .Hebrew v2_317 = 44 ∧ verseTotal .Hebrew v2_317 = 2405 := ⟨rfl, rfl⟩

/-- Numbers 32:4 (Pym 47, 2873). -/
def v2_318 : VerseOf .Hebrew := [
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Qof, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Qof, .Nun, .He]
  ]
theorem v2_318_pair : verseCount .Hebrew v2_318 = 47 ∧ verseTotal .Hebrew v2_318 = 2873 := ⟨rfl, rfl⟩

/-- Numbers 32:5 (Pym 60, 3897). -/
def v2_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Alef, .Het, .Zayin, .He],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v2_319_pair : verseCount .Hebrew v2_319 = 60 ∧ verseTotal .Hebrew v2_319 = 3897 := ⟨rfl, rfl⟩

/-- Numbers 32:6 (Pym 50, 2554). -/
def v2_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.He, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Shin, .Bet, .Vav],
    [.Pe, .He]
  ]
theorem v2_320_pair : verseCount .Hebrew v2_320 = 50 ∧ verseTotal .Hebrew v2_320 = 2554 := ⟨rfl, rfl⟩

/-- Numbers 32:7 (Pym 45, 3371). -/
def v2_321 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Nun, .Vav, .Alef, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_321_pair : verseCount .Hebrew v2_321 = 45 ∧ verseTotal .Hebrew v2_321 = 3371 := ⟨rfl, rfl⟩

/-- Numbers 32:8 (Pym 38, 3765). -/
def v2_322 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Shin, .Lamed, .Het, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_322_pair : verseCount .Hebrew v2_322 = 38 ∧ verseTotal .Hebrew v2_322 = 3765 := ⟨rfl, rfl⟩

/-- Numbers 32:9 (Pym 70, 4584). -/
def v2_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Alef, .Shin, .Kaf, .Vav, .Lamed],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Nun, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_323_pair : verseCount .Hebrew v2_323 = 70 ∧ verseTotal .Hebrew v2_323 = 4584 := ⟨rfl, rfl⟩

/-- Numbers 32:10 (Pym 27, 1065). -/
def v2_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_324_pair : verseCount .Hebrew v2_324 = 27 ∧ verseTotal .Hebrew v2_324 = 1065 := ⟨rfl, rfl⟩

/-- Numbers 32:11 (Pym 84, 5337). -/
def v2_325 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod]
  ]
theorem v2_325_pair : verseCount .Hebrew v2_325 = 84 ∧ verseTotal .Hebrew v2_325 = 5337 := ⟨rfl, rfl⟩

/-- Numbers 32:12 (Pym 43, 1770). -/
def v2_326 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Tav, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.He, .Qof, .Nun, .Zayin, .Yod],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_326_pair : verseCount .Hebrew v2_326 = 43 ∧ verseTotal .Hebrew v2_326 = 1770 := ⟨rfl, rfl⟩

/-- Numbers 32:13 (Pym 61, 3578). -/
def v2_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Ayin, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Vav, .Resh],
    [.He, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_327_pair : verseCount .Hebrew v2_327 = 61 ∧ verseTotal .Hebrew v2_327 = 3578 := ⟨rfl, rfl⟩

/-- Numbers 32:14 (Pym 59, 5103). -/
def v2_328 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Qof, .Mem, .Tav, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Resh, .Bet, .Vav, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Samekh, .Pe, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_328_pair : verseCount .Hebrew v2_328 = 59 ∧ verseTotal .Hebrew v2_328 = 5103 := ⟨rfl, rfl⟩

/-- Numbers 32:15 (Pym 45, 2612). -/
def v2_329 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Vav, .Bet, .NunFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .He, .Nun, .Yod, .Het, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Shin, .Het, .Tav, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_329_pair : verseCount .Hebrew v2_329 = 45 ∧ verseTotal .Hebrew v2_329 = 2612 := ⟨rfl, rfl⟩

/-- Numbers 32:16 (Pym 44, 2352). -/
def v2_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Gimel, .Dalet, .Resh, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Nun, .Bet, .Nun, .He],
    [.Lamed, .Mem, .Qof, .Nun, .Nun, .Vav],
    [.Pe, .He],
    [.Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tet, .Pe, .Nun, .Vav]
  ]
theorem v2_330_pair : verseCount .Hebrew v2_330 = 44 ∧ verseTotal .Hebrew v2_330 = 2352 := ⟨rfl, rfl⟩

/-- Numbers 32:17 (Pym 75, 4291). -/
def v2_331 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Het, .Lamed, .TsadiFinal],
    [.Het, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Nun, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Tet, .Pe, .Nun, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Mem, .Bet, .Tsadi, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_331_pair : verseCount .Hebrew v2_331 = 75 ∧ verseTotal .Hebrew v2_331 = 4291 := ⟨rfl, rfl⟩

/-- Numbers 32:18 (Pym 36, 2863). -/
def v2_332 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Tav, .Yod, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.He, .Tav, .Nun, .Het, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v2_332_pair : verseCount .Hebrew v2_332 = 36 ∧ verseTotal .Hebrew v2_332 = 2863 := ⟨rfl, rfl⟩

/-- Numbers 32:19 (Pym 55, 2813). -/
def v2_333 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Nun, .Het, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef, .He],
    [.Nun, .Het, .Lamed, .Tav, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het, .He]
  ]
theorem v2_333_pair : verseCount .Hebrew v2_333 = 55 ∧ verseTotal .Hebrew v2_333 = 2813 := ⟨rfl, rfl⟩

/-- Numbers 32:20 (Pym 50, 3108). -/
def v2_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .MemFinal],
    [.Tav, .Het, .Lamed, .Tsadi, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v2_334_pair : verseCount .Hebrew v2_334 = 50 ∧ verseTotal .Hebrew v2_334 = 3108 := ⟨rfl, rfl⟩

/-- Numbers 32:21 (Pym 48, 2635). -/
def v2_335 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Vav, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Vav, .Resh, .Yod, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v2_335_pair : verseCount .Hebrew v2_335 = 48 ∧ verseTotal .Hebrew v2_335 = 2635 := ⟨rfl, rfl⟩

/-- Numbers 32:22 (Pym 78, 4604). -/
def v2_336 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Kaf, .Bet, .Shin, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Het, .Resh],
    [.Tav, .Shin, .Bet, .Vav],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Nun, .Qof, .Yod, .Yod, .MemFinal],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Het, .Zayin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_336_pair : verseCount .Hebrew v2_336 = 78 ∧ verseTotal .Hebrew v2_336 = 4604 := ⟨rfl, rfl⟩

/-- Numbers 32:23 (Pym 46, 3605). -/
def v2_337 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Het, .Tet, .Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_337_pair : verseCount .Hebrew v2_337 = 46 ∧ verseTotal .Hebrew v2_337 = 3605 := ⟨rfl, rfl⟩

/-- Numbers 32:24 (Pym 40, 2569). -/
def v2_338 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tet, .Pe, .Kaf, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Resh, .Tav],
    [.Lamed, .Tsadi, .Nun, .Alef, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod, .Kaf, .MemFinal],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v2_338_pair : verseCount .Hebrew v2_338 = 40 ∧ verseTotal .Hebrew v2_338 = 2569 := ⟨rfl, rfl⟩

/-- Numbers 32:25 (Pym 49, 2519). -/
def v2_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .He]
  ]
theorem v2_339_pair : verseCount .Hebrew v2_339 = 49 ∧ verseTotal .Hebrew v2_339 = 2519 := ⟨rfl, rfl⟩

/-- Numbers 32:26 (Pym 38, 2131). -/
def v2_340 : VerseOf .Hebrew := [
    [.Tet, .Pe, .Nun, .Vav],
    [.Nun, .Shin, .Yod, .Nun, .Vav],
    [.Mem, .Qof, .Nun, .Nun, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .Tav, .Nun, .Vav],
    [.Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v2_340_pair : verseCount .Hebrew v2_340 = 38 ∧ verseTotal .Hebrew v2_340 = 2131 := ⟨rfl, rfl⟩

/-- Numbers 32:27 (Pym 45, 1818). -/
def v2_341 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Vav, .TsadiFinal],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_341_pair : verseCount .Hebrew v2_341 = 45 ∧ verseTotal .Hebrew v2_341 = 1818 := ⟨rfl, rfl⟩

/-- Numbers 32:28 (Pym 59, 4697). -/
def v2_342 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_342_pair : verseCount .Hebrew v2_342 = 59 ∧ verseTotal .Hebrew v2_342 = 4697 := ⟨rfl, rfl⟩

/-- Numbers 32:29 (Pym 103, 5802). -/
def v2_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Kaf, .Bet, .Shin, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Alef, .Het, .Zayin, .He]
  ]
theorem v2_343_pair : verseCount .Hebrew v2_343 = 103 ∧ verseTotal .Hebrew v2_343 = 5802 := ⟨rfl, rfl⟩

/-- Numbers 32:30 (Pym 39, 2054). -/
def v2_344 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Het, .Lamed, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Nun, .Alef, .Het, .Zayin, .Vav],
    [.Bet, .Tav, .Kaf, .Kaf, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v2_344_pair : verseCount .Hebrew v2_344 = 39 ∧ verseTotal .Hebrew v2_344 = 2054 := ⟨rfl, rfl⟩

/-- Numbers 32:31 (Pym 48, 2575). -/
def v2_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Kaf, .NunFinal],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v2_345_pair : verseCount .Hebrew v2_345 = 48 ∧ verseTotal .Hebrew v2_345 = 2575 := ⟨rfl, rfl⟩

/-- Numbers 32:32 (Pym 53, 3326). -/
def v2_346 : VerseOf .Hebrew := [
    [.Nun, .Het, .Nun, .Vav],
    [.Nun, .Ayin, .Bet, .Resh],
    [.Het, .Lamed, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Alef, .Tav, .Nun, .Vav],
    [.Alef, .Het, .Zayin, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Nun, .Vav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v2_346_pair : verseCount .Hebrew v2_346 = 53 ∧ verseTotal .Hebrew v2_346 = 3326 := ⟨rfl, rfl⟩

/-- Numbers 32:33 (Pym 106, 6966). -/
def v2_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Resh, .Yod, .He],
    [.Bet, .Gimel, .Bet, .Lamed, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_347_pair : verseCount .Hebrew v2_347 = 106 ∧ verseTotal .Hebrew v2_347 = 6966 := ⟨rfl, rfl⟩

/-- Numbers 32:34 (Pym 30, 2643). -/
def v2_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Alef, .Tav],
    [.Dalet, .Yod, .Bet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Ayin, .Resh]
  ]
theorem v2_348_pair : verseCount .Hebrew v2_348 = 30 ∧ verseTotal .Hebrew v2_348 = 2643 := ⟨rfl, rfl⟩

/-- Numbers 32:35 (Pym 24, 2247). -/
def v2_349 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Shin, .Vav, .Pe, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Gimel, .Bet, .He, .He]
  ]
theorem v2_349_pair : verseCount .Hebrew v2_349 = 24 ∧ verseTotal .Hebrew v2_349 = 2247 := ⟨rfl, rfl⟩

/-- Numbers 32:36 (Pym 34, 3554). -/
def v2_350 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Nun, .Mem, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Resh, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Vav, .Gimel, .Dalet, .Resh, .Tav],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v2_350_pair : verseCount .Hebrew v2_350 = 34 ∧ verseTotal .Hebrew v2_350 = 3554 := ⟨rfl, rfl⟩

/-- Numbers 32:37 (Pym 36, 2858). -/
def v2_351 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Lamed, .Alef],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Yod, .Tav, .Yod, .MemFinal]
  ]
theorem v2_351_pair : verseCount .Hebrew v2_351 = 36 ∧ verseTotal .Hebrew v2_351 = 2858 := ⟨rfl, rfl⟩

/-- Numbers 32:38 (Pym 57, 5838). -/
def v2_352 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Nun, .Bet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Mem, .Vav, .Samekh, .Bet, .Tav],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Mem, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .Mem, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Vav]
  ]
theorem v2_352_pair : verseCount .Hebrew v2_352 = 57 ∧ verseTotal .Hebrew v2_352 = 5838 := ⟨rfl, rfl⟩

/-- Numbers 32:39 (Pym 46, 2725). -/
def v2_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Gimel, .Lamed, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He],
    [.Vav, .Yod, .Vav, .Resh, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .He]
  ]
theorem v2_353_pair : verseCount .Hebrew v2_353 = 46 ∧ verseTotal .Hebrew v2_353 = 2725 := ⟨rfl, rfl⟩

/-- Numbers 32:40 (Pym 31, 2396). -/
def v2_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .He]
  ]
theorem v2_354_pair : verseCount .Hebrew v2_354 = 31 ∧ verseTotal .Hebrew v2_354 = 2396 := ⟨rfl, rfl⟩

/-- Numbers 32:41 (Pym 43, 3077). -/
def v2_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Het, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav, .He, .NunFinal],
    [.Het, .Vav, .Tav],
    [.Yod, .Alef, .Yod, .Resh]
  ]
theorem v2_355_pair : verseCount .Hebrew v2_355 = 43 ∧ verseTotal .Hebrew v2_355 = 3077 := ⟨rfl, rfl⟩

/-- Numbers 32:42 (Pym 39, 2776). -/
def v2_356 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Het],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Qof, .Nun, .Tav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Nun, .Bet, .Het],
    [.Bet, .Shin, .Mem, .Vav]
  ]
theorem v2_356_pair : verseCount .Hebrew v2_356 = 39 ∧ verseTotal .Hebrew v2_356 = 2776 := ⟨rfl, rfl⟩

/-- Numbers 33:1 (Pym 48, 3324). -/
def v2_357 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Samekh, .Ayin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal]
  ]
theorem v2_357_pair : verseCount .Hebrew v2_357 = 48 ∧ verseTotal .Hebrew v2_357 = 3324 := ⟨rfl, rfl⟩

/-- Numbers 33:2 (Pym 50, 2336). -/
def v2_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Vav, .Tsadi, .Alef, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Samekh, .Ayin, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Samekh, .Ayin, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Vav, .Tsadi, .Alef, .Yod, .He, .MemFinal]
  ]
theorem v2_358_pair : verseCount .Hebrew v2_358 = 50 ∧ verseTotal .Hebrew v2_358 = 2336 := ⟨rfl, rfl⟩

/-- Numbers 33:3 (Pym 81, 5795). -/
def v2_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Resh, .Ayin, .Mem, .Samekh, .Samekh],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Mem, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_359_pair : verseCount .Hebrew v2_359 = 81 ∧ verseTotal .Hebrew v2_359 = 5795 := ⟨rfl, rfl⟩

/-- Numbers 33:4 (Pym 53, 3000). -/
def v2_360 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Vav, .Bet, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal]
  ]
theorem v2_360_pair : verseCount .Hebrew v2_360 = 53 ∧ verseTotal .Hebrew v2_360 = 3000 := ⟨rfl, rfl⟩

/-- Numbers 33:5 (Pym 28, 1787). -/
def v2_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Resh, .Ayin, .Mem, .Samekh, .Samekh],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Samekh, .Kaf, .Tav]
  ]
theorem v2_361_pair : verseCount .Hebrew v2_361 = 28 ∧ verseTotal .Hebrew v2_361 = 1787 := ⟨rfl, rfl⟩

/-- Numbers 33:6 (Pym 30, 2144). -/
def v2_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Samekh, .Kaf, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v2_362_pair : verseCount .Hebrew v2_362 = 30 ∧ verseTotal .Hebrew v2_362 = 2144 := ⟨rfl, rfl⟩

/-- Numbers 33:7 (Pym 50, 3160). -/
def v2_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Het, .Yod, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Bet, .Ayin, .Lamed],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Gimel, .Dalet, .Lamed]
  ]
theorem v2_363_pair : verseCount .Hebrew v2_363 = 50 ∧ verseTotal .Hebrew v2_363 = 3160 := ⟨rfl, rfl⟩

/-- Numbers 33:8 (Pym 66, 4430). -/
def v2_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Het, .Yod, .Resh, .Tav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Resh, .He]
  ]
theorem v2_364_pair : verseCount .Hebrew v2_364 = 66 ∧ verseTotal .Hebrew v2_364 = 4430 := ⟨rfl, rfl⟩

/-- Numbers 33:9 (Pym 58, 4120). -/
def v2_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Mem, .Resh, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Yod, .Lamed, .Mem, .He],
    [.Vav, .Bet, .Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Yod, .Nun, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v2_365_pair : verseCount .Hebrew v2_365 = 58 ∧ verseTotal .Hebrew v2_365 = 4120 := ⟨rfl, rfl⟩

/-- Numbers 33:10 (Pym 22, 649). -/
def v2_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v2_366_pair : verseCount .Hebrew v2_366 = 22 ∧ verseTotal .Hebrew v2_366 = 649 := ⟨rfl, rfl⟩

/-- Numbers 33:11 (Pym 24, 836). -/
def v2_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .NunFinal]
  ]
theorem v2_367_pair : verseCount .Hebrew v2_367 = 24 ∧ verseTotal .Hebrew v2_367 = 836 := ⟨rfl, rfl⟩

/-- Numbers 33:12 (Pym 23, 829). -/
def v2_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .NunFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Dalet, .Pe, .Qof, .He]
  ]
theorem v2_368_pair : verseCount .Hebrew v2_368 = 23 ∧ verseTotal .Hebrew v2_368 = 829 := ⟨rfl, rfl⟩

/-- Numbers 33:13 (Pym 20, 800). -/
def v2_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Dalet, .Pe, .Qof, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Alef, .Lamed, .Vav, .Shin]
  ]
theorem v2_369_pair : verseCount .Hebrew v2_369 = 20 ∧ verseTotal .Hebrew v2_369 = 800 := ⟨rfl, rfl⟩

/-- Numbers 33:14 (Pym 40, 2708). -/
def v2_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Alef, .Lamed, .Vav, .Shin],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Resh, .Pe, .Yod, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav]
  ]
theorem v2_370_pair : verseCount .Hebrew v2_370 = 40 ∧ verseTotal .Hebrew v2_370 = 2708 := ⟨rfl, rfl⟩

/-- Numbers 33:15 (Pym 25, 984). -/
def v2_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Resh, .Pe, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v2_371_pair : verseCount .Hebrew v2_371 = 25 ∧ verseTotal .Hebrew v2_371 = 984 := ⟨rfl, rfl⟩

/-- Numbers 33:16 (Pym 29, 1769). -/
def v2_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Qof, .Bet, .Resh, .Tav],
    [.He, .Tav, .Alef, .Vav, .He]
  ]
theorem v2_372_pair : verseCount .Hebrew v2_372 = 29 ∧ verseTotal .Hebrew v2_372 = 1769 := ⟨rfl, rfl⟩

/-- Numbers 33:17 (Pym 25, 2091). -/
def v2_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Qof, .Bet, .Resh, .Tav],
    [.He, .Tav, .Alef, .Vav, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Het, .Tsadi, .Resh, .Tav]
  ]
theorem v2_373_pair : verseCount .Hebrew v2_373 = 25 ∧ verseTotal .Hebrew v2_373 = 2091 := ⟨rfl, rfl⟩

/-- Numbers 33:18 (Pym 20, 1617). -/
def v2_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Het, .Tsadi, .Resh, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Resh, .Tav, .Mem, .He]
  ]
theorem v2_374_pair : verseCount .Hebrew v2_374 = 20 ∧ verseTotal .Hebrew v2_374 = 1617 := ⟨rfl, rfl⟩

/-- Numbers 33:19 (Pym 22, 1579). -/
def v2_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Resh, .Tav, .Mem, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Resh, .Mem, .NunFinal],
    [.Pe, .Resh, .TsadiFinal]
  ]
theorem v2_375_pair : verseCount .Hebrew v2_375 = 22 ∧ verseTotal .Hebrew v2_375 = 1579 := ⟨rfl, rfl⟩

/-- Numbers 33:20 (Pym 22, 1021). -/
def v2_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Resh, .Mem, .NunFinal],
    [.Pe, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Lamed, .Bet, .Nun, .He]
  ]
theorem v2_376_pair : verseCount .Hebrew v2_376 = 22 ∧ verseTotal .Hebrew v2_376 = 1021 := ⟨rfl, rfl⟩

/-- Numbers 33:21 (Pym 19, 626). -/
def v2_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Lamed, .Bet, .Nun, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Resh, .Samekh, .He]
  ]
theorem v2_377_pair : verseCount .Hebrew v2_377 = 19 ∧ verseTotal .Hebrew v2_377 = 626 := ⟨rfl, rfl⟩

/-- Numbers 33:22 (Pym 20, 1079). -/
def v2_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Resh, .Samekh, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Qof, .He, .Lamed, .Tav, .He]
  ]
theorem v2_378_pair : verseCount .Hebrew v2_378 = 20 ∧ verseTotal .Hebrew v2_378 = 1079 := ⟨rfl, rfl⟩

/-- Numbers 33:23 (Pym 22, 1599). -/
def v2_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Qof, .He, .Lamed, .Tav, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .He, .Resh],
    [.Shin, .Pe, .Resh]
  ]
theorem v2_379_pair : verseCount .Hebrew v2_379 = 22 ∧ verseTotal .Hebrew v2_379 = 1599 := ⟨rfl, rfl⟩

/-- Numbers 33:24 (Pym 21, 1276). -/
def v2_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .He, .Resh],
    [.Shin, .Pe, .Resh],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Het, .Resh, .Dalet, .He]
  ]
theorem v2_380_pair : verseCount .Hebrew v2_380 = 21 ∧ verseTotal .Hebrew v2_380 = 1276 := ⟨rfl, rfl⟩

/-- Numbers 33:25 (Pym 21, 1066). -/
def v2_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Het, .Resh, .Dalet, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Qof, .He, .Lamed, .Tav]
  ]
theorem v2_381_pair : verseCount .Hebrew v2_381 = 21 ∧ verseTotal .Hebrew v2_381 = 1066 := ⟨rfl, rfl⟩

/-- Numbers 33:26 (Pym 20, 1657). -/
def v2_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Mem, .Qof, .He, .Lamed, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Tav, .Het, .Tav]
  ]
theorem v2_382_pair : verseCount .Hebrew v2_382 = 20 ∧ verseTotal .Hebrew v2_382 = 1657 := ⟨rfl, rfl⟩

/-- Numbers 33:27 (Pym 18, 1690). -/
def v2_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Tav, .Resh, .Het]
  ]
theorem v2_383_pair : verseCount .Hebrew v2_383 = 18 ∧ verseTotal .Hebrew v2_383 = 1690 := ⟨rfl, rfl⟩

/-- Numbers 33:28 (Pym 19, 1427). -/
def v2_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Tav, .Resh, .Het],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Tav, .Qof, .He]
  ]
theorem v2_384_pair : verseCount .Hebrew v2_384 = 19 ∧ verseTotal .Hebrew v2_384 = 1427 := ⟨rfl, rfl⟩

/-- Numbers 33:29 (Pym 21, 1222). -/
def v2_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Mem, .Tav, .Qof, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Het, .Shin, .Mem, .Nun, .He]
  ]
theorem v2_385_pair : verseCount .Hebrew v2_385 = 21 ∧ verseTotal .Hebrew v2_385 = 1222 := ⟨rfl, rfl⟩

/-- Numbers 33:30 (Pym 22, 1383). -/
def v2_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Het, .Shin, .Mem, .Nun, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Samekh, .Resh, .Vav, .Tav]
  ]
theorem v2_386_pair : verseCount .Hebrew v2_386 = 22 ∧ verseTotal .Hebrew v2_386 = 1383 := ⟨rfl, rfl⟩

/-- Numbers 33:31 (Pym 24, 1272). -/
def v2_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Mem, .Samekh, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .NunFinal]
  ]
theorem v2_387_pair : verseCount .Hebrew v2_387 = 24 ∧ verseTotal .Hebrew v2_387 = 1272 := ⟨rfl, rfl⟩

/-- Numbers 33:32 (Pym 26, 793). -/
def v2_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .NunFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Het, .Resh],
    [.He, .Gimel, .Dalet, .Gimel, .Dalet]
  ]
theorem v2_388_pair : verseCount .Hebrew v2_388 = 26 ∧ verseTotal .Hebrew v2_388 = 793 := ⟨rfl, rfl⟩

/-- Numbers 33:33 (Pym 24, 927). -/
def v2_389 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Het, .Resh],
    [.He, .Gimel, .Dalet, .Gimel, .Dalet],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Yod, .Tet, .Bet, .Tav, .He]
  ]
theorem v2_389_pair : verseCount .Hebrew v2_389 = 24 ∧ verseTotal .Hebrew v2_389 = 927 := ⟨rfl, rfl⟩

/-- Numbers 33:34 (Pym 22, 1027). -/
def v2_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Yod, .Tet, .Bet, .Tav, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Bet, .Resh, .Nun, .He]
  ]
theorem v2_390_pair : verseCount .Hebrew v2_390 = 22 ∧ verseTotal .Hebrew v2_390 = 1027 := ⟨rfl, rfl⟩

/-- Numbers 33:35 (Pym 25, 1032). -/
def v2_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Ayin, .Bet, .Resh, .Nun, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Bet, .Resh]
  ]
theorem v2_391_pair : verseCount .Hebrew v2_391 = 25 ∧ verseTotal .Hebrew v2_391 = 1032 := ⟨rfl, rfl⟩

/-- Numbers 33:36 (Pym 32, 1507). -/
def v2_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Ayin, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal],
    [.He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin]
  ]
theorem v2_392_pair : verseCount .Hebrew v2_392 = 32 ∧ verseTotal .Hebrew v2_392 = 1507 := ⟨rfl, rfl⟩

/-- Numbers 33:37 (Pym 31, 1632). -/
def v2_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .He, .Resh],
    [.He, .He, .Resh],
    [.Bet, .Qof, .Tsadi, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_393_pair : verseCount .Hebrew v2_393 = 31 ∧ verseTotal .Hebrew v2_393 = 1632 := ⟨rfl, rfl⟩

/-- Numbers 33:38 (Pym 83, 5869). -/
def v2_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .He, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin]
  ]
theorem v2_394_pair : verseCount .Hebrew v2_394 = 83 ∧ verseTotal .Hebrew v2_394 = 5869 := ⟨rfl, rfl⟩

/-- Numbers 33:39 (Pym 33, 3237). -/
def v2_395 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Tav, .Vav],
    [.Bet, .He, .Resh],
    [.He, .He, .Resh]
  ]
theorem v2_395_pair : verseCount .Hebrew v2_395 = 33 ∧ verseTotal .Hebrew v2_395 = 3237 := ⟨rfl, rfl⟩

/-- Numbers 33:40 (Pym 47, 2473). -/
def v2_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Resh, .Dalet],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Nun, .Gimel, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Bet, .Alef],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_396_pair : verseCount .Hebrew v2_396 = 47 ∧ verseTotal .Hebrew v2_396 = 2473 := ⟨rfl, rfl⟩

/-- Numbers 33:41 (Pym 22, 904). -/
def v2_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .He, .Resh],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Tsadi, .Lamed, .Mem, .Nun, .He]
  ]
theorem v2_397_pair : verseCount .Hebrew v2_397 = 22 ∧ verseTotal .Hebrew v2_397 = 904 := ⟨rfl, rfl⟩

/-- Numbers 33:42 (Pym 21, 675). -/
def v2_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Tsadi, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Pe, .Vav, .Nun, .NunFinal]
  ]
theorem v2_398_pair : verseCount .Hebrew v2_398 = 21 ∧ verseTotal .Hebrew v2_398 = 675 := ⟨rfl, rfl⟩

/-- Numbers 33:43 (Pym 19, 863). -/
def v2_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Pe, .Vav, .Nun, .NunFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Alef, .Bet, .Tav]
  ]
theorem v2_399_pair : verseCount .Hebrew v2_399 = 19 ∧ verseTotal .Hebrew v2_399 = 863 := ⟨rfl, rfl⟩
