/-!
# The Tapestry — Tanakh 03-Lev, part 1 of 3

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


/-- Leviticus 1:1 (Pym 35, 1455). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 35 ∧ verseTotal .Hebrew v0_0 = 1455 := ⟨rfl, rfl⟩

/-- Leviticus 1:2 (Pym 78, 4785). -/
def v0_1 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Kaf, .MemFinal],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Mem, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Kaf, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 78 ∧ verseTotal .Hebrew v0_1 = 4785 := ⟨rfl, rfl⟩

/-- Leviticus 1:3 (Pym 63, 3972). -/
def v0_2 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Zayin, .Kaf, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Resh, .Tsadi, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 63 ∧ verseTotal .Hebrew v0_2 = 3972 := ⟨rfl, rfl⟩

/-- Leviticus 1:4 (Pym 31, 1690). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Nun, .Resh, .Tsadi, .He],
    [.Lamed, .Vav],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 31 ∧ verseTotal .Hebrew v0_3 = 1690 := ⟨rfl, rfl⟩

/-- Leviticus 1:5 (Pym 79, 4656). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Zayin, .Resh, .Qof, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 79 ∧ verseTotal .Hebrew v0_4 = 4656 := ⟨rfl, rfl⟩

/-- Leviticus 1:6 (Pym 25, 2294). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Shin, .Yod, .Tet],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Nun, .Tav, .Het],
    [.Alef, .Tav, .He],
    [.Lamed, .Nun, .Tav, .Het, .Yod, .He]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 25 ∧ verseTotal .Hebrew v0_5 = 2294 := ⟨rfl, rfl⟩

/-- Leviticus 1:7 (Pym 39, 2291). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Shin],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Ayin, .Resh, .Kaf, .Vav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 39 ∧ verseTotal .Hebrew v0_6 = 2291 := ⟨rfl, rfl⟩

/-- Leviticus 1:8 (Pym 64, 5152). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Tav, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Dalet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 64 ∧ verseTotal .Hebrew v0_7 = 5152 := ⟨rfl, rfl⟩

/-- Leviticus 1:9 (Pym 59, 2726). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Kaf, .Resh, .Ayin, .Yod, .Vav],
    [.Yod, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Vav, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 59 ∧ verseTotal .Hebrew v0_8 = 2726 := ⟨rfl, rfl⟩

/-- Leviticus 1:10 (Pym 49, 2567). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Zayin, .Kaf, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Nun, .Vav]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 49 ∧ verseTotal .Hebrew v0_9 = 2567 := ⟨rfl, rfl⟩

/-- Leviticus 1:11 (Pym 63, 2997). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Tsadi, .Pe, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Zayin, .Resh, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 63 ∧ verseTotal .Hebrew v0_10 = 2997 := ⟨rfl, rfl⟩

/-- Leviticus 1:12 (Pym 63, 5688). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Het],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Nun, .Tav, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Dalet, .Resh, .Vav],
    [.Vav, .Ayin, .Resh, .KafFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 63 ∧ verseTotal .Hebrew v0_11 = 5688 := ⟨rfl, rfl⟩

/-- Leviticus 1:13 (Pym 68, 3093). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet],
    [.Vav, .He, .Kaf, .Resh, .Ayin, .Yod, .MemFinal],
    [.Yod, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 68 ∧ verseTotal .Hebrew v0_12 = 3093 := ⟨rfl, rfl⟩

/-- Leviticus 1:14 (Pym 54, 2879). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Ayin, .Lamed, .He],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .NunFinal],
    [.He, .Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 54 ∧ verseTotal .Hebrew v0_13 = 2879 := ⟨rfl, rfl⟩

/-- Leviticus 1:15 (Pym 58, 2696). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Mem, .Lamed, .Qof],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Vav, .Nun, .Mem, .Tsadi, .He],
    [.Dalet, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Qof, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 58 ∧ verseTotal .Hebrew v0_14 = 2696 := ⟨rfl, rfl⟩

/-- Leviticus 1:16 (Pym 48, 3561). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.Mem, .Resh, .Alef, .Tav, .Vav],
    [.Bet, .Nun, .Tsadi, .Tav, .He],
    [.Vav, .He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Qof, .Dalet, .Mem, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Dalet, .Shin, .NunFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 48 ∧ verseTotal .Hebrew v0_15 = 3561 := ⟨rfl, rfl⟩

/-- Leviticus 1:17 (Pym 75, 3977). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Samekh, .Ayin],
    [.Alef, .Tav, .Vav],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Dalet, .Yod, .Lamed],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Ayin, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 75 ∧ verseTotal .Hebrew v0_16 = 3977 := ⟨rfl, rfl⟩

/-- Leviticus 2:1 (Pym 59, 3986). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Samekh, .Lamed, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Bet, .Nun, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 59 ∧ verseTotal .Hebrew v0_17 = 3986 := ⟨rfl, rfl⟩

/-- Leviticus 2:2 (Pym 94, 5211). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Qof, .Mem, .TsadiFinal],
    [.Mem, .Shin, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Qof, .Mem, .Tsadi, .Vav],
    [.Mem, .Samekh, .Lamed, .Tav, .He],
    [.Vav, .Mem, .Shin, .Mem, .Nun, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Nun, .Tav, .He],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Kaf, .Resh, .Tav, .He],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 94 ∧ verseTotal .Hebrew v0_18 = 5211 := ⟨rfl, rfl⟩

/-- Leviticus 2:3 (Pym 41, 2890). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh, .Tav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Nun, .Het, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 41 ∧ verseTotal .Hebrew v0_19 = 2890 := ⟨rfl, rfl⟩

/-- Leviticus 2:4 (Pym 61, 6051). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Qof, .Resh, .Bet],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Mem, .Nun, .Het, .He],
    [.Mem, .Alef, .Pe, .He],
    [.Tav, .Nun, .Vav, .Resh],
    [.Samekh, .Lamed, .Tav],
    [.Het, .Lamed, .Vav, .Tav],
    [.Mem, .Tsadi, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Resh, .Qof, .Yod, .Qof, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Mem, .Shin, .Het, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .NunFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 61 ∧ verseTotal .Hebrew v0_20 = 6051 := ⟨rfl, rfl⟩

/-- Leviticus 2:5 (Pym 38, 2587). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Het, .Bet, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .KafFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Mem, .Tsadi, .He],
    [.Tav, .He, .Yod, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 38 ∧ verseTotal .Hebrew v0_21 = 2587 := ⟨rfl, rfl⟩

/-- Leviticus 2:6 (Pym 30, 3048). -/
def v0_22 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Vav, .Tav],
    [.Alef, .Tav, .He],
    [.Pe, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Qof, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .Mem, .NunFinal],
    [.Mem, .Nun, .Het, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 30 ∧ verseTotal .Hebrew v0_22 = 3048 := ⟨rfl, rfl⟩

/-- Leviticus 2:7 (Pym 28, 3522). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Nun, .Het, .Tav],
    [.Mem, .Resh, .Het, .Shin, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .KafFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 28 ∧ verseTotal .Hebrew v0_23 = 3522 := ⟨rfl, rfl⟩

/-- Leviticus 2:8 (Pym 54, 2802). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Alef, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Gimel, .Yod, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 54 ∧ verseTotal .Hebrew v0_24 = 2802 := ⟨rfl, rfl⟩

/-- Leviticus 2:9 (Pym 51, 2626). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Yod, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Nun, .Het, .He],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Kaf, .Resh, .Tav, .He],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 51 ∧ verseTotal .Hebrew v0_25 = 2626 := ⟨rfl, rfl⟩

/-- Leviticus 2:10 (Pym 41, 2890). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh, .Tav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Nun, .Het, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 41 ∧ verseTotal .Hebrew v0_26 = 2890 := ⟨rfl, rfl⟩

/-- Leviticus 2:11 (Pym 63, 4574). -/
def v0_27 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Mem, .Nun, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Het, .Mem, .TsadiFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Bet, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Tet, .Yod, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 63 ∧ verseTotal .Hebrew v0_27 = 4574 := ⟨rfl, rfl⟩

/-- Leviticus 2:12 (Pym 45, 3048). -/
def v0_28 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 45 ∧ verseTotal .Hebrew v0_28 = 3048 := ⟨rfl, rfl⟩

/-- Leviticus 2:13 (Pym 65, 5359). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Mem, .Nun, .Het, .Tav, .KafFinal],
    [.Bet, .Mem, .Lamed, .Het],
    [.Tav, .Mem, .Lamed, .Het],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Het],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Nun, .Het, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Qof, .Resh, .Bet, .Nun, .KafFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .Het]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 65 ∧ verseTotal .Hebrew v0_29 = 5359 := ⟨rfl, rfl⟩

/-- Leviticus 2:14 (Pym 58, 4717). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Nun, .Het, .Tav],
    [.Bet, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Bet, .Yod, .Bet],
    [.Qof, .Lamed, .Vav, .Yod],
    [.Bet, .Alef, .Shin],
    [.Gimel, .Resh, .Shin],
    [.Kaf, .Resh, .Mem, .Lamed],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav],
    [.Bet, .Kaf, .Vav, .Resh, .Yod, .KafFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 58 ∧ verseTotal .Hebrew v0_30 = 4717 := ⟨rfl, rfl⟩

/-- Leviticus 2:15 (Pym 30, 2424). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Shin, .Mem, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Bet, .Nun, .He],
    [.Mem, .Nun, .Het, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 30 ∧ verseTotal .Hebrew v0_31 = 2424 := ⟨rfl, rfl⟩

/-- Leviticus 2:16 (Pym 46, 3432). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Kaf, .Resh, .Tav, .He],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Mem, .Shin, .Mem, .Nun, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Nun, .Tav, .He],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 46 ∧ verseTotal .Hebrew v0_32 = 3432 := ⟨rfl, rfl⟩

/-- Leviticus 3:1 (Pym 62, 3174). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .MemFinal],
    [.Nun, .Qof, .Bet, .He],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 62 ∧ verseTotal .Hebrew v0_33 = 3174 := ⟨rfl, rfl⟩

/-- Leviticus 3:2 (Pym 66, 3531). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Vav, .Shin, .Het, .Tet, .Vav],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Zayin, .Resh, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 66 ∧ verseTotal .Hebrew v0_34 = 3531 := ⟨rfl, rfl⟩

/-- Leviticus 3:3 (Pym 59, 3861). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Qof, .Resh, .Bet]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 59 ∧ verseTotal .Hebrew v0_35 = 3861 := ⟨rfl, rfl⟩

/-- Leviticus 3:4 (Pym 64, 5915). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .Vav, .Tav],
    [.Yod, .Samekh, .Yod, .Resh, .Nun, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 64 ∧ verseTotal .Hebrew v0_36 = 5915 := ⟨rfl, rfl⟩

/-- Leviticus 3:5 (Pym 62, 3717). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 62 ∧ verseTotal .Hebrew v0_37 = 3717 := ⟨rfl, rfl⟩

/-- Leviticus 3:6 (Pym 48, 2423). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Vav],
    [.Nun, .Qof, .Bet, .He],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Nun, .Vav]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 48 ∧ verseTotal .Hebrew v0_38 = 2423 := ⟨rfl, rfl⟩

/-- Leviticus 3:7 (Pym 37, 2412). -/
def v0_39 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Shin, .Bet],
    [.He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 37 ∧ verseTotal .Hebrew v0_39 = 2412 := ⟨rfl, rfl⟩

/-- Leviticus 3:8 (Pym 65, 3886). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Zayin, .Resh, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 65 ∧ verseTotal .Hebrew v0_40 = 3886 := ⟨rfl, rfl⟩

/-- Leviticus 3:9 (Pym 88, 5504). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Lamed, .Bet, .Vav],
    [.He, .Alef, .Lamed, .Yod, .He],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.He, .Ayin, .Tsadi, .He],
    [.Yod, .Samekh, .Yod, .Resh, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Qof, .Resh, .Bet]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 88 ∧ verseTotal .Hebrew v0_41 = 5504 := ⟨rfl, rfl⟩

/-- Leviticus 3:10 (Pym 63, 5909). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Yod, .Samekh, .Yod, .Resh, .Nun, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 63 ∧ verseTotal .Hebrew v0_42 = 5909 := ⟨rfl, rfl⟩

/-- Leviticus 3:11 (Pym 28, 923). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 28 ∧ verseTotal .Hebrew v0_43 = 923 := ⟨rfl, rfl⟩

/-- Leviticus 3:12 (Pym 25, 1007). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Ayin, .Zayin],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 25 ∧ verseTotal .Hebrew v0_44 = 1007 := ⟨rfl, rfl⟩

/-- Leviticus 3:13 (Pym 61, 3534). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Zayin, .Resh, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 61 ∧ verseTotal .Hebrew v0_45 = 3534 := ⟨rfl, rfl⟩

/-- Leviticus 3:14 (Pym 58, 3873). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Qof, .Resh, .Bet]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 58 ∧ verseTotal .Hebrew v0_46 = 3873 := ⟨rfl, rfl⟩

/-- Leviticus 3:15 (Pym 63, 5909). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Yod, .Samekh, .Yod, .Resh, .Nun, .He]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 63 ∧ verseTotal .Hebrew v0_47 = 5909 := ⟨rfl, rfl⟩

/-- Leviticus 3:16 (Pym 41, 1371). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 41 ∧ verseTotal .Hebrew v0_48 = 1371 := ⟨rfl, rfl⟩

/-- Leviticus 3:17 (Pym 42, 2906). -/
def v0_49 : VerseOf .Hebrew := [
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 42 ∧ verseTotal .Hebrew v0_49 = 2906 := ⟨rfl, rfl⟩

/-- Leviticus 4:1 (Pym 18, 895). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 18 ∧ verseTotal .Hebrew v0_50 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 4:2 (Pym 65, 5251). -/
def v0_51 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Het, .Tet, .Alef],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Alef, .Het, .Tav],
    [.Mem, .He, .Nun, .He]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 65 ∧ verseTotal .Hebrew v0_51 = 5251 := ⟨rfl, rfl⟩

/-- Leviticus 4:3 (Pym 63, 4392). -/
def v0_52 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Shin, .Yod, .Het],
    [.Yod, .Het, .Tet, .Alef],
    [.Lamed, .Alef, .Shin, .Mem, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 63 ∧ verseTotal .Hebrew v0_52 = 4392 := ⟨rfl, rfl⟩

/-- Leviticus 4:4 (Pym 64, 4219). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Resh],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 64 ∧ verseTotal .Hebrew v0_53 = 4219 := ⟨rfl, rfl⟩

/-- Leviticus 4:5 (Pym 36, 1574). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Shin, .Yod, .Het],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Pe, .Resh],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 36 ∧ verseTotal .Hebrew v0_54 = 1574 := ⟨rfl, rfl⟩

/-- Leviticus 4:6 (Pym 56, 3363). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Bet, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Bet, .Dalet, .MemFinal],
    [.Vav, .He, .Zayin, .He],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Pe, .Resh, .Kaf, .Tav],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 56 ∧ verseTotal .Hebrew v0_55 = 3363 := ⟨rfl, rfl⟩

/-- Leviticus 4:7 (Pym 93, 5976). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.He, .Pe, .Resh],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 93 ∧ verseTotal .Hebrew v0_56 = 5976 := ⟨rfl, rfl⟩

/-- Leviticus 4:8 (Pym 58, 3989). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Lamed],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Qof, .Resh, .Bet]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 58 ∧ verseTotal .Hebrew v0_57 = 3989 := ⟨rfl, rfl⟩

/-- Leviticus 4:9 (Pym 65, 5925). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .Vav, .Tav],
    [.Yod, .Samekh, .Yod, .Resh, .Nun, .He]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 65 ∧ verseTotal .Hebrew v0_58 = 5925 := ⟨rfl, rfl⟩

/-- Leviticus 4:10 (Pym 42, 2482). -/
def v0_59 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Mem, .Shin, .Vav, .Resh],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 42 ∧ verseTotal .Hebrew v0_59 = 2482 := ⟨rfl, rfl⟩

/-- Leviticus 4:11 (Pym 42, 3858). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Vav, .Resh],
    [.He, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Resh, .Ayin, .Yod, .Vav],
    [.Vav, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Vav]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 42 ∧ verseTotal .Hebrew v0_60 = 3858 := ⟨rfl, rfl⟩

/-- Leviticus 4:12 (Pym 72, 5444). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Pe, .KafFinal],
    [.He, .Dalet, .Shin, .NunFinal],
    [.Vav, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .KafFinal],
    [.He, .Dalet, .Shin, .NunFinal],
    [.Yod, .Shin, .Resh, .PeFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 72 ∧ verseTotal .Hebrew v0_61 = 5444 := ⟨rfl, rfl⟩

/-- Leviticus 4:13 (Pym 68, 5316). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Gimel, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Qof, .He, .Lamed],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Het, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Vav, .Alef, .Shin, .Mem, .Vav]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 68 ∧ verseTotal .Hebrew v0_62 = 5316 := ⟨rfl, rfl⟩

/-- Leviticus 4:14 (Pym 65, 3518). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Vav, .Dalet, .Ayin, .He],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.He, .Qof, .He, .Lamed],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 65 ∧ verseTotal .Hebrew v0_63 = 3518 := ⟨rfl, rfl⟩

/-- Leviticus 4:15 (Pym 53, 3140). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .Kaf, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 53 ∧ verseTotal .Hebrew v0_64 = 3140 := ⟨rfl, rfl⟩

/-- Leviticus 4:16 (Pym 29, 1023). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Shin, .Yod, .Het],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 29 ∧ verseTotal .Hebrew v0_65 = 1023 := ⟨rfl, rfl⟩

/-- Leviticus 4:17 (Pym 48, 2512). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Bet, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Vav, .He, .Zayin, .He],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Pe, .Resh, .Kaf, .Tav]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 48 ∧ verseTotal .Hebrew v0_66 = 2512 := ⟨rfl, rfl⟩

/-- Leviticus 4:18 (Pym 81, 5212). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 81 ∧ verseTotal .Hebrew v0_67 = 5212 := ⟨rfl, rfl⟩

/-- Leviticus 4:19 (Pym 29, 1296). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet, .Vav],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 29 ∧ verseTotal .Hebrew v0_68 = 1296 := ⟨rfl, rfl⟩

/-- Leviticus 4:20 (Pym 50, 3571). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .Pe, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 50 ∧ verseTotal .Hebrew v0_69 = 3571 := ⟨rfl, rfl⟩

/-- Leviticus 4:21 (Pym 58, 5024). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Qof, .He, .Lamed],
    [.He, .Vav, .Alef]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 58 ∧ verseTotal .Hebrew v0_70 = 5024 := ⟨rfl, rfl⟩

/-- Leviticus 4:22 (Pym 54, 4411). -/
def v0_71 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .Alef],
    [.Yod, .Het, .Tet, .Alef],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Vav, .Alef, .Shin, .MemFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 54 ∧ verseTotal .Hebrew v0_71 = 4411 := ⟨rfl, rfl⟩

/-- Leviticus 4:23 (Pym 50, 3296). -/
def v0_72 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.He, .Vav, .Dalet, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Bet, .He],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 50 ∧ verseTotal .Hebrew v0_72 = 3296 := ⟨rfl, rfl⟩

/-- Leviticus 4:24 (Pym 57, 4215). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 57 ∧ verseTotal .Hebrew v0_73 = 4215 := ⟨rfl, rfl⟩

/-- Leviticus 4:25 (Pym 64, 3570). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 64 ∧ verseTotal .Hebrew v0_74 = 3570 := ⟨rfl, rfl⟩

/-- Leviticus 4:26 (Pym 58, 2557). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet, .Vav],
    [.Yod, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Kaf, .Het, .Lamed, .Bet],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 58 ∧ verseTotal .Hebrew v0_75 = 2557 := ⟨rfl, rfl⟩

/-- Leviticus 4:27 (Pym 57, 5565). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Alef, .Het, .Tav],
    [.Tav, .Het, .Tet, .Alef],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Mem, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Ayin, .Shin, .Tav, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Vav, .Alef, .Shin, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 57 ∧ verseTotal .Hebrew v0_76 = 5565 := ⟨rfl, rfl⟩

/-- Leviticus 4:28 (Pym 62, 4266). -/
def v0_77 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.He, .Vav, .Dalet, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Shin, .Ayin, .Yod, .Resh, .Tav],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Nun, .Qof, .Bet, .He],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 62 ∧ verseTotal .Hebrew v0_77 = 4266 := ⟨rfl, rfl⟩

/-- Leviticus 4:29 (Pym 39, 3016). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 39 ∧ verseTotal .Hebrew v0_78 = 3016 := ⟨rfl, rfl⟩

/-- Leviticus 4:30 (Pym 59, 3096). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .Mem, .He],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Mem, .He],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 59 ∧ verseTotal .Hebrew v0_79 = 3096 := ⟨rfl, rfl⟩

/-- Leviticus 4:31 (Pym 84, 3745). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet, .He],
    [.Yod, .Samekh, .Yod, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Vav, .Samekh, .Resh],
    [.Het, .Lamed, .Bet],
    [.Mem, .Ayin, .Lamed],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 84 ∧ verseTotal .Hebrew v0_80 = 3745 := ⟨rfl, rfl⟩

/-- Leviticus 4:32 (Pym 35, 1928). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .Bet, .Shin],
    [.Yod, .Bet, .Yod, .Alef],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Nun, .Qof, .Bet, .He],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Yod, .Bet, .Yod, .Alef, .Nun, .He]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 35 ∧ verseTotal .Hebrew v0_81 = 1928 := ⟨rfl, rfl⟩

/-- Leviticus 4:33 (Pym 49, 4275). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav, .He],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 49 ∧ verseTotal .Hebrew v0_82 = 4275 := ⟨rfl, rfl⟩

/-- Leviticus 4:34 (Pym 63, 3514). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Mem, .He],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 63 ∧ verseTotal .Hebrew v0_83 = 3514 := ⟨rfl, rfl⟩

/-- Leviticus 4:35 (Pym 98, 5518). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet, .He],
    [.Yod, .Samekh, .Yod, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Vav, .Samekh, .Resh],
    [.Het, .Lamed, .Bet],
    [.He, .Kaf, .Shin, .Bet],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 98 ∧ verseTotal .Hebrew v0_84 = 5518 := ⟨rfl, rfl⟩

/-- Leviticus 5:1 (Pym 54, 2467). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Het, .Tet, .Alef],
    [.Vav, .Shin, .Mem, .Ayin, .He],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Dalet],
    [.Alef, .Vav],
    [.Resh, .Alef, .He],
    [.Alef, .Vav],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .MemFinal],
    [.Lamed, .Vav, .Alef],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Vav, .Nun, .Shin, .Alef],
    [.Ayin, .Vav, .Nun, .Vav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 54 ∧ verseTotal .Hebrew v0_85 = 2467 := ⟨rfl, rfl⟩

/-- Leviticus 5:2 (Pym 82, 4764). -/
def v0_86 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Tet, .Mem, .Alef],
    [.Alef, .Vav],
    [.Bet, .Nun, .Bet, .Lamed, .Tav],
    [.Het, .Yod, .He],
    [.Tet, .Mem, .Alef, .He],
    [.Alef, .Vav],
    [.Bet, .Nun, .Bet, .Lamed, .Tav],
    [.Bet, .He, .Mem, .He],
    [.Tet, .Mem, .Alef, .He],
    [.Alef, .Vav],
    [.Bet, .Nun, .Bet, .Lamed, .Tav],
    [.Shin, .Resh, .TsadiFinal],
    [.Tet, .Mem, .Alef],
    [.Vav, .Nun, .Ayin, .Lamed, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Tet, .Mem, .Alef],
    [.Vav, .Alef, .Shin, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 82 ∧ verseTotal .Hebrew v0_86 = 4764 := ⟨rfl, rfl⟩

/-- Leviticus 5:3 (Pym 52, 2502). -/
def v0_87 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Tet, .Mem, .Alef, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tet, .Mem, .Alef],
    [.Bet, .He],
    [.Vav, .Nun, .Ayin, .Lamed, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Shin, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 52 ∧ verseTotal .Hebrew v0_87 = 2502 := ⟨rfl, rfl⟩

/-- Leviticus 5:4 (Pym 80, 4819). -/
def v0_88 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Lamed, .Bet, .Tet, .Alef],
    [.Bet, .Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Ayin],
    [.Alef, .Vav],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Tet, .Alef],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Nun, .Ayin, .Lamed, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Lamed, .Alef, .Het, .Tav],
    [.Mem, .Alef, .Lamed, .He]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 80 ∧ verseTotal .Hebrew v0_88 = 4819 := ⟨rfl, rfl⟩

/-- Leviticus 5:5 (Pym 34, 1982). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Shin, .MemFinal],
    [.Lamed, .Alef, .Het, .Tav],
    [.Mem, .Alef, .Lamed, .He],
    [.Vav, .He, .Tav, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 34 ∧ verseTotal .Hebrew v0_89 = 1982 := ⟨rfl, rfl⟩

/-- Leviticus 5:6 (Pym 77, 5119). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Nun, .Qof, .Bet, .He],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Kaf, .Shin, .Bet, .He],
    [.Alef, .Vav],
    [.Shin, .Ayin, .Yod, .Resh, .Tav],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Vav]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 77 ∧ verseTotal .Hebrew v0_90 = 5119 := ⟨rfl, rfl⟩

/-- Leviticus 5:7 (Pym 73, 4722). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Yod, .Ayin],
    [.Yod, .Dalet, .Vav],
    [.Dalet, .Yod],
    [.Shin, .He],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Shin, .Tav, .Yod],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 73 ∧ verseTotal .Hebrew v0_91 = 4722 := ⟨rfl, rfl⟩

/-- Leviticus 5:8 (Pym 62, 4460). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Vav, .Mem, .Lamed, .Qof],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Mem, .Mem, .Vav, .Lamed],
    [.Ayin, .Resh, .Pe, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Dalet, .Yod, .Lamed]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 62 ∧ verseTotal .Hebrew v0_92 = 4460 := ⟨rfl, rfl⟩

/-- Leviticus 5:9 (Pym 53, 2358). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .He],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Qof, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh],
    [.Bet, .Dalet, .MemFinal],
    [.Yod, .Mem, .Tsadi, .He],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 53 ∧ verseTotal .Hebrew v0_93 = 2358 := ⟨rfl, rfl⟩

/-- Leviticus 5:10 (Pym 50, 3386). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Lamed, .He],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 50 ∧ verseTotal .Hebrew v0_94 = 3386 := ⟨rfl, rfl⟩

/-- Leviticus 5:11 (Pym 104, 8101). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Ayin, .Shin, .Yod, .Resh, .Tav],
    [.He, .Alef, .Pe, .He],
    [.Samekh, .Lamed, .Tav],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Bet, .Nun, .He],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Yod, .Alef]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 104 ∧ verseTotal .Hebrew v0_95 = 8101 := ⟨rfl, rfl⟩

/-- Leviticus 5:12 (Pym 68, 3202). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Qof, .Mem, .TsadiFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Mem, .Lamed, .Vav, .Alef],
    [.Qof, .Mem, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Kaf, .Resh, .Tav, .He],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 68 ∧ verseTotal .Hebrew v0_96 = 3202 := ⟨rfl, rfl⟩

/-- Leviticus 5:13 (Pym 54, 2914). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Mem, .Alef, .Het, .Tav],
    [.Mem, .Alef, .Lamed, .He],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Kaf, .Mem, .Nun, .Het, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 54 ∧ verseTotal .Hebrew v0_97 = 2914 := ⟨rfl, rfl⟩

/-- Leviticus 5:14 (Pym 18, 895). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 18 ∧ verseTotal .Hebrew v0_98 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 5:15 (Pym 85, 5721). -/
def v0_99 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Mem, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Vav, .Het, .Tet, .Alef, .He],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Lamed],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Bet, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef, .Shin, .MemFinal]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 85 ∧ verseTotal .Hebrew v0_99 = 5721 := ⟨rfl, rfl⟩

/-- Leviticus 5:16 (Pym 75, 5357). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Yod, .Shin, .Tav, .Vav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Kaf, .He, .NunFinal],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Shin, .MemFinal],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 75 ∧ verseTotal .Hebrew v0_100 = 5357 := ⟨rfl, rfl⟩

/-- Leviticus 5:17 (Pym 60, 5091). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Het, .Tet, .Alef],
    [.Vav, .Ayin, .Shin, .Tav, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Ayin, .Vav, .Nun, .Vav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 60 ∧ verseTotal .Hebrew v0_101 = 5091 := ⟨rfl, rfl⟩

/-- Leviticus 5:18 (Pym 74, 4029). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Yod, .Lamed],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Bet, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Lamed, .Alef, .Shin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Gimel, .Gimel, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Gimel, .Gimel],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 74 ∧ verseTotal .Hebrew v0_102 = 4029 := ⟨rfl, rfl⟩

/-- Leviticus 5:19 (Pym 17, 1091). -/
def v0_103 : VerseOf .Hebrew := [
    [.Alef, .Shin, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .MemFinal],
    [.Alef, .Shin, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 17 ∧ verseTotal .Hebrew v0_103 = 1091 := ⟨rfl, rfl⟩

/-- Leviticus 5:20 (Pym 18, 895). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 18 ∧ verseTotal .Hebrew v0_104 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 5:21 (Pym 66, 4923). -/
def v0_105 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Het, .Tet, .Alef],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Het, .Shin],
    [.Bet, .Ayin, .Mem, .Yod, .Tav, .Vav],
    [.Bet, .Pe, .Qof, .Dalet, .Vav, .NunFinal],
    [.Alef, .Vav],
    [.Bet, .Tav, .Shin, .Vav, .Mem, .Tav],
    [.Yod, .Dalet],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Zayin, .Lamed],
    [.Alef, .Vav],
    [.Ayin, .Shin, .Qof],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod, .Tav, .Vav]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 66 ∧ verseTotal .Hebrew v0_105 = 4923 := ⟨rfl, rfl⟩

/-- Leviticus 5:22 (Pym 52, 3264). -/
def v0_106 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Mem, .Tsadi, .Alef],
    [.Alef, .Bet, .Dalet, .He],
    [.Vav, .Kaf, .Het, .Shin],
    [.Bet, .He],
    [.Vav, .Nun, .Shin, .Bet, .Ayin],
    [.Ayin, .Lamed],
    [.Shin, .Qof, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Het, .Tet, .Alef],
    [.Bet, .He, .Nun, .He]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 52 ∧ verseTotal .Hebrew v0_106 = 3264 := ⟨rfl, rfl⟩

/-- Leviticus 5:23 (Pym 81, 6407). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Het, .Tet, .Alef],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Gimel, .Zayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Zayin, .Lamed],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Shin, .Qof],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Qof],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Qof, .Dalet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .Vav],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 81 ∧ verseTotal .Hebrew v0_107 = 6407 := ⟨rfl, rfl⟩

/-- Leviticus 5:24 (Pym 69, 5954). -/
def v0_108 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Het, .Mem, .Shin, .Tav, .Yod, .Vav],
    [.Yod, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .Vav],
    [.Yod, .Tav, .Nun, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Mem, .Tav, .Vav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 69 ∧ verseTotal .Hebrew v0_108 = 5954 := ⟨rfl, rfl⟩

/-- Leviticus 5:25 (Pym 44, 2394). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Mem, .Vav],
    [.Yod, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Lamed],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Bet, .Ayin, .Resh, .Kaf, .KafFinal],
    [.Lamed, .Alef, .Shin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 44 ∧ verseTotal .Hebrew v0_109 = 2394 := ⟨rfl, rfl⟩

/-- Leviticus 5:26 (Pym 49, 2756). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Shin, .Mem, .He],
    [.Bet, .He]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 49 ∧ verseTotal .Hebrew v0_110 = 2756 := ⟨rfl, rfl⟩

/-- Leviticus 6:1 (Pym 18, 895). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 18 ∧ verseTotal .Hebrew v0_111 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 6:2 (Pym 78, 4960). -/
def v0_112 : VerseOf .Hebrew := [
    [.Tsadi, .Vav],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.He, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Mem, .Vav, .Qof, .Dalet, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Alef, .Shin],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Tav, .Vav, .Qof, .Dalet],
    [.Bet, .Vav]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 78 ∧ verseTotal .Hebrew v0_112 = 4960 := ⟨rfl, rfl⟩

/-- Leviticus 6:3 (Pym 77, 5103). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Shin],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .Vav],
    [.Bet, .Dalet],
    [.Vav, .Mem, .Kaf, .Nun, .Samekh, .Yod],
    [.Bet, .Dalet],
    [.Yod, .Lamed, .Bet, .Shin],
    [.Ayin, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 77 ∧ verseTotal .Hebrew v0_113 = 5103 := ⟨rfl, rfl⟩

/-- Leviticus 6:4 (Pym 58, 3100). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Shin, .Tet],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Lamed, .Bet, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Dalet, .Shin, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 58 ∧ verseTotal .Hebrew v0_114 = 3100 := ⟨rfl, rfl⟩

/-- Leviticus 6:5 (Pym 79, 4182). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Shin],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Tav, .Vav, .Qof, .Dalet],
    [.Bet, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He],
    [.Vav, .Bet, .Ayin, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Resh, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Het, .Lamed, .Bet, .Yod],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 79 ∧ verseTotal .Hebrew v0_115 = 4182 := ⟨rfl, rfl⟩

/-- Leviticus 6:6 (Pym 23, 1885). -/
def v0_116 : VerseOf .Hebrew := [
    [.Alef, .Shin],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Tav, .Vav, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 23 ∧ verseTotal .Hebrew v0_116 = 1885 := ⟨rfl, rfl⟩

/-- Leviticus 6:7 (Pym 45, 2988). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Tav, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 45 ∧ verseTotal .Hebrew v0_117 = 2988 := ⟨rfl, rfl⟩

/-- Leviticus 6:8 (Pym 78, 4347). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Bet, .Qof, .Mem, .Tsadi, .Vav],
    [.Mem, .Samekh, .Lamed, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Mem, .Shin, .Mem, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Bet, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Zayin, .Kaf, .Resh, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 78 ∧ verseTotal .Hebrew v0_118 = 4347 := ⟨rfl, rfl⟩

/-- Leviticus 6:9 (Pym 58, 3706). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh, .Tav],
    [.Mem, .Mem, .Nun, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav, .He]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 58 ∧ verseTotal .Hebrew v0_119 = 3706 := ⟨rfl, rfl⟩

/-- Leviticus 6:10 (Pym 45, 4125). -/
def v0_120 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Pe, .He],
    [.Het, .Mem, .TsadiFinal],
    [.Het, .Lamed, .Qof, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Alef, .Shin, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Kaf, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Kaf, .Alef, .Shin, .MemFinal]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 45 ∧ verseTotal .Hebrew v0_120 = 4125 := ⟨rfl, rfl⟩

/-- Leviticus 6:11 (Pym 55, 3143). -/
def v0_121 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .He, .MemFinal],
    [.Yod, .Qof, .Dalet, .Shin]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 55 ∧ verseTotal .Hebrew v0_121 = 3143 := ⟨rfl, rfl⟩

/-- Leviticus 6:12 (Pym 18, 895). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 18 ∧ verseTotal .Hebrew v0_122 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 6:13 (Pym 81, 6205). -/
def v0_123 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Shin, .Yod, .Resh, .Tav],
    [.He, .Alef, .Pe, .He],
    [.Samekh, .Lamed, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Mem, .Het, .Tsadi, .Yod, .Tav, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Mem, .Het, .Tsadi, .Yod, .Tav, .He],
    [.Bet, .Ayin, .Resh, .Bet]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 81 ∧ verseTotal .Hebrew v0_123 = 6205 := ⟨rfl, rfl⟩

/-- Leviticus 6:14 (Pym 55, 5487). -/
def v0_124 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Het, .Bet, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Resh, .Bet, .Kaf, .Tav],
    [.Tav, .Bet, .Yod, .Alef, .Nun, .He],
    [.Tav, .Pe, .Yod, .Nun, .Yod],
    [.Mem, .Nun, .Het, .Tav],
    [.Pe, .Tav, .Yod, .MemFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 55 ∧ verseTotal .Hebrew v0_124 = 5487 := ⟨rfl, rfl⟩

/-- Leviticus 6:15 (Pym 46, 3281). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Shin, .Yod, .Het],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Mem, .Bet, .Nun, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Tav, .Qof, .Tet, .Resh]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 46 ∧ verseTotal .Hebrew v0_125 = 3281 := ⟨rfl, rfl⟩

/-- Leviticus 6:16 (Pym 24, 1621). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Nun, .Het, .Tav],
    [.Kaf, .He, .NunFinal],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 24 ∧ verseTotal .Hebrew v0_126 = 1621 := ⟨rfl, rfl⟩

/-- Leviticus 6:17 (Pym 18, 895). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 18 ∧ verseTotal .Hebrew v0_127 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 6:18 (Pym 76, 6428). -/
def v0_128 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Het, .Tet],
    [.He, .Ayin, .Lamed, .He],
    [.Tav, .Shin, .Het, .Tet],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 76 ∧ verseTotal .Hebrew v0_128 = 6428 := ⟨rfl, rfl⟩

/-- Leviticus 6:19 (Pym 41, 2164). -/
def v0_129 : VerseOf .Hebrew := [
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Het, .Tet, .Alef],
    [.Alef, .Tav, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 41 ∧ verseTotal .Hebrew v0_129 = 2164 := ⟨rfl, rfl⟩

/-- Leviticus 6:20 (Pym 56, 4001). -/
def v0_130 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Bet, .Shin, .Resh, .He],
    [.Yod, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Zayin, .He],
    [.Mem, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.He, .Bet, .Gimel, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Zayin, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Tav, .Kaf, .Bet, .Samekh],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 56 ∧ verseTotal .Hebrew v0_130 = 4001 := ⟨rfl, rfl⟩

/-- Leviticus 6:21 (Pym 47, 4364). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Shin, .Lamed],
    [.Bet, .Vav],
    [.Yod, .Shin, .Bet, .Resh],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Bet, .Shin, .Lamed, .He],
    [.Vav, .Mem, .Resh, .Qof],
    [.Vav, .Shin, .Tet, .PeFinal],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 47 ∧ verseTotal .Hebrew v0_131 = 4364 := ⟨rfl, rfl⟩

/-- Leviticus 6:22 (Pym 29, 1741). -/
def v0_132 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .He],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 29 ∧ verseTotal .Hebrew v0_132 = 1741 := ⟨rfl, rfl⟩

/-- Leviticus 6:23 (Pym 48, 3771). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Bet, .Alef],
    [.Mem, .Dalet, .Mem, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Alef, .Shin],
    [.Tav, .Shin, .Resh, .PeFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 48 ∧ verseTotal .Hebrew v0_133 = 3771 := ⟨rfl, rfl⟩

/-- Leviticus 7:1 (Pym 23, 2636). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Alef, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 23 ∧ verseTotal .Hebrew v0_134 = 2636 := ⟨rfl, rfl⟩

/-- Leviticus 7:2 (Pym 51, 3623). -/
def v0_135 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Het, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Yod, .Shin, .Het, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Yod, .Zayin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 51 ∧ verseTotal .Hebrew v0_135 = 3623 := ⟨rfl, rfl⟩

/-- Leviticus 7:3 (Pym 43, 2703). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet, .Vav],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Bet]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 43 ∧ verseTotal .Hebrew v0_136 = 2703 := ⟨rfl, rfl⟩

/-- Leviticus 7:4 (Pym 64, 5919). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Yod, .Samekh, .Yod, .Resh, .Nun, .He]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 64 ∧ verseTotal .Hebrew v0_137 = 5919 := ⟨rfl, rfl⟩

/-- Leviticus 7:5 (Pym 33, 1633). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 33 ∧ verseTotal .Hebrew v0_138 = 1633 := ⟨rfl, rfl⟩

/-- Leviticus 7:6 (Pym 41, 2050). -/
def v0_139 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 41 ∧ verseTotal .Hebrew v0_139 = 2050 := ⟨rfl, rfl⟩

/-- Leviticus 7:7 (Pym 38, 2859). -/
def v0_140 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Tet, .Alef, .Tav],
    [.Kaf, .Alef, .Shin, .MemFinal],
    [.Tav, .Vav, .Resh, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .He, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Bet, .Vav],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 38 ∧ verseTotal .Hebrew v0_140 = 2859 := ⟨rfl, rfl⟩

/-- Leviticus 7:8 (Pym 44, 3030). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Tav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Vav, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 44 ∧ verseTotal .Hebrew v0_141 = 3030 := ⟨rfl, rfl⟩

/-- Leviticus 7:9 (Pym 58, 5115). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Nun, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Pe, .He],
    [.Bet, .Tav, .Nun, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Ayin, .Shin, .He],
    [.Bet, .Mem, .Resh, .Het, .Shin, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Bet, .Tav],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .He],
    [.Lamed, .Vav],
    [.Tav, .He, .Yod, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 58 ∧ verseTotal .Hebrew v0_142 = 5115 := ⟨rfl, rfl⟩

/-- Leviticus 7:10 (Pym 43, 2019). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Het, .Resh, .Bet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Alef, .Het, .Yod, .Vav]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 43 ∧ verseTotal .Hebrew v0_143 = 2019 := ⟨rfl, rfl⟩

/-- Leviticus 7:11 (Pym 30, 2741). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 30 ∧ verseTotal .Hebrew v0_144 = 2741 := ⟨rfl, rfl⟩

/-- Leviticus 7:12 (Pym 88, 7842). -/
def v0_145 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.Tav, .Vav, .Dalet, .He],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Nun, .Vav],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Zayin, .Bet, .Het],
    [.He, .Tav, .Vav, .Dalet, .He],
    [.Het, .Lamed, .Vav, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Resh, .Qof, .Yod, .Qof, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Mem, .Shin, .Het, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Samekh, .Lamed, .Tav],
    [.Mem, .Resh, .Bet, .Kaf, .Tav],
    [.Het, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 88 ∧ verseTotal .Hebrew v0_145 = 7842 := ⟨rfl, rfl⟩

/-- Leviticus 7:13 (Pym 35, 2747). -/
def v0_146 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Het, .Lamed, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Het, .Mem, .TsadiFinal],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Zayin, .Bet, .Het],
    [.Tav, .Vav, .Dalet, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .Vav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 35 ∧ verseTotal .Hebrew v0_146 = 2747 := ⟨rfl, rfl⟩

/-- Leviticus 7:14 (Pym 54, 2974). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.He, .Zayin, .Resh, .Qof],
    [.Alef, .Tav],
    [.Dalet, .MemFinal],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 54 ∧ verseTotal .Hebrew v0_147 = 2974 := ⟨rfl, rfl⟩

/-- Leviticus 7:15 (Pym 44, 2819). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Resh],
    [.Zayin, .Bet, .Het],
    [.Tav, .Vav, .Dalet, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Yod, .Het],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 44 ∧ verseTotal .Hebrew v0_148 = 2819 := ⟨rfl, rfl⟩

/-- Leviticus 7:16 (Pym 60, 3168). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Dalet, .Resh],
    [.Alef, .Vav],
    [.Nun, .Dalet, .Bet, .He],
    [.Zayin, .Bet, .Het],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 60 ∧ verseTotal .Hebrew v0_149 = 3168 := ⟨rfl, rfl⟩

/-- Leviticus 7:17 (Pym 31, 2837). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Mem, .Bet, .Shin, .Resh],
    [.He, .Zayin, .Bet, .Het],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Bet, .Alef, .Shin],
    [.Yod, .Shin, .Resh, .PeFinal]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 31 ∧ verseTotal .Hebrew v0_150 = 2837 := ⟨rfl, rfl⟩

/-- Leviticus 7:18 (Pym 85, 5323). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Alef, .Kaf, .Lamed],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Mem, .Bet, .Shin, .Resh],
    [.Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Tsadi, .He],
    [.He, .Mem, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Het, .Shin, .Bet],
    [.Lamed, .Vav],
    [.Pe, .Gimel, .Vav, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Vav, .He, .Nun, .Pe, .Shin],
    [.He, .Alef, .Kaf, .Lamed, .Tav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Vav, .Nun, .He],
    [.Tav, .Shin, .Alef]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 85 ∧ verseTotal .Hebrew v0_151 = 5323 := ⟨rfl, rfl⟩

/-- Leviticus 7:19 (Pym 48, 3530). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Alef, .Shin],
    [.Yod, .Shin, .Resh, .PeFinal],
    [.Vav, .He, .Bet, .Shin, .Resh],
    [.Kaf, .Lamed],
    [.Tet, .He, .Vav, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 48 ∧ verseTotal .Hebrew v0_152 = 3530 := ⟨rfl, rfl⟩

/-- Leviticus 7:20 (Pym 62, 4810). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Tet, .Mem, .Alef, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .He]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 62 ∧ verseTotal .Hebrew v0_153 = 4810 := ⟨rfl, rfl⟩

/-- Leviticus 7:21 (Pym 89, 5149). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef],
    [.Bet, .Tet, .Mem, .Alef, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Tet, .Mem, .Alef, .He],
    [.Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Qof, .TsadiFinal],
    [.Tet, .Mem, .Alef],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Mem, .Bet, .Shin, .Resh],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .He]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 89 ∧ verseTotal .Hebrew v0_154 = 5149 := ⟨rfl, rfl⟩

/-- Leviticus 7:22 (Pym 18, 895). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 18 ∧ verseTotal .Hebrew v0_155 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 7:23 (Pym 39, 2606). -/
def v0_156 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Shin, .Vav, .Resh],
    [.Vav, .Kaf, .Shin, .Bet],
    [.Vav, .Ayin, .Zayin],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 39 ∧ verseTotal .Hebrew v0_156 = 2606 := ⟨rfl, rfl⟩

/-- Leviticus 7:24 (Pym 40, 1584). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Bet],
    [.Nun, .Bet, .Lamed, .He],
    [.Vav, .Het, .Lamed, .Bet],
    [.Tet, .Resh, .Pe, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .He, .Vav]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 40 ∧ verseTotal .Hebrew v0_157 = 1584 := ⟨rfl, rfl⟩

/-- Leviticus 7:25 (Pym 57, 3375). -/
def v0_158 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Mem, .Mem, .Nun, .He],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .Alef, .Kaf, .Lamed, .Tav],
    [.Mem, .Ayin, .Mem, .Yod, .He]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 57 ∧ verseTotal .Hebrew v0_158 = 3375 := ⟨rfl, rfl⟩

/-- Leviticus 7:26 (Pym 33, 1732). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 33 ∧ verseTotal .Hebrew v0_159 = 1732 := ⟨rfl, rfl⟩

/-- Leviticus 7:27 (Pym 35, 2824). -/
def v0_160 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .He]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 35 ∧ verseTotal .Hebrew v0_160 = 2824 := ⟨rfl, rfl⟩

/-- Leviticus 7:28 (Pym 18, 895). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 18 ∧ verseTotal .Hebrew v0_161 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 7:29 (Pym 63, 3609). -/
def v0_162 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Mem, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .Vav]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 63 ∧ verseTotal .Hebrew v0_162 = 3609 := ⟨rfl, rfl⟩

/-- Leviticus 7:30 (Pym 65, 3641). -/
def v0_163 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .Vav],
    [.Tav, .Bet, .Yod, .Alef, .Yod, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Ayin, .Lamed],
    [.He, .Het, .Zayin, .He],
    [.Yod, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Zayin, .He],
    [.Lamed, .He, .Nun, .Yod, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 65 ∧ verseTotal .Hebrew v0_163 = 3641 := ⟨rfl, rfl⟩

/-- Leviticus 7:31 (Pym 41, 1364). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Het, .Zayin, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 41 ∧ verseTotal .Hebrew v0_164 = 1364 := ⟨rfl, rfl⟩

/-- Leviticus 7:32 (Pym 35, 3047). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Qof],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 35 ∧ verseTotal .Hebrew v0_165 = 3047 := ⟨rfl, rfl⟩

/-- Leviticus 7:33 (Pym 49, 3139). -/
def v0_166 : VerseOf .Hebrew := [
    [.He, .Mem, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Dalet, .MemFinal],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Shin, .Vav, .Qof],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Lamed, .Mem, .Nun, .He]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 49 ∧ verseTotal .Hebrew v0_166 = 3139 := ⟨rfl, rfl⟩

/-- Leviticus 7:34 (Pym 92, 7246). -/
def v0_167 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Het, .Zayin, .He],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Qof],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 92 ∧ verseTotal .Hebrew v0_167 = 7246 := ⟨rfl, rfl⟩

/-- Leviticus 7:35 (Pym 49, 3588). -/
def v0_168 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Mem, .Shin, .Het, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Mem, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 49 ∧ verseTotal .Hebrew v0_168 = 3588 := ⟨rfl, rfl⟩

/-- Leviticus 7:36 (Pym 50, 4758). -/
def v0_169 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Shin, .Het, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 50 ∧ verseTotal .Hebrew v0_169 = 4758 := ⟨rfl, rfl⟩

/-- Leviticus 7:37 (Pym 47, 2764). -/
def v0_170 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Lamed, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Lamed, .Alef, .Shin, .MemFinal],
    [.Vav, .Lamed, .Mem, .Lamed, .Vav, .Alef, .Yod, .MemFinal],
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 47 ∧ verseTotal .Hebrew v0_170 = 2764 := ⟨rfl, rfl⟩

/-- Leviticus 7:38 (Pym 69, 4864). -/
def v0_171 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Vav, .Tav, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 69 ∧ verseTotal .Hebrew v0_171 = 4864 := ⟨rfl, rfl⟩

/-- Leviticus 8:1 (Pym 18, 895). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 18 ∧ verseTotal .Hebrew v0_172 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 8:2 (Pym 70, 6284). -/
def v0_173 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Samekh, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Tav]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 70 ∧ verseTotal .Hebrew v0_173 = 6284 := ⟨rfl, rfl⟩

/-- Leviticus 8:3 (Pym 25, 1356). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.He, .Qof, .He, .Lamed],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 25 ∧ verseTotal .Hebrew v0_174 = 1356 := ⟨rfl, rfl⟩

/-- Leviticus 8:4 (Pym 42, 3086). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Tav, .Qof, .He, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 42 ∧ verseTotal .Hebrew v0_175 = 3086 := ⟨rfl, rfl⟩

/-- Leviticus 8:5 (Pym 35, 2374). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 35 ∧ verseTotal .Hebrew v0_176 = 2374 := ⟨rfl, rfl⟩

/-- Leviticus 8:6 (Pym 33, 2642). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Het, .TsadiFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 33 ∧ verseTotal .Hebrew v0_177 = 2642 := ⟨rfl, rfl⟩

/-- Leviticus 8:7 (Pym 82, 6121). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Tav, .Nun, .Tav],
    [.Vav, .Yod, .Het, .Gimel, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Tet],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Vav, .Yod, .Het, .Gimel, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Het, .Shin, .Bet],
    [.He, .Alef, .Pe, .Dalet],
    [.Vav, .Yod, .Alef, .Pe, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 82 ∧ verseTotal .Hebrew v0_178 = 6121 := ⟨rfl, rfl⟩

/-- Leviticus 8:8 (Pym 40, 3661). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Het, .Shin, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 40 ∧ verseTotal .Hebrew v0_179 = 3661 := ⟨rfl, rfl⟩

/-- Leviticus 8:9 (Pym 71, 6073). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Yod, .TsadiFinal],
    [.He, .Zayin, .He, .Bet],
    [.Nun, .Zayin, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 71 ∧ verseTotal .Hebrew v0_180 = 6073 := ⟨rfl, rfl⟩

/-- Leviticus 8:10 (Pym 47, 4625). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Yod, .Mem, .Shin, .Het],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 47 ∧ verseTotal .Hebrew v0_181 = 4625 := ⟨rfl, rfl⟩

/-- Leviticus 8:11 (Pym 61, 3882). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Shin, .Het],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Nun, .Vav],
    [.Lamed, .Qof, .Dalet, .Shin, .MemFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 61 ∧ verseTotal .Hebrew v0_182 = 3882 := ⟨rfl, rfl⟩

/-- Leviticus 8:12 (Pym 35, 3062). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Mem, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Qof, .Dalet, .Shin, .Vav]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 35 ∧ verseTotal .Hebrew v0_183 = 3062 := ⟨rfl, rfl⟩

/-- Leviticus 8:13 (Pym 69, 5686). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Lamed, .Bet, .Shin, .MemFinal],
    [.Kaf, .Tav, .Nun, .Tav],
    [.Vav, .Yod, .Het, .Gimel, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Bet, .Nun, .Tet],
    [.Vav, .Yod, .Het, .Bet, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 69 ∧ verseTotal .Hebrew v0_184 = 5686 := ⟨rfl, rfl⟩

/-- Leviticus 8:14 (Pym 46, 3663). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Tav],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Yod, .Samekh, .Mem, .KafFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 46 ∧ verseTotal .Hebrew v0_185 = 3663 := ⟨rfl, rfl⟩

/-- Leviticus 8:15 (Pym 90, 5084). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Vav, .Yod, .Het, .Tet, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Yod, .Tsadi, .Qof],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Dalet, .Shin, .He, .Vav],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 90 ∧ verseTotal .Hebrew v0_186 = 5084 := ⟨rfl, rfl⟩

/-- Leviticus 8:16 (Pym 65, 5797). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh, .Tav],
    [.He, .Kaf, .Bet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet, .He, .NunFinal],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Mem, .Shin, .He],
    [.He, .Mem, .Zayin, .Bet, .Het, .He]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 65 ∧ verseTotal .Hebrew v0_187 = 5797 := ⟨rfl, rfl⟩

/-- Leviticus 8:17 (Pym 57, 5837). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Shin, .Vav],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 57 ∧ verseTotal .Hebrew v0_188 = 5837 := ⟨rfl, rfl⟩

/-- Leviticus 8:18 (Pym 45, 2459). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Alef, .Yod, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Samekh, .Mem, .Kaf, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Alef, .Yod, .Lamed]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 45 ∧ verseTotal .Hebrew v0_189 = 2459 := ⟨rfl, rfl⟩

/-- Leviticus 8:19 (Pym 29, 1687). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Vav, .Yod, .Zayin, .Resh, .Qof],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 29 ∧ verseTotal .Hebrew v0_190 = 1687 := ⟨rfl, rfl⟩

/-- Leviticus 8:20 (Pym 46, 4608). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Nun, .Tav, .Het],
    [.Lamed, .Nun, .Tav, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Tav, .Het, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Dalet, .Resh]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 46 ∧ verseTotal .Hebrew v0_191 = 4608 := ⟨rfl, rfl⟩

/-- Leviticus 8:21 (Pym 86, 5299). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Resh, .Ayin, .Yod, .MemFinal],
    [.Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Yod, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 86 ∧ verseTotal .Hebrew v0_192 = 5299 := ⟨rfl, rfl⟩

/-- Leviticus 8:22 (Pym 55, 2886). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.He, .Shin, .Nun, .Yod],
    [.Alef, .Yod, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Mem, .Kaf, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Alef, .Yod, .Lamed]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 55 ∧ verseTotal .Hebrew v0_193 = 2886 := ⟨rfl, rfl⟩

/-- Leviticus 8:23 (Pym 70, 4378). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Mem, .Dalet, .Mem, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 70 ∧ verseTotal .Hebrew v0_194 = 4378 := ⟨rfl, rfl⟩

/-- Leviticus 8:24 (Pym 97, 6213). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Resh, .Gimel, .Lamed, .MemFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .Zayin, .Resh, .Qof],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 97 ∧ verseTotal .Hebrew v0_195 = 6213 := ⟨rfl, rfl⟩

/-- Leviticus 8:25 (Pym 77, 6898). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh, .Tav],
    [.He, .Kaf, .Bet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Qof],
    [.He, .Yod, .Mem, .Yod, .NunFinal]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 77 ∧ verseTotal .Hebrew v0_196 = 6898 := ⟨rfl, rfl⟩

/-- Leviticus 8:26 (Pym 76, 5422). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Samekh, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Het],
    [.Het, .Lamed, .Tav],
    [.Mem, .Tsadi, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Het, .Lamed, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Mem, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Resh, .Qof, .Yod, .Qof],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Vav, .Qof],
    [.He, .Yod, .Mem, .Yod, .NunFinal]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 76 ∧ verseTotal .Hebrew v0_197 = 5422 := ⟨rfl, rfl⟩

/-- Leviticus 8:27 (Pym 48, 2996). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Nun, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 48 ∧ verseTotal .Hebrew v0_198 = 2996 := ⟨rfl, rfl⟩

/-- Leviticus 8:28 (Pym 61, 2671). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 61 ∧ verseTotal .Hebrew v0_199 = 2671 := ⟨rfl, rfl⟩

/-- Leviticus 8:29 (Pym 70, 3920). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Het, .Zayin, .He],
    [.Vav, .Yod, .Nun, .Yod, .Pe, .He, .Vav],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Yod, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .He],
    [.He, .Yod, .He],
    [.Lamed, .Mem, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 70 ∧ verseTotal .Hebrew v0_200 = 3920 := ⟨rfl, rfl⟩

/-- Leviticus 8:30 (Pym 108, 6222). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Mem, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Zayin],
    [.Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 108 ∧ verseTotal .Hebrew v0_201 = 6222 := ⟨rfl, rfl⟩

/-- Leviticus 8:31 (Pym 99, 7013). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Shin, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Samekh, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed, .He, .Vav]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 99 ∧ verseTotal .Hebrew v0_202 = 7013 := ⟨rfl, rfl⟩

/-- Leviticus 8:32 (Pym 23, 2546). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Bet, .Shin, .Resh],
    [.Vav, .Bet, .Lamed, .Het, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Tav, .Shin, .Resh, .Pe, .Vav]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 23 ∧ verseTotal .Hebrew v0_203 = 2546 := ⟨rfl, rfl⟩

/-- Leviticus 8:33 (Pym 64, 4350). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Mem, .Lamed, .Alef, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 64 ∧ verseTotal .Hebrew v0_204 = 4350 := ⟨rfl, rfl⟩

/-- Leviticus 8:34 (Pym 34, 2398). -/
def v0_205 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 34 ∧ verseTotal .Hebrew v0_205 = 2398 := ⟨rfl, rfl⟩

/-- Leviticus 8:35 (Pym 66, 6305). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Tav, .Shin, .Bet, .Vav],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 66 ∧ verseTotal .Hebrew v0_206 = 6305 := ⟨rfl, rfl⟩

/-- Leviticus 8:36 (Pym 39, 2417). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 39 ∧ verseTotal .Hebrew v0_207 = 2417 := ⟨rfl, rfl⟩

/-- Leviticus 9:1 (Pym 42, 2284). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 42 ∧ verseTotal .Hebrew v0_208 = 2284 := ⟨rfl, rfl⟩

/-- Leviticus 9:2 (Pym 54, 2828). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Ayin, .Gimel, .Lamed],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Vav, .He, .Qof, .Resh, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 54 ∧ verseTotal .Hebrew v0_209 = 2828 := ⟨rfl, rfl⟩

/-- Leviticus 9:3 (Pym 58, 4305). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Het, .Vav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Ayin, .Gimel, .Lamed],
    [.Vav, .Kaf, .Bet, .Shin],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 58 ∧ verseTotal .Hebrew v0_210 = 4305 := ⟨rfl, rfl⟩

/-- Leviticus 9:4 (Pym 59, 2300). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Lamed, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 59 ∧ verseTotal .Hebrew v0_211 = 2300 := ⟨rfl, rfl⟩

/-- Leviticus 9:5 (Pym 54, 2595). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 54 ∧ verseTotal .Hebrew v0_212 = 2595 := ⟨rfl, rfl⟩

/-- Leviticus 9:6 (Pym 45, 2605). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 45 ∧ verseTotal .Hebrew v0_213 = 2605 := ⟨rfl, rfl⟩

/-- Leviticus 9:7 (Pym 89, 6349). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Het, .Tet, .Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Tav, .KafFinal],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet, .KafFinal],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 89 ∧ verseTotal .Hebrew v0_214 = 6349 := ⟨rfl, rfl⟩

/-- Leviticus 9:8 (Pym 36, 2464). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Gimel, .Lamed],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 36 ∧ verseTotal .Hebrew v0_215 = 2464 := ⟨rfl, rfl⟩

/-- Leviticus 9:9 (Pym 71, 3624). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tet, .Bet, .Lamed],
    [.Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Bet, .Dalet, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Yod, .Tsadi, .Qof],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 71 ∧ verseTotal .Hebrew v0_216 = 3624 := ⟨rfl, rfl⟩

/-- Leviticus 9:10 (Pym 63, 5165). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Tav],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Bet, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 63 ∧ verseTotal .Hebrew v0_217 = 5165 := ⟨rfl, rfl⟩

/-- Leviticus 9:11 (Pym 29, 2762). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Vav, .Resh],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 29 ∧ verseTotal .Hebrew v0_218 = 2762 := ⟨rfl, rfl⟩

/-- Leviticus 9:12 (Pym 51, 2382). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Yod, .Zayin, .Resh, .Qof, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 51 ∧ verseTotal .Hebrew v0_219 = 2382 := ⟨rfl, rfl⟩

/-- Leviticus 9:13 (Pym 42, 2619). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.He, .Mem, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Nun, .Tav, .Het, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 42 ∧ verseTotal .Hebrew v0_220 = 2619 := ⟨rfl, rfl⟩

/-- Leviticus 9:14 (Pym 37, 2376). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.He, .Mem, .Zayin, .Bet, .Het, .He]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 37 ∧ verseTotal .Hebrew v0_221 = 2376 := ⟨rfl, rfl⟩

/-- Leviticus 9:15 (Pym 55, 4321). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Het, .Tet, .He, .Vav],
    [.Vav, .Yod, .Het, .Tet, .Alef, .He, .Vav],
    [.Kaf, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 55 ∧ verseTotal .Hebrew v0_222 = 4321 := ⟨rfl, rfl⟩

/-- Leviticus 9:16 (Pym 21, 1669). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 21 ∧ verseTotal .Hebrew v0_223 = 1669 := ⟨rfl, rfl⟩

/-- Leviticus 9:17 (Pym 47, 2525). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Kaf, .Pe, .Vav],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Bet, .Qof, .Resh]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 47 ∧ verseTotal .Hebrew v0_224 = 2525 := ⟨rfl, rfl⟩

/-- Leviticus 9:18 (Pym 73, 4319). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Zayin, .Resh, .Qof, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 73 ∧ verseTotal .Hebrew v0_225 = 4319 := ⟨rfl, rfl⟩

/-- Leviticus 9:19 (Pym 48, 2950). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Vav, .Resh],
    [.Vav, .Mem, .NunFinal],
    [.He, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Lamed, .Yod, .He],
    [.Vav, .He, .Mem, .Kaf, .Samekh, .He],
    [.Vav, .He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Yod, .Tav, .Resh, .Tav],
    [.He, .Kaf, .Bet, .Dalet]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 48 ∧ verseTotal .Hebrew v0_226 = 2950 := ⟨rfl, rfl⟩

/-- Leviticus 9:20 (Pym 38, 1881). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Zayin, .Vav, .Tav],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.He, .Het, .Lamed, .Bet, .Yod, .MemFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 38 ∧ verseTotal .Hebrew v0_227 = 1881 := ⟨rfl, rfl⟩

/-- Leviticus 9:21 (Pym 50, 3866). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Zayin, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Qof],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.He, .Nun, .Yod, .PeFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 50 ∧ verseTotal .Hebrew v0_228 = 3866 := ⟨rfl, rfl⟩

/-- Leviticus 9:22 (Pym 49, 3418). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Ayin, .Shin, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Vav, .He, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 49 ∧ verseTotal .Hebrew v0_229 = 3418 := ⟨rfl, rfl⟩

/-- Leviticus 9:23 (Pym 56, 2157). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 56 ∧ verseTotal .Hebrew v0_230 = 2157 := ⟨rfl, rfl⟩

/-- Leviticus 9:24 (Pym 68, 3737). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Resh, .Nun, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 68 ∧ verseTotal .Hebrew v0_231 = 3737 := ⟨rfl, rfl⟩

/-- Leviticus 10:1 (Pym 84, 5833). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Het, .Tav, .Tav, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .He, .NunFinal],
    [.Alef, .Shin],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Qof, .Tet, .Resh, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin],
    [.Zayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 84 ∧ verseTotal .Hebrew v0_232 = 5833 := ⟨rfl, rfl⟩

/-- Leviticus 10:2 (Pym 37, 2596). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 37 ∧ verseTotal .Hebrew v0_233 = 2596 := ⟨rfl, rfl⟩

/-- Leviticus 10:3 (Pym 63, 3378). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Alef, .Qof, .Dalet, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Kaf, .Bet, .Dalet],
    [.Vav, .Yod, .Dalet, .MemFinal],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 63 ∧ verseTotal .Hebrew v0_234 = 3378 := ⟨rfl, rfl⟩

/-- Leviticus 10:4 (Pym 81, 4532). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .Tsadi, .Pe, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Dalet, .Dalet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Qof, .Resh, .Bet, .Vav],
    [.Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 81 ∧ verseTotal .Hebrew v0_235 = 4532 := ⟨rfl, rfl⟩

/-- Leviticus 10:5 (Pym 38, 2973). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .MemFinal],
    [.Bet, .Kaf, .Tav, .Nun, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 38 ∧ verseTotal .Hebrew v0_236 = 2973 := ⟨rfl, rfl⟩

/-- Leviticus 10:6 (Pym 116, 8815). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Lamed, .Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Resh, .Alef, .Shin, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Resh, .Ayin, .Vav],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Resh, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tav, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Yod, .Qof, .Tsadi, .PeFinal],
    [.Vav, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Bet, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Resh, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Resh, .PeFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 116 ∧ verseTotal .Hebrew v0_237 = 8815 := ⟨rfl, rfl⟩

/-- Leviticus 10:7 (Pym 54, 4521). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef, .Vav],
    [.Pe, .NunFinal],
    [.Tav, .Mem, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.Mem, .Shin, .Het, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 54 ∧ verseTotal .Hebrew v0_238 = 4521 := ⟨rfl, rfl⟩

/-- Leviticus 10:8 (Pym 19, 806). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 19 ∧ verseTotal .Hebrew v0_239 = 806 := ⟨rfl, rfl⟩

/-- Leviticus 10:9 (Pym 58, 5135). -/
def v0_240 : VerseOf .Hebrew := [
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Bet, .Alef, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tav, .Vav],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 58 ∧ verseTotal .Hebrew v0_240 = 5135 := ⟨rfl, rfl⟩

/-- Leviticus 10:10 (Pym 38, 1085). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Bet, .Dalet, .Yod, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Het, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Tet, .Mem, .Alef],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Tet, .He, .Vav, .Resh]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 38 ∧ verseTotal .Hebrew v0_241 = 1085 := ⟨rfl, rfl⟩

/-- Leviticus 10:11 (Pym 46, 3445). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Vav, .Resh, .Tav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 46 ∧ verseTotal .Hebrew v0_242 = 3445 := ⟨rfl, rfl⟩

/-- Leviticus 10:12 (Pym 96, 6414). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.He, .Nun, .Vav, .Tav, .Resh, .Tav],
    [.Mem, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav, .He],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 96 ∧ verseTotal .Hebrew v0_243 = 6414 := ⟨rfl, rfl⟩

/-- Leviticus 10:13 (Pym 49, 2854). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Het, .Qof, .KafFinal],
    [.Vav, .Het, .Qof],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 49 ∧ verseTotal .Hebrew v0_244 = 2854 := ⟨rfl, rfl⟩

/-- Leviticus 10:14 (Pym 88, 6620). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Zayin, .He],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Qof],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Het, .Qof, .KafFinal],
    [.Vav, .Het, .Qof],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 88 ∧ verseTotal .Hebrew v0_245 = 6620 := ⟨rfl, rfl⟩

/-- Leviticus 10:15 (Pym 86, 4628). -/
def v0_246 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Qof],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Vav, .Het, .Zayin, .He],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Yod],
    [.He, .Het, .Lamed, .Bet, .Yod, .MemFinal],
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .He, .Nun, .Yod, .PeFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 86 ∧ verseTotal .Hebrew v0_246 = 4628 := ⟨rfl, rfl⟩

/-- Leviticus 10:16 (Pym 65, 6150). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Dalet, .Resh, .Shin],
    [.Dalet, .Resh, .Shin],
    [.Mem, .Shin, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Resh, .PeFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 65 ∧ verseTotal .Hebrew v0_247 = 6150 := ⟨rfl, rfl⟩

/-- Leviticus 10:17 (Pym 80, 5988). -/
def v0_248 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Tav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 80 ∧ verseTotal .Hebrew v0_248 = 5988 := ⟨rfl, rfl⟩

/-- Leviticus 10:18 (Pym 49, 3538). -/
def v0_249 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Vav, .Bet, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Pe, .Nun, .Yod, .Mem, .He],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav, .He],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 49 ∧ verseTotal .Hebrew v0_249 = 3538 := ⟨rfl, rfl⟩

/-- Leviticus 10:19 (Pym 90, 5674). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Qof, .Resh, .Alef, .Nun, .He],
    [.Alef, .Tav, .Yod],
    [.Kaf, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 90 ∧ verseTotal .Hebrew v0_250 = 5674 := ⟨rfl, rfl⟩

/-- Leviticus 10:20 (Pym 19, 956). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 19 ∧ verseTotal .Hebrew v0_251 = 956 := ⟨rfl, rfl⟩

/-- Leviticus 11:1 (Pym 29, 1264). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 29 ∧ verseTotal .Hebrew v0_252 = 1264 := ⟨rfl, rfl⟩

/-- Leviticus 11:2 (Pym 50, 3555). -/
def v0_253 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .Alef, .Tav],
    [.He, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 50 ∧ verseTotal .Hebrew v0_253 = 3555 := ⟨rfl, rfl⟩

/-- Leviticus 11:3 (Pym 43, 4846). -/
def v0_254 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Pe, .Resh, .Samekh, .Tav],
    [.Pe, .Resh, .Samekh, .He],
    [.Vav, .Shin, .Samekh, .Ayin, .Tav],
    [.Shin, .Samekh, .Ayin],
    [.Pe, .Resh, .Samekh, .Tav],
    [.Mem, .Ayin, .Lamed, .Tav],
    [.Gimel, .Resh, .He],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Alef, .Tav, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 43 ∧ verseTotal .Hebrew v0_254 = 4846 := ⟨rfl, rfl⟩

/-- Leviticus 11:4 (Pym 77, 4005). -/
def v0_255 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed, .Yod],
    [.He, .Gimel, .Resh, .He],
    [.Vav, .Mem, .Mem, .Pe, .Resh, .Yod, .Samekh, .Yod],
    [.He, .Pe, .Resh, .Samekh, .He],
    [.Alef, .Tav],
    [.He, .Gimel, .Mem, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.Gimel, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Pe, .Resh, .Samekh, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Mem, .Pe, .Resh, .Yod, .Samekh],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 77 ∧ verseTotal .Hebrew v0_255 = 4005 := ⟨rfl, rfl⟩

/-- Leviticus 11:5 (Pym 40, 2131). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Pe, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.Gimel, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Pe, .Resh, .Samekh, .He],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Resh, .Yod, .Samekh],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 40 ∧ verseTotal .Hebrew v0_256 = 2131 := ⟨rfl, rfl⟩

/-- Leviticus 11:6 (Pym 44, 2754). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Nun, .Bet, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .Tav],
    [.Gimel, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Pe, .Resh, .Samekh, .He],
    [.Lamed, .Alef],
    [.He, .Pe, .Resh, .Yod, .Samekh, .He],
    [.Tet, .Mem, .Alef, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 44 ∧ verseTotal .Hebrew v0_257 = 2754 := ⟨rfl, rfl⟩

/-- Leviticus 11:7 (Pym 54, 3247). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Zayin, .Yod, .Resh],
    [.Kaf, .Yod],
    [.Mem, .Pe, .Resh, .Yod, .Samekh],
    [.Pe, .Resh, .Samekh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Samekh, .Ayin],
    [.Shin, .Samekh, .Ayin],
    [.Pe, .Resh, .Samekh, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Gimel, .Resh, .He],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Resh],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 54 ∧ verseTotal .Hebrew v0_258 = 3247 := ⟨rfl, rfl⟩

/-- Leviticus 11:8 (Pym 35, 2345). -/
def v0_259 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Shin, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Bet, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Ayin, .Vav],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 35 ∧ verseTotal .Hebrew v0_259 = 2345 := ⟨rfl, rfl⟩

/-- Leviticus 11:9 (Pym 61, 4984). -/
def v0_260 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Samekh, .Nun, .Pe, .Yod, .Resh],
    [.Vav, .Qof, .Shin, .Qof, .Shin, .Tav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 61 ∧ verseTotal .Hebrew v0_260 = 4984 := ⟨rfl, rfl⟩

/-- Leviticus 11:10 (Pym 70, 5055). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Samekh, .Nun, .Pe, .Yod, .Resh],
    [.Vav, .Qof, .Shin, .Qof, .Shin, .Tav],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Resh, .TsadiFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.He, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Shin, .Qof, .TsadiFinal],
    [.He, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 70 ∧ verseTotal .Hebrew v0_261 = 5055 := ⟨rfl, rfl⟩

/-- Leviticus 11:11 (Pym 36, 3512). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Qof, .TsadiFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Bet, .Shin, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Tav, .Shin, .Qof, .Tsadi, .Vav]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 36 ∧ verseTotal .Hebrew v0_262 = 3512 := ⟨rfl, rfl⟩

/-- Leviticus 11:12 (Pym 34, 2938). -/
def v0_263 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Samekh, .Nun, .Pe, .Yod, .Resh],
    [.Vav, .Qof, .Shin, .Qof, .Shin, .Tav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Shin, .Qof, .TsadiFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 34 ∧ verseTotal .Hebrew v0_263 = 2938 := ⟨rfl, rfl⟩

/-- Leviticus 11:13 (Pym 51, 4485). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Tav, .Shin, .Qof, .Tsadi, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .Qof, .TsadiFinal],
    [.He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Shin, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh, .Samekh],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Zayin, .Nun, .Yod, .He]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 51 ∧ verseTotal .Hebrew v0_264 = 4485 := ⟨rfl, rfl⟩

/-- Leviticus 11:14 (Pym 19, 985). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Alef, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 19 ∧ verseTotal .Hebrew v0_265 = 985 := ⟨rfl, rfl⟩

/-- Leviticus 11:15 (Pym 12, 859). -/
def v0_266 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Bet],
    [.Lamed, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 12 ∧ verseTotal .Hebrew v0_266 = 859 := ⟨rfl, rfl⟩

/-- Leviticus 11:16 (Pym 37, 3362). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav],
    [.He, .Yod, .Ayin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Het, .Mem, .Samekh],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Het, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .TsadiFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 37 ∧ verseTotal .Hebrew v0_267 = 3362 := ⟨rfl, rfl⟩

/-- Leviticus 11:17 (Pym 23, 2118). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Vav, .Samekh],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Nun, .Shin, .Vav, .PeFinal]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 23 ∧ verseTotal .Hebrew v0_268 = 2118 := ⟨rfl, rfl⟩

/-- Leviticus 11:18 (Pym 23, 3175). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Nun, .Shin, .Mem, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Het, .MemFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 23 ∧ verseTotal .Hebrew v0_269 = 3175 := ⟨rfl, rfl⟩

/-- Leviticus 11:19 (Pym 37, 2308). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Samekh, .Yod, .Dalet, .He],
    [.He, .Alef, .Nun, .Pe, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Vav, .Kaf, .Yod, .Pe, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Tet, .Lamed, .PeFinal]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 37 ∧ verseTotal .Hebrew v0_270 = 2308 := ⟨rfl, rfl⟩

/-- Leviticus 11:20 (Pym 28, 1826). -/
def v0_271 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Shin, .Resh, .TsadiFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.He, .He, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Shin, .Qof, .TsadiFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 28 ∧ verseTotal .Hebrew v0_271 = 1826 := ⟨rfl, rfl⟩

/-- Leviticus 11:21 (Pym 64, 4629). -/
def v0_272 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Resh, .TsadiFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.He, .He, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Lamed, .Nun, .Tav, .Resh],
    [.Bet, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 64 ∧ verseTotal .Hebrew v0_272 = 4629 := ⟨rfl, rfl⟩

/-- Leviticus 11:22 (Pym 66, 3842). -/
def v0_273 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Mem, .He, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Bet, .He],
    [.Lamed, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Resh, .Gimel, .Lamed],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Gimel, .Bet],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 66 ∧ verseTotal .Hebrew v0_273 = 3842 := ⟨rfl, rfl⟩

/-- Leviticus 11:23 (Pym 33, 2492). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .TsadiFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Shin, .Qof, .TsadiFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 33 ∧ verseTotal .Hebrew v0_274 = 2492 := ⟨rfl, rfl⟩

/-- Leviticus 11:24 (Pym 32, 1641). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Lamed, .He],
    [.Tav, .Tet, .Mem, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 32 ∧ verseTotal .Hebrew v0_275 = 1641 := ⟨rfl, rfl⟩

/-- Leviticus 11:25 (Pym 32, 1498). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Alef],
    [.Mem, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 32 ∧ verseTotal .Hebrew v0_276 = 1498 := ⟨rfl, rfl⟩

/-- Leviticus 11:26 (Pym 72, 4152). -/
def v0_277 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Mem, .Pe, .Resh, .Samekh, .Tav],
    [.Pe, .Resh, .Samekh, .He],
    [.Vav, .Shin, .Samekh, .Ayin],
    [.Alef, .Yod, .Nun, .Nun, .He],
    [.Shin, .Samekh, .Ayin, .Tav],
    [.Vav, .Gimel, .Resh, .He],
    [.Alef, .Yod, .Nun, .Nun, .He],
    [.Mem, .Ayin, .Lamed, .He],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .He, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 72 ∧ verseTotal .Hebrew v0_277 = 4152 := ⟨rfl, rfl⟩

/-- Leviticus 11:27 (Pym 63, 2594). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Het, .Yod, .He],
    [.He, .He, .Lamed, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 63 ∧ verseTotal .Hebrew v0_278 = 2594 := ⟨rfl, rfl⟩

/-- Leviticus 11:28 (Pym 42, 2049). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 42 ∧ verseTotal .Hebrew v0_279 = 2049 := ⟨rfl, rfl⟩

/-- Leviticus 11:29 (Pym 44, 2340). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Tet, .Mem, .Alef],
    [.Bet, .Shin, .Resh, .TsadiFinal],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Lamed, .Dalet],
    [.Vav, .He, .Ayin, .Kaf, .Bet, .Resh],
    [.Vav, .He, .Tsadi, .Bet],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 44 ∧ verseTotal .Hebrew v0_280 = 2340 := ⟨rfl, rfl⟩

/-- Leviticus 11:30 (Pym 28, 1531). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Qof, .He],
    [.Vav, .He, .Kaf, .Het],
    [.Vav, .He, .Lamed, .Tet, .Alef, .He],
    [.Vav, .He, .Het, .Mem, .Tet],
    [.Vav, .He, .Tav, .Nun, .Shin, .Mem, .Tav]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 28 ∧ verseTotal .Hebrew v0_281 = 1531 := ⟨rfl, rfl⟩

/-- Leviticus 11:31 (Pym 42, 1996). -/
def v0_282 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .He, .MemFinal],
    [.Bet, .Mem, .Tav, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 42 ∧ verseTotal .Hebrew v0_282 = 1996 := ⟨rfl, rfl⟩

/-- Leviticus 11:32 (Pym 88, 4313). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .He, .MemFinal],
    [.Bet, .Mem, .Tav, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef],
    [.Mem, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .TsadiFinal],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.Ayin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Shin, .Qof],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .He, .MemFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Yod, .Vav, .Bet, .Alef],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 88 ∧ verseTotal .Hebrew v0_283 = 4313 := ⟨rfl, rfl⟩

/-- Leviticus 11:33 (Pym 47, 4159). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Lamed],
    [.Mem, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .Vav],
    [.Yod, .Tet, .Mem, .Alef],
    [.Vav, .Alef, .Tav, .Vav],
    [.Tav, .Shin, .Bet, .Resh, .Vav]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 47 ∧ verseTotal .Hebrew v0_284 = 4159 := ⟨rfl, rfl⟩

/-- Leviticus 11:34 (Pym 56, 3383). -/
def v0_285 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Shin, .Qof, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Tav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 56 ∧ verseTotal .Hebrew v0_285 = 3383 := ⟨rfl, rfl⟩

/-- Leviticus 11:35 (Pym 56, 3229). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Lamed],
    [.Mem, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Tet, .Mem, .Alef],
    [.Tav, .Nun, .Vav, .Resh],
    [.Vav, .Kaf, .Yod, .Resh, .Yod, .MemFinal],
    [.Yod, .Tav, .TsadiFinal],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 56 ∧ verseTotal .Hebrew v0_286 = 3229 := ⟨rfl, rfl⟩

/-- Leviticus 11:36 (Pym 39, 1609). -/
def v0_287 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Vav, .Bet, .Vav, .Resh],
    [.Mem, .Qof, .Vav, .He],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Nun, .Gimel, .Ayin],
    [.Bet, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 39 ∧ verseTotal .Hebrew v0_287 = 1609 := ⟨rfl, rfl⟩

/-- Leviticus 11:37 (Pym 37, 2448). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Pe, .Lamed],
    [.Mem, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Zayin, .Resh, .Ayin],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 37 ∧ verseTotal .Hebrew v0_288 = 2448 := ⟨rfl, rfl⟩

/-- Leviticus 11:38 (Pym 37, 1959). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Mem, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 37 ∧ verseTotal .Hebrew v0_289 = 1959 := ⟨rfl, rfl⟩

/-- Leviticus 11:39 (Pym 48, 2360). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Mem, .Vav, .Tav],
    [.Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Nun, .Bet, .Lamed, .Tav, .He],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 48 ∧ verseTotal .Hebrew v0_290 = 2360 := ⟨rfl, rfl⟩

/-- Leviticus 11:40 (Pym 61, 2887). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Kaf, .Lamed],
    [.Mem, .Nun, .Bet, .Lamed, .Tav, .He],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .He, .Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .He],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 61 ∧ verseTotal .Hebrew v0_291 = 2887 := ⟨rfl, rfl⟩

/-- Leviticus 11:41 (Pym 29, 2236). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Qof, .TsadiFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 29 ∧ verseTotal .Hebrew v0_292 = 2236 := ⟨rfl, rfl⟩

/-- Leviticus 11:42 (Pym 70, 4181). -/
def v0_293 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Het, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Mem, .Resh, .Bet, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Qof, .TsadiFinal],
    [.He, .MemFinal]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 70 ∧ verseTotal .Hebrew v0_293 = 4181 := ⟨rfl, rfl⟩

/-- Leviticus 11:43 (Pym 46, 4597). -/
def v0_294 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Qof, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tet, .Mem, .Alef, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .Nun, .Tet, .Mem, .Tav, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 46 ∧ verseTotal .Hebrew v0_294 = 4597 := ⟨rfl, rfl⟩

/-- Leviticus 11:44 (Pym 77, 6286). -/
def v0_295 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Tav, .Qof, .Dalet, .Shin, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.He, .Resh, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 77 ∧ verseTotal .Hebrew v0_295 = 6286 := ⟨rfl, rfl⟩

/-- Leviticus 11:45 (Pym 60, 3516). -/
def v0_296 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 60 ∧ verseTotal .Hebrew v0_296 = 3516 := ⟨rfl, rfl⟩

/-- Leviticus 11:46 (Pym 54, 5096). -/
def v0_297 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .He, .Ayin, .Vav, .PeFinal],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.He, .Het, .Yod, .He],
    [.He, .Resh, .Mem, .Shin, .Tav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.He, .Shin, .Resh, .Tsadi, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 54 ∧ verseTotal .Hebrew v0_297 = 5096 := ⟨rfl, rfl⟩

/-- Leviticus 11:47 (Pym 52, 2166). -/
def v0_298 : VerseOf .Hebrew := [
    [.Lamed, .He, .Bet, .Dalet, .Yod, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Tet, .Mem, .Alef],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Tet, .He, .Resh],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Het, .Yod, .He],
    [.He, .Nun, .Alef, .Kaf, .Lamed, .Tav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 52 ∧ verseTotal .Hebrew v0_298 = 2166 := ⟨rfl, rfl⟩

/-- Leviticus 12:1 (Pym 18, 895). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 18 ∧ verseTotal .Hebrew v0_299 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 12:2 (Pym 63, 4748). -/
def v0_300 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Tav, .Zayin, .Resh, .Yod, .Ayin],
    [.Vav, .Yod, .Lamed, .Dalet, .He],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Tet, .Mem, .Alef, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Nun, .Dalet, .Tav],
    [.Dalet, .Vav, .Tav, .He],
    [.Tav, .Tet, .Mem, .Alef]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 63 ∧ verseTotal .Hebrew v0_300 = 4748 := ⟨rfl, rfl⟩

/-- Leviticus 12:3 (Pym 23, 1773). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Yod, .Mem, .Vav, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Resh, .Lamed, .Tav, .Vav]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 23 ∧ verseTotal .Hebrew v0_301 = 1773 := ⟨rfl, rfl⟩

/-- Leviticus 12:4 (Pym 66, 5559). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet],
    [.Bet, .Dalet, .Mem, .Yod],
    [.Tet, .He, .Resh, .He],
    [.Bet, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Ayin],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Tet, .He, .Resh, .He]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 66 ∧ verseTotal .Hebrew v0_302 = 5559 := ⟨rfl, rfl⟩

/-- Leviticus 12:5 (Pym 53, 4493). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Qof, .Bet, .He],
    [.Tav, .Lamed, .Dalet],
    [.Vav, .Tet, .Mem, .Alef, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Nun, .Dalet, .Tav, .He],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Dalet, .Mem, .Yod],
    [.Tet, .He, .Resh, .He]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 53 ∧ verseTotal .Hebrew v0_303 = 4493 := ⟨rfl, rfl⟩

/-- Leviticus 12:6 (Pym 72, 4927). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Lamed, .Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Tet, .He, .Resh, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Vav],
    [.Lamed, .Bet, .Tav],
    [.Tav, .Bet, .Yod, .Alef],
    [.Kaf, .Bet, .Shin],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Vav, .Bet, .NunFinal],
    [.Yod, .Vav, .Nun, .He],
    [.Alef, .Vav],
    [.Tav, .Resh],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 72 ∧ verseTotal .Hebrew v0_304 = 4927 := ⟨rfl, rfl⟩

/-- Leviticus 12:7 (Pym 59, 3924). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Tet, .He, .Resh, .He],
    [.Mem, .Mem, .Qof, .Resh],
    [.Dalet, .Mem, .Yod, .He],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Tav],
    [.Lamed, .Zayin, .Kaf, .Resh],
    [.Alef, .Vav],
    [.Lamed, .Nun, .Qof, .Bet, .He]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 59 ∧ verseTotal .Hebrew v0_305 = 3924 := ⟨rfl, rfl⟩

/-- Leviticus 12:8 (Pym 73, 4297). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Yod, .Dalet, .He],
    [.Dalet, .Yod],
    [.Shin, .He],
    [.Vav, .Lamed, .Qof, .Het, .He],
    [.Shin, .Tav, .Yod],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Tet, .He, .Resh, .He]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 73 ∧ verseTotal .Hebrew v0_306 = 4297 := ⟨rfl, rfl⟩

/-- Leviticus 13:1 (Pym 25, 1188). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 25 ∧ verseTotal .Hebrew v0_307 = 1188 := ⟨rfl, rfl⟩

/-- Leviticus 13:2 (Pym 85, 5162). -/
def v0_308 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Shin, .Alef, .Tav],
    [.Alef, .Vav],
    [.Samekh, .Pe, .Het, .Tav],
    [.Alef, .Vav],
    [.Bet, .He, .Resh, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Lamed, .Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Vav, .He, .Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 85 ∧ verseTotal .Hebrew v0_308 = 5162 := ⟨rfl, rfl⟩

/-- Leviticus 13:3 (Pym 82, 5564). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Ayin, .Vav, .Resh],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Gimel, .Ayin],
    [.He, .Pe, .KafFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Ayin, .Mem, .Qof],
    [.Mem, .Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .Resh, .Alef, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 82 ∧ verseTotal .Hebrew v0_309 = 5564 := ⟨rfl, rfl⟩

/-- Leviticus 13:4 (Pym 76, 4997). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .He, .Resh, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Ayin, .Mem, .Qof],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Alef, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Vav, .Shin, .Ayin, .Resh, .He],
    [.Lamed, .Alef],
    [.He, .Pe, .KafFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 76 ∧ verseTotal .Hebrew v0_310 = 4997 := ⟨rfl, rfl⟩

/-- Leviticus 13:5 (Pym 72, 4033). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .He, .Nun, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 72 ∧ verseTotal .Hebrew v0_311 = 4033 := ⟨rfl, rfl⟩

/-- Leviticus 13:6 (Pym 80, 4209). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .He, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Samekh, .Pe, .Het, .Tav],
    [.He, .Yod, .Alef],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 80 ∧ verseTotal .Hebrew v0_312 = 4209 := ⟨rfl, rfl⟩

/-- Leviticus 13:7 (Pym 56, 4813). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Pe, .Shin, .He],
    [.Tav, .Pe, .Shin, .He],
    [.He, .Mem, .Samekh, .Pe, .Het, .Tav],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Tet, .He, .Resh, .Tav, .Vav],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 56 ∧ verseTotal .Hebrew v0_313 = 4813 := ⟨rfl, rfl⟩

/-- Leviticus 13:8 (Pym 42, 2928). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Pe, .Shin, .Tav, .He],
    [.He, .Mem, .Samekh, .Pe, .Het, .Tav],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Tet, .Mem, .Alef, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 42 ∧ verseTotal .Hebrew v0_314 = 2928 := ⟨rfl, rfl⟩

/-- Leviticus 13:9 (Pym 28, 1511). -/
def v0_315 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 28 ∧ verseTotal .Hebrew v0_315 = 1511 := ⟨rfl, rfl⟩

/-- Leviticus 13:10 (Pym 51, 3895). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Alef, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .He, .Yod, .Alef],
    [.He, .Pe, .Kaf, .He],
    [.Shin, .Ayin, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Mem, .Het, .Yod, .Tav],
    [.Bet, .Shin, .Resh],
    [.Het, .Yod],
    [.Bet, .Shin, .Alef, .Tav]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 51 ∧ verseTotal .Hebrew v0_316 = 3895 := ⟨rfl, rfl⟩

/-- Leviticus 13:11 (Pym 45, 2958). -/
def v0_317 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Nun, .Vav, .Shin, .Nun, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Tet, .Mem, .Alef, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Gimel, .Resh, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 45 ∧ verseTotal .Hebrew v0_317 = 2958 := ⟨rfl, rfl⟩

/-- Leviticus 13:12 (Pym 69, 5605). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Pe, .Resh, .Vav, .Het],
    [.Tav, .Pe, .Resh, .Het],
    [.He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Kaf, .Samekh, .Tav, .He],
    [.He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Resh],
    [.He, .Nun, .Gimel, .Ayin],
    [.Mem, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Resh, .Alef, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 69 ∧ verseTotal .Hebrew v0_318 = 5605 := ⟨rfl, rfl⟩

/-- Leviticus 13:13 (Pym 55, 3791). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Samekh, .Tav, .He],
    [.He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Tet, .He, .Resh],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Kaf, .Lamed, .Vav],
    [.He, .Pe, .KafFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 55 ∧ verseTotal .Hebrew v0_319 = 3791 := ⟨rfl, rfl⟩

/-- Leviticus 13:14 (Pym 21, 1264). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Vav],
    [.Bet, .Shin, .Resh],
    [.Het, .Yod],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 21 ∧ verseTotal .Hebrew v0_320 = 1264 := ⟨rfl, rfl⟩

/-- Leviticus 13:15 (Pym 42, 2649). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.He, .Het, .Yod],
    [.Vav, .Tet, .Mem, .Alef, .Vav],
    [.He, .Bet, .Shin, .Resh],
    [.He, .Het, .Yod],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 42 ∧ verseTotal .Hebrew v0_321 = 2649 := ⟨rfl, rfl⟩

/-- Leviticus 13:16 (Pym 33, 1278). -/
def v0_322 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Vav, .Bet],
    [.He, .Bet, .Shin, .Resh],
    [.He, .Het, .Yod],
    [.Vav, .Nun, .He, .Pe, .KafFinal],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 33 ∧ verseTotal .Hebrew v0_322 = 1278 := ⟨rfl, rfl⟩

/-- Leviticus 13:17 (Pym 46, 1820). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Nun, .He, .Pe, .KafFinal],
    [.He, .Nun, .Gimel, .Ayin],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Vav, .Tet, .He, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 46 ∧ verseTotal .Hebrew v0_323 = 1820 := ⟨rfl, rfl⟩

/-- Leviticus 13:18 (Pym 25, 1559). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Bet, .Ayin, .Resh, .Vav],
    [.Shin, .Het, .Yod, .NunFinal],
    [.Vav, .Nun, .Resh, .Pe, .Alef]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 25 ∧ verseTotal .Hebrew v0_324 = 1559 := ⟨rfl, rfl⟩

/-- Leviticus 13:19 (Pym 48, 2938). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Shin, .Het, .Yod, .NunFinal],
    [.Shin, .Alef, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.Alef, .Vav],
    [.Bet, .He, .Resh, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.Alef, .Dalet, .Mem, .Dalet, .Mem, .Tav],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 48 ∧ verseTotal .Hebrew v0_325 = 2938 := ⟨rfl, rfl⟩

/-- Leviticus 13:20 (Pym 64, 3853). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Resh, .Alef, .He],
    [.Shin, .Pe, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Vav, .Shin, .Ayin, .Resh, .He],
    [.He, .Pe, .KafFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Tet, .Mem, .Alef, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Shin, .Het, .Yod, .NunFinal],
    [.Pe, .Resh, .Het, .He]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 64 ∧ verseTotal .Hebrew v0_326 = 3853 := ⟨rfl, rfl⟩

/-- Leviticus 13:21 (Pym 69, 3381). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Resh, .Alef, .Nun, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He],
    [.Shin, .Ayin, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Shin, .Pe, .Lamed, .He],
    [.Alef, .Yod, .Nun, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Vav, .He, .Yod, .Alef],
    [.Kaf, .He, .He],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 69 ∧ verseTotal .Hebrew v0_327 = 3381 := ⟨rfl, rfl⟩

/-- Leviticus 13:22 (Pym 31, 2173). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Pe, .Shin, .He],
    [.Tav, .Pe, .Shin, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Tet, .Mem, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Nun, .Gimel, .Ayin],
    [.He, .Vav, .Alef]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 31 ∧ verseTotal .Hebrew v0_328 = 2173 := ⟨rfl, rfl⟩

/-- Leviticus 13:23 (Pym 44, 4195). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.He, .Bet, .He, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Pe, .Shin, .Tav, .He],
    [.Tsadi, .Resh, .Bet, .Tav],
    [.He, .Shin, .Het, .Yod, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 44 ∧ verseTotal .Hebrew v0_329 = 4195 := ⟨rfl, rfl⟩

/-- Leviticus 13:24 (Pym 55, 3851). -/
def v0_330 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Ayin, .Resh, .Vav],
    [.Mem, .Kaf, .Vav, .Tav],
    [.Alef, .Shin],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Mem, .Het, .Yod, .Tav],
    [.He, .Mem, .Kaf, .Vav, .He],
    [.Bet, .He, .Resh, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.Alef, .Dalet, .Mem, .Dalet, .Mem, .Tav],
    [.Alef, .Vav],
    [.Lamed, .Bet, .Nun, .He]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 55 ∧ verseTotal .Hebrew v0_330 = 3851 := ⟨rfl, rfl⟩

/-- Leviticus 13:25 (Pym 81, 5589). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Nun, .He, .Pe, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Bet, .Bet, .He, .Resh, .Tav],
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.Ayin, .Mem, .Qof],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Mem, .Kaf, .Vav, .He],
    [.Pe, .Resh, .Het, .He],
    [.Vav, .Tet, .Mem, .Alef],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 81 ∧ verseTotal .Hebrew v0_331 = 5589 := ⟨rfl, rfl⟩

/-- Leviticus 13:26 (Pym 72, 3979). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Resh, .Alef, .Nun, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Bet, .He, .Resh, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Shin, .Pe, .Lamed, .He],
    [.Alef, .Yod, .Nun, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .He, .He],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 72 ∧ verseTotal .Hebrew v0_332 = 3979 := ⟨rfl, rfl⟩

/-- Leviticus 13:27 (Pym 53, 3680). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Alef, .MemFinal],
    [.Pe, .Shin, .He],
    [.Tav, .Pe, .Shin, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Tet, .Mem, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 53 ∧ verseTotal .Hebrew v0_333 = 3680 := ⟨rfl, rfl⟩

/-- Leviticus 13:28 (Pym 68, 5043). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.He, .Bet, .He, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Pe, .Shin, .Tav, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .He, .He],
    [.Shin, .Alef, .Tav],
    [.He, .Mem, .Kaf, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .Yod],
    [.Tsadi, .Resh, .Bet, .Tav],
    [.He, .Mem, .Kaf, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 68 ∧ verseTotal .Hebrew v0_334 = 5043 := ⟨rfl, rfl⟩

/-- Leviticus 13:29 (Pym 30, 1490). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Nun, .Gimel, .Ayin],
    [.Bet, .Resh, .Alef, .Shin],
    [.Alef, .Vav],
    [.Bet, .Zayin, .Qof, .NunFinal]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 30 ∧ verseTotal .Hebrew v0_335 = 1490 := ⟨rfl, rfl⟩

/-- Leviticus 13:30 (Pym 77, 5057). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Ayin, .Mem, .Qof],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Vav, .Bet, .Vav],
    [.Shin, .Ayin, .Resh],
    [.Tsadi, .He, .Bet],
    [.Dalet, .Qof],
    [.Vav, .Tet, .Mem, .Alef],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Nun, .Tav, .Qof],
    [.He, .Vav, .Alef],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Resh, .Alef, .Shin],
    [.Alef, .Vav],
    [.He, .Zayin, .Qof, .NunFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 77 ∧ verseTotal .Hebrew v0_336 = 5057 := ⟨rfl, rfl⟩

/-- Leviticus 13:31 (Pym 80, 5839). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Nun, .Gimel, .Ayin],
    [.He, .Nun, .Tav, .Qof],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Ayin, .Mem, .Qof],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Shin, .Het, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Vav],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Nun, .Gimel, .Ayin],
    [.He, .Nun, .Tav, .Qof],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 80 ∧ verseTotal .Hebrew v0_337 = 5839 := ⟨rfl, rfl⟩

/-- Leviticus 13:32 (Pym 72, 4494). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Tav, .Qof],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Vav],
    [.Shin, .Ayin, .Resh],
    [.Tsadi, .He, .Bet],
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.He, .Nun, .Tav, .Qof],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .Qof],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 72 ∧ verseTotal .Hebrew v0_338 = 4494 := ⟨rfl, rfl⟩

/-- Leviticus 13:33 (Pym 47, 4448). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Gimel, .Lamed, .Het],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Tav, .Qof],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Lamed, .Het],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Tav, .Qof],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 47 ∧ verseTotal .Hebrew v0_339 = 4448 := ⟨rfl, rfl⟩

/-- Leviticus 13:34 (Pym 85, 5014). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Tav, .Qof],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Tav, .Qof],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Mem, .Resh, .Alef, .He, .Vav],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Ayin, .Mem, .Qof],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Vav, .Tet, .He, .Resh],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 85 ∧ verseTotal .Hebrew v0_340 = 5014 := ⟨rfl, rfl⟩

/-- Leviticus 13:35 (Pym 27, 2499). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Pe, .Shin, .He],
    [.Yod, .Pe, .Shin, .He],
    [.He, .Nun, .Tav, .Qof],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Tet, .He, .Resh, .Tav, .Vav]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 27 ∧ verseTotal .Hebrew v0_341 = 2499 := ⟨rfl, rfl⟩

/-- Leviticus 13:36 (Pym 48, 2769). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Tav, .Qof],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Qof, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.He, .Tsadi, .He, .Bet],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 48 ∧ verseTotal .Hebrew v0_342 = 2769 := ⟨rfl, rfl⟩

/-- Leviticus 13:37 (Pym 52, 3518). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Ayin, .Mem, .Dalet],
    [.He, .Nun, .Tav, .Qof],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Shin, .Het, .Resh],
    [.Tsadi, .Mem, .Het],
    [.Bet, .Vav],
    [.Nun, .Resh, .Pe, .Alef],
    [.He, .Nun, .Tav, .Qof],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 52 ∧ verseTotal .Hebrew v0_343 = 3518 := ⟨rfl, rfl⟩

/-- Leviticus 13:38 (Pym 35, 3206). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh, .MemFinal],
    [.Bet, .He, .Resh, .Tav],
    [.Bet, .He, .Resh, .Tav],
    [.Lamed, .Bet, .Nun, .Tav]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 35 ∧ verseTotal .Hebrew v0_344 = 3206 := ⟨rfl, rfl⟩

/-- Leviticus 13:39 (Pym 52, 3615). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh, .MemFinal],
    [.Bet, .He, .Resh, .Tav],
    [.Kaf, .He, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Tav],
    [.Bet, .He, .Qof],
    [.He, .Vav, .Alef],
    [.Pe, .Resh, .Het],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 52 ∧ verseTotal .Hebrew v0_345 = 3615 := ⟨rfl, rfl⟩

/-- Leviticus 13:40 (Pym 27, 1665). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Resh, .Tet],
    [.Resh, .Alef, .Shin, .Vav],
    [.Qof, .Resh, .Het],
    [.He, .Vav, .Alef],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 27 ∧ verseTotal .Hebrew v0_346 = 1665 := ⟨rfl, rfl⟩

/-- Leviticus 13:41 (Pym 32, 1737). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Mem, .Resh, .Tet],
    [.Resh, .Alef, .Shin, .Vav],
    [.Gimel, .Bet, .Het],
    [.He, .Vav, .Alef],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 32 ∧ verseTotal .Hebrew v0_347 = 1737 := ⟨rfl, rfl⟩

/-- Leviticus 13:42 (Pym 55, 4096). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Qof, .Resh, .Het, .Tav],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Bet, .Het, .Tav],
    [.Nun, .Gimel, .Ayin],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Dalet, .Mem, .Dalet, .MemFinal],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Pe, .Resh, .Het, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Qof, .Resh, .Het, .Tav, .Vav],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Bet, .Het, .Tav, .Vav]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 55 ∧ verseTotal .Hebrew v0_348 = 4096 := ⟨rfl, rfl⟩

/-- Leviticus 13:43 (Pym 61, 5118). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Lamed, .Bet, .Nun, .He],
    [.Alef, .Dalet, .Mem, .Dalet, .Mem, .Tav],
    [.Bet, .Qof, .Resh, .Het, .Tav, .Vav],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Bet, .Het, .Tav, .Vav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Ayin, .Vav, .Resh],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 61 ∧ verseTotal .Hebrew v0_349 = 5118 := ⟨rfl, rfl⟩

/-- Leviticus 13:44 (Pym 38, 1635). -/
def v0_350 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Resh, .Vav, .Ayin],
    [.He, .Vav, .Alef],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Tet, .Mem, .Alef],
    [.Yod, .Tet, .Mem, .Alef, .Nun, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Nun, .Gimel, .Ayin, .Vav]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 38 ∧ verseTotal .Hebrew v0_350 = 1635 := ⟨rfl, rfl⟩

/-- Leviticus 13:45 (Pym 63, 3376). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Resh, .Vav, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Yod, .He, .Yod, .Vav],
    [.Pe, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Shin, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Pe, .Resh, .Vav, .Ayin],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Pe, .MemFinal],
    [.Yod, .Ayin, .Tet, .He],
    [.Vav, .Tet, .Mem, .Alef],
    [.Tet, .Mem, .Alef],
    [.Yod, .Qof, .Resh, .Alef]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 63 ∧ verseTotal .Hebrew v0_351 = 3376 := ⟨rfl, rfl⟩

/-- Leviticus 13:46 (Pym 44, 1822). -/
def v0_352 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Yod, .Tet, .Mem, .Alef],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Bet, .Dalet, .Dalet],
    [.Yod, .Shin, .Bet],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Mem, .Vav, .Shin, .Bet, .Vav]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 44 ∧ verseTotal .Hebrew v0_352 = 1822 := ⟨rfl, rfl⟩

/-- Leviticus 13:47 (Pym 38, 2160). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Gimel, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Bet, .Bet, .Gimel, .Dalet],
    [.Tsadi, .Mem, .Resh],
    [.Alef, .Vav],
    [.Bet, .Bet, .Gimel, .Dalet],
    [.Pe, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 38 ∧ verseTotal .Hebrew v0_353 = 2160 := ⟨rfl, rfl⟩

/-- Leviticus 13:48 (Pym 42, 3337). -/
def v0_354 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Bet, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Lamed, .Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Tsadi, .Mem, .Resh],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Vav, .Resh]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 42 ∧ verseTotal .Hebrew v0_354 = 3337 := ⟨rfl, rfl⟩

/-- Leviticus 13:49 (Pym 74, 4144). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Yod, .Resh, .Qof, .Resh, .Qof],
    [.Alef, .Vav],
    [.Alef, .Dalet, .Mem, .Dalet, .MemFinal],
    [.Bet, .Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Bet, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 74 ∧ verseTotal .Hebrew v0_355 = 4144 := ⟨rfl, rfl⟩

/-- Leviticus 13:50 (Pym 34, 2506). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 34 ∧ verseTotal .Hebrew v0_356 = 2506 := ⟨rfl, rfl⟩

/-- Leviticus 13:51 (Pym 90, 6039). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Kaf, .Yod],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.Bet, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Ayin, .Vav, .Resh],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Mem, .Mem, .Alef, .Resh, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 90 ∧ verseTotal .Hebrew v0_357 = 6039 := ⟨rfl, rfl⟩

/-- Leviticus 13:52 (Pym 85, 8212). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Bet, .Tsadi, .Mem, .Resh],
    [.Alef, .Vav],
    [.Bet, .Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Ayin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Kaf, .Yod],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Mem, .Mem, .Alef, .Resh, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Alef, .Shin],
    [.Tav, .Shin, .Resh, .PeFinal]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 85 ∧ verseTotal .Hebrew v0_358 = 8212 := ⟨rfl, rfl⟩

/-- Leviticus 13:53 (Pym 51, 2359). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.Bet, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Vav, .Resh]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 51 ∧ verseTotal .Hebrew v0_359 = 2359 := ⟨rfl, rfl⟩

/-- Leviticus 13:54 (Pym 43, 3241). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Kaf, .Bet, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 43 ∧ verseTotal .Hebrew v0_360 = 3241 := ⟨rfl, rfl⟩

/-- Leviticus 13:55 (Pym 87, 5989). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Kaf, .Bet, .Samekh],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.He, .Pe, .KafFinal],
    [.He, .Nun, .Gimel, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Vav],
    [.Vav, .He, .Nun, .Gimel, .Ayin],
    [.Lamed, .Alef],
    [.Pe, .Shin, .He],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Bet, .Alef, .Shin],
    [.Tav, .Shin, .Resh, .Pe, .Nun, .Vav],
    [.Pe, .Het, .Tav, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Qof, .Resh, .Het, .Tav, .Vav],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Bet, .Het, .Tav, .Vav]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 87 ∧ verseTotal .Hebrew v0_361 = 5989 := ⟨rfl, rfl⟩

/-- Leviticus 13:56 (Pym 69, 3721). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .He, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Kaf, .Bet, .Samekh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Qof, .Resh, .Ayin],
    [.Alef, .Tav, .Vav],
    [.Mem, .NunFinal],
    [.He, .Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 69 ∧ verseTotal .Hebrew v0_362 = 3721 := ⟨rfl, rfl⟩

/-- Leviticus 13:57 (Pym 64, 5216). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Resh, .Alef, .He],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.Bet, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Pe, .Resh, .Het, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Alef, .Shin],
    [.Tav, .Shin, .Resh, .Pe, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.He, .Nun, .Gimel, .Ayin]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 64 ∧ verseTotal .Hebrew v0_363 = 5216 := ⟨rfl, rfl⟩

/-- Leviticus 13:58 (Pym 57, 3954). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Gimel, .Dalet],
    [.Alef, .Vav],
    [.He, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.He, .Ayin, .Resh, .Bet],
    [.Alef, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Ayin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Kaf, .Bet, .Samekh],
    [.Vav, .Samekh, .Resh],
    [.Mem, .He, .MemFinal],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 57 ∧ verseTotal .Hebrew v0_364 = 3954 := ⟨rfl, rfl⟩

/-- Leviticus 13:59 (Pym 63, 5225). -/
def v0_365 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Bet, .Gimel, .Dalet],
    [.He, .Tsadi, .Mem, .Resh],
    [.Alef, .Vav],
    [.He, .Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.He, .Shin, .Tav, .Yod],
    [.Alef, .Vav],
    [.He, .Ayin, .Resh, .Bet],
    [.Alef, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Lamed, .Tet, .He, .Resh, .Vav],
    [.Alef, .Vav],
    [.Lamed, .Tet, .Mem, .Alef, .Vav]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 63 ∧ verseTotal .Hebrew v0_365 = 5225 := ⟨rfl, rfl⟩

/-- Leviticus 14:1 (Pym 18, 895). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 18 ∧ verseTotal .Hebrew v0_366 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 14:2 (Pym 36, 3048). -/
def v0_367 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Mem, .Tsadi, .Resh, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tet, .He, .Resh, .Tav, .Vav],
    [.Vav, .He, .Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 36 ∧ verseTotal .Hebrew v0_367 = 3048 := ⟨rfl, rfl⟩

/-- Leviticus 14:3 (Pym 50, 2533). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Resh, .Alef, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Resh, .Pe, .Alef],
    [.Nun, .Gimel, .Ayin],
    [.He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Resh, .Vav, .Ayin]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 50 ∧ verseTotal .Hebrew v0_368 = 2533 := ⟨rfl, rfl⟩

/-- Leviticus 14:4 (Pym 53, 4451). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Qof, .Het],
    [.Lamed, .Mem, .Tet, .He, .Resh],
    [.Shin, .Tav, .Yod],
    [.Tsadi, .Pe, .Resh, .Yod, .MemFinal],
    [.Het, .Yod, .Vav, .Tav],
    [.Tet, .He, .Resh, .Vav, .Tav],
    [.Vav, .Ayin, .TsadiFinal],
    [.Alef, .Resh, .Zayin],
    [.Vav, .Shin, .Nun, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Vav, .Alef, .Zayin, .Bet]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 53 ∧ verseTotal .Hebrew v0_369 = 4451 := ⟨rfl, rfl⟩

/-- Leviticus 14:5 (Pym 40, 2563). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Tsadi, .Pe, .Vav, .Resh],
    [.He, .Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 40 ∧ verseTotal .Hebrew v0_370 = 2563 := ⟨rfl, rfl⟩

/-- Leviticus 14:6 (Pym 86, 6528). -/
def v0_371 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Het, .Yod, .He],
    [.Yod, .Qof, .Het],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .TsadiFinal],
    [.He, .Alef, .Resh, .Zayin],
    [.Vav, .Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Zayin, .Bet],
    [.Vav, .Tet, .Bet, .Lamed],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Het, .Yod, .He],
    [.Bet, .Dalet, .MemFinal],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Shin, .Het, .Tet, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 86 ∧ verseTotal .Hebrew v0_371 = 6528 := ⟨rfl, rfl⟩

/-- Leviticus 14:7 (Pym 54, 3777). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.Vav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Het, .Yod, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 54 ∧ verseTotal .Hebrew v0_372 = 3777 := ⟨rfl, rfl⟩

/-- Leviticus 14:8 (Pym 76, 4242). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Samekh],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Gimel, .Lamed, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .He, .Resh],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Alef, .He, .Lamed, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 76 ∧ verseTotal .Hebrew v0_373 = 4242 := ⟨rfl, rfl⟩

/-- Leviticus 14:9 (Pym 92, 7118). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .Gimel, .Lamed, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Vav],
    [.Yod, .Gimel, .Lamed, .Het],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 92 ∧ verseTotal .Hebrew v0_374 = 7118 := ⟨rfl, rfl⟩

/-- Leviticus 14:10 (Pym 83, 7074). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Yod, .Qof, .Het],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Bet, .Tav],
    [.Shin, .Nun, .Tav, .He],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Lamed, .Gimel],
    [.Alef, .Het, .Dalet],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 83 ∧ verseTotal .Hebrew v0_375 = 7074 := ⟨rfl, rfl⟩

/-- Leviticus 14:11 (Pym 48, 2737). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 48 ∧ verseTotal .Hebrew v0_376 = 2737 := ⟨rfl, rfl⟩

/-- Leviticus 14:12 (Pym 61, 4235). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Shin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Gimel],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 61 ∧ verseTotal .Hebrew v0_377 = 4235 := ⟨rfl, rfl⟩

/-- Leviticus 14:13 (Pym 74, 5806). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Kaf, .Het, .Tet, .Alef, .Tav],
    [.He, .Alef, .Shin, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 74 ∧ verseTotal .Hebrew v0_378 = 5806 := ⟨rfl, rfl⟩

/-- Leviticus 14:14 (Pym 74, 4263). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Alef, .Shin, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .NunFinal],
    [.He, .Mem, .Tet, .He, .Resh],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 74 ∧ verseTotal .Hebrew v0_379 = 4263 := ⟨rfl, rfl⟩

/-- Leviticus 14:15 (Pym 34, 1964). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Lamed, .Gimel],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .PeFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod, .Tav]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 34 ∧ verseTotal .Hebrew v0_380 = 1964 := ⟨rfl, rfl⟩

/-- Leviticus 14:16 (Pym 74, 4677). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Bet, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Vav],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod, .Tav],
    [.Vav, .He, .Zayin, .He],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 74 ∧ verseTotal .Hebrew v0_381 = 4677 := ⟨rfl, rfl⟩

/-- Leviticus 14:17 (Pym 83, 5811). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod, .Tav, .Resh],
    [.He, .Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .NunFinal],
    [.He, .Mem, .Tet, .He, .Resh],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Dalet, .MemFinal],
    [.He, .Alef, .Shin, .MemFinal]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 83 ∧ verseTotal .Hebrew v0_382 = 5811 := ⟨rfl, rfl⟩

/-- Leviticus 14:18 (Pym 54, 3858). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .PeFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 54 ∧ verseTotal .Hebrew v0_383 = 3858 := ⟨rfl, rfl⟩

/-- Leviticus 14:19 (Pym 46, 3499). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Mem, .Tet, .Mem, .Alef, .Tav, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 46 ∧ verseTotal .Hebrew v0_384 = 3499 := ⟨rfl, rfl⟩

/-- Leviticus 14:20 (Pym 45, 2011). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 45 ∧ verseTotal .Hebrew v0_385 = 2011 := ⟨rfl, rfl⟩

/-- Leviticus 14:21 (Pym 77, 4917). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Dalet, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Shin, .Gimel, .Tav],
    [.Vav, .Lamed, .Qof, .Het],
    [.Kaf, .Bet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Shin, .MemFinal],
    [.Lamed, .Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Vav, .NunFinal],
    [.Samekh, .Lamed, .Tav],
    [.Alef, .Het, .Dalet],
    [.Bet, .Lamed, .Vav, .Lamed],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Gimel],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 77 ∧ verseTotal .Hebrew v0_386 = 4917 := ⟨rfl, rfl⟩

/-- Leviticus 14:22 (Pym 49, 3686). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Alef, .Het, .Dalet],
    [.Ayin, .Lamed, .He]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 49 ∧ verseTotal .Hebrew v0_387 = 3686 := ⟨rfl, rfl⟩

/-- Leviticus 14:23 (Pym 50, 2570). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Lamed, .Tet, .He, .Resh, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 50 ∧ verseTotal .Hebrew v0_388 = 2570 := ⟨rfl, rfl⟩

/-- Leviticus 14:24 (Pym 51, 3537). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Shin],
    [.He, .Alef, .Shin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Gimel],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 51 ∧ verseTotal .Hebrew v0_389 = 3537 := ⟨rfl, rfl⟩

/-- Leviticus 14:25 (Pym 83, 5575). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Shin],
    [.He, .Alef, .Shin, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Alef, .Shin, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .NunFinal],
    [.He, .Mem, .Tet, .He, .Resh],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 83 ∧ verseTotal .Hebrew v0_390 = 5575 := ⟨rfl, rfl⟩

/-- Leviticus 14:26 (Pym 29, 1837). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Yod, .Tsadi, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .PeFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod, .Tav]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 29 ∧ verseTotal .Hebrew v0_391 = 1837 := ⟨rfl, rfl⟩

/-- Leviticus 14:27 (Pym 57, 3575). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Vav],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 57 ∧ verseTotal .Hebrew v0_392 = 3575 := ⟨rfl, rfl⟩

/-- Leviticus 14:28 (Pym 85, 5477). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .NunFinal],
    [.He, .Mem, .Tet, .He, .Resh],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Dalet, .MemFinal],
    [.He, .Alef, .Shin, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 85 ∧ verseTotal .Hebrew v0_393 = 5477 := ⟨rfl, rfl⟩

/-- Leviticus 14:29 (Pym 52, 3895). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .PeFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 52 ∧ verseTotal .Hebrew v0_394 = 3895 := ⟨rfl, rfl⟩

/-- Leviticus 14:30 (Pym 40, 3054). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Mem, .Alef, .Shin, .Resh],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 40 ∧ verseTotal .Hebrew v0_395 = 3054 := ⟨rfl, rfl⟩

/-- Leviticus 14:31 (Pym 62, 4151). -/
def v0_396 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tet, .He, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 62 ∧ verseTotal .Hebrew v0_396 = 4151 := ⟨rfl, rfl⟩

/-- Leviticus 14:32 (Pym 37, 4693). -/
def v0_397 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Tet, .He, .Resh, .Tav, .Vav]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 37 ∧ verseTotal .Hebrew v0_397 = 4693 := ⟨rfl, rfl⟩

/-- Leviticus 14:33 (Pym 25, 1188). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 25 ∧ verseTotal .Hebrew v0_398 = 1188 := ⟨rfl, rfl⟩

/-- Leviticus 14:34 (Pym 57, 5084). -/
def v0_399 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Het, .Zayin, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Nun, .Gimel, .Ayin],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 57 ∧ verseTotal .Hebrew v0_399 = 5084 := ⟨rfl, rfl⟩
