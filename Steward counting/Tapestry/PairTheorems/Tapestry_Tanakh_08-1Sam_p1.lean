/-!
# The Tapestry — Tanakh 08-1Sam, part 1 of 3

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


/-- 1 Samuel 1:1 (Pym 69, 4280). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Resh, .Mem, .Tav, .Yod, .MemFinal],
    [.Tsadi, .Vav, .Pe, .Yod, .MemFinal],
    [.Mem, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Tav, .Het, .Vav],
    [.Bet, .NunFinal],
    [.Tsadi, .Vav, .PeFinal],
    [.Alef, .Pe, .Resh, .Tav, .Yod]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 69 ∧ verseTotal .Hebrew v0_0 = 4280 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:2 (Pym 57, 3854). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Vav],
    [.Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Het, .Nun, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Pe, .Nun, .Nun, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Pe, .Nun, .Nun, .He],
    [.Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Lamed, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 57 ∧ verseTotal .Hebrew v0_1 = 3854 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:3 (Pym 84, 4520). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .He],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Yod, .Resh, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .Mem, .He],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Shin, .Lamed, .He],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Het, .Pe, .Nun, .Yod],
    [.Vav, .Pe, .Nun, .Het, .Samekh],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 84 ∧ verseTotal .Hebrew v0_2 = 4520 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:4 (Pym 50, 2867). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Nun, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .He],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Mem, .Nun, .Vav, .Tav]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 50 ∧ verseTotal .Hebrew v0_3 = 2867 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:5 (Pym 40, 2244). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .Nun, .He],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Nun, .He],
    [.Alef, .Het, .Tav],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Het, .Nun, .He],
    [.Alef, .He, .Bet],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Samekh, .Gimel, .Resh],
    [.Resh, .Het, .Mem, .He]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 40 ∧ verseTotal .Hebrew v0_4 = 2244 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:6 (Pym 41, 2697). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Ayin, .Samekh, .Tav, .He],
    [.Tsadi, .Resh, .Tav, .He],
    [.Gimel, .MemFinal],
    [.Kaf, .Ayin, .Samekh],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Resh, .Ayin, .Mem, .He],
    [.Kaf, .Yod],
    [.Samekh, .Gimel, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet],
    [.Resh, .Het, .Mem, .He]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 41 ∧ verseTotal .Hebrew v0_5 = 2697 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:7 (Pym 49, 3768). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Mem, .Dalet, .Yod],
    [.Ayin, .Lamed, .Tav, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .NunFinal],
    [.Tav, .Kaf, .Ayin, .Samekh, .Nun, .He],
    [.Vav, .Tav, .Bet, .Kaf, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 49 ∧ verseTotal .Hebrew v0_6 = 3768 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:8 (Pym 70, 3259). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Alef, .Yod, .Shin, .He],
    [.Het, .Nun, .He],
    [.Lamed, .Mem, .He],
    [.Tav, .Bet, .Kaf, .Yod],
    [.Vav, .Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Yod],
    [.Vav, .Lamed, .Mem, .He],
    [.Yod, .Resh, .Ayin],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Lamed, .KafFinal],
    [.Mem, .Ayin, .Shin, .Resh, .He],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 70 ∧ verseTotal .Hebrew v0_7 = 3259 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:9 (Pym 59, 3496). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Het, .Nun, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Kaf, .Lamed, .He],
    [.Bet, .Shin, .Lamed, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Shin, .Tav, .He],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.He, .Kaf, .He, .NunFinal],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Alef],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 59 ∧ verseTotal .Hebrew v0_8 = 3496 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:10 (Pym 30, 2624). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Resh, .Tav],
    [.Nun, .Pe, .Shin],
    [.Vav, .Tav, .Tav, .Pe, .Lamed, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Kaf, .He],
    [.Tav, .Bet, .Kaf, .He]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 30 ∧ verseTotal .Hebrew v0_9 = 2624 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:11 (Pym 113, 9914). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Dalet, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Resh, .Alef, .He],
    [.Tav, .Resh, .Alef, .He],
    [.Bet, .Ayin, .Nun, .Yod],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Mem, .Tav, .KafFinal],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav],
    [.Vav, .Mem, .Vav, .Resh, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 113 ∧ verseTotal .Hebrew v0_10 = 9914 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:12 (Pym 37, 2591). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.He, .Resh, .Bet, .Tav, .He],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Pe, .Yod, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 37 ∧ verseTotal .Hebrew v0_11 = 2591 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:13 (Pym 53, 4083). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Het, .Nun, .He],
    [.He, .Yod, .Alef],
    [.Mem, .Dalet, .Bet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .He],
    [.Resh, .Qof],
    [.Shin, .Pe, .Tav, .Yod, .He],
    [.Nun, .Ayin, .Vav, .Tav],
    [.Vav, .Qof, .Vav, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Yod, .Het, .Shin, .Bet, .He],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Shin, .Kaf, .Resh, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 53 ∧ verseTotal .Hebrew v0_12 = 4083 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:14 (Pym 40, 3263). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Tav, .Shin, .Tav, .Kaf, .Resh, .Yod, .NunFinal],
    [.He, .Samekh, .Yod, .Resh, .Yod],
    [.Alef, .Tav],
    [.Yod, .Yod, .Nun, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 40 ∧ verseTotal .Hebrew v0_13 = 3263 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:15 (Pym 65, 5930). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .NunFinal],
    [.Het, .Nun, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Shin, .He],
    [.Qof, .Shin, .Tav],
    [.Resh, .Vav, .Het],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Tav, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Pe, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 65 ∧ verseTotal .Hebrew v0_14 = 5930 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:16 (Pym 46, 3973). -/
def v0_15 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Tav],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Bet],
    [.Shin, .Yod, .Het, .Yod],
    [.Vav, .Kaf, .Ayin, .Samekh, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.He, .Nun, .He]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 46 ∧ verseTotal .Hebrew v0_15 = 3973 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:17 (Pym 50, 4561). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Yod],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Mem, .Ayin, .Mem, .Vav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 50 ∧ verseTotal .Hebrew v0_16 = 4561 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:18 (Pym 55, 4007). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Dalet, .Resh, .Kaf, .He],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Pe, .Nun, .Yod, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 55 ∧ verseTotal .Hebrew v0_17 = 4007 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:19 (Pym 74, 4821). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .MemFinal],
    [.He, .Resh, .Mem, .Tav, .He],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Alef, .Tav],
    [.Het, .Nun, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Zayin, .Kaf, .Resh, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 74 ∧ verseTotal .Hebrew v0_18 = 4821 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:20 (Pym 56, 4992). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Tav, .Qof, .Pe, .Vav, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .Resh],
    [.Het, .Nun, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 56 ∧ verseTotal .Hebrew v0_19 = 4992 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:21 (Pym 46, 2385). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Dalet, .Resh, .Vav]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 46 ∧ verseTotal .Hebrew v0_20 = 2385 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:22 (Pym 64, 3846). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Het, .Nun, .He],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .Tav, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .He],
    [.Lamed, .Alef, .Yod, .Shin, .He],
    [.Ayin, .Dalet],
    [.Yod, .Gimel, .Mem, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod, .Vav],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 64 ∧ verseTotal .Hebrew v0_21 = 3846 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:23 (Pym 83, 5656). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Alef, .Yod, .Shin, .He],
    [.Ayin, .Shin, .Yod],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Shin, .Bet, .Yod],
    [.Ayin, .Dalet],
    [.Gimel, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .KafFinal],
    [.Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Vav, .Tav, .Shin, .Bet],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Yod, .Nun, .Qof],
    [.Alef, .Tav],
    [.Bet, .Nun, .He],
    [.Ayin, .Dalet],
    [.Gimel, .Mem, .Lamed, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 83 ∧ verseTotal .Hebrew v0_22 = 5656 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:24 (Pym 69, 5261). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed, .He, .Vav],
    [.Ayin, .Mem, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Gimel, .Mem, .Lamed, .Tav, .Vav],
    [.Bet, .Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Alef, .Het, .Tav],
    [.Qof, .Mem, .Het],
    [.Vav, .Nun, .Bet, .Lamed],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Tav, .Bet, .Alef, .He, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Vav],
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Nun, .Ayin, .Resh]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 69 ∧ verseTotal .Hebrew v0_23 = 5261 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:25 (Pym 28, 1927). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 28 ∧ verseTotal .Hebrew v0_24 = 1927 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:26 (Pym 52, 2957). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.He, .Alef, .Shin, .He],
    [.He, .Nun, .Tsadi, .Bet, .Tav],
    [.Ayin, .Mem, .Kaf, .He],
    [.Bet, .Zayin, .He],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 52 ∧ verseTotal .Hebrew v0_25 = 2957 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:27 (Pym 45, 4400). -/
def v0_26 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Zayin, .He],
    [.He, .Tav, .Pe, .Lamed, .Lamed, .Tav, .Yod],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Mem, .Ayin, .Mem, .Vav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 45 ∧ verseTotal .Hebrew v0_26 = 4400 := ⟨rfl, rfl⟩

/-- 1 Samuel 1:28 (Pym 57, 3140). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Shin, .Alef, .Lamed, .Tav, .He, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 57 ∧ verseTotal .Hebrew v0_27 = 3140 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:1 (Pym 63, 4574). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .Pe, .Lamed, .Lamed],
    [.Het, .Nun, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .TsadiFinal],
    [.Lamed, .Bet, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Resh, .Mem, .He],
    [.Qof, .Resh, .Nun, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Resh, .Het, .Bet],
    [.Pe, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Het, .Tav, .Yod],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 63 ∧ verseTotal .Hebrew v0_28 = 4574 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:2 (Pym 35, 1545). -/
def v0_29 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Kaf, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Lamed, .Tav, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tsadi, .Vav, .Resh],
    [.Kaf, .Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 35 ∧ verseTotal .Hebrew v0_29 = 1545 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:3 (Pym 55, 3808). -/
def v0_30 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Resh, .Bet, .Vav],
    [.Tav, .Dalet, .Bet, .Resh, .Vav],
    [.Gimel, .Bet, .He, .He],
    [.Gimel, .Bet, .He, .He],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .Tav, .Qof],
    [.Mem, .Pe, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Dalet, .Ayin, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Kaf, .Nun, .Vav],
    [.Ayin, .Lamed, .Lamed, .Vav, .Tav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 55 ∧ verseTotal .Hebrew v0_30 = 3808 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:4 (Pym 26, 2231). -/
def v0_31 : VerseOf .Hebrew := [
    [.Qof, .Shin, .Tav],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Nun, .Kaf, .Shin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Zayin, .Resh, .Vav],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 26 ∧ verseTotal .Hebrew v0_31 = 2231 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:5 (Pym 51, 3145). -/
def v0_32 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Lamed, .Het, .MemFinal],
    [.Nun, .Shin, .Kaf, .Resh, .Vav],
    [.Vav, .Resh, .Ayin, .Bet, .Yod, .MemFinal],
    [.Het, .Dalet, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Qof, .Resh, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Resh, .Bet, .Tav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Mem, .Lamed, .Lamed, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 51 ∧ verseTotal .Hebrew v0_32 = 3145 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:6 (Pym 26, 1298). -/
def v0_33 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Yod, .Tav],
    [.Vav, .Mem, .Het, .Yod, .He],
    [.Mem, .Vav, .Resh, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 26 ∧ verseTotal .Hebrew v0_33 = 1298 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:7 (Pym 27, 2075). -/
def v0_34 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Resh, .Yod, .Shin],
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .Resh],
    [.Mem, .Shin, .Pe, .Yod, .Lamed],
    [.Alef, .PeFinal],
    [.Mem, .Resh, .Vav, .Mem, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 27 ∧ verseTotal .Hebrew v0_34 = 2075 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:8 (Pym 77, 4520). -/
def v0_35 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Mem, .Ayin, .Pe, .Resh],
    [.Dalet, .Lamed],
    [.Mem, .Alef, .Shin, .Pe, .Tav],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Bet],
    [.Ayin, .MemFinal],
    [.Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .Nun, .Het, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Qof, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Bet, .Lamed]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 77 ∧ verseTotal .Hebrew v0_35 = 4520 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:9 (Pym 41, 2514). -/
def v0_36 : VerseOf .Hebrew := [
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Het, .Samekh, .Yod, .Dalet, .Vav],
    [.Yod, .Shin, .Mem, .Resh],
    [.Vav, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Yod, .Dalet, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Kaf, .Het],
    [.Yod, .Gimel, .Bet, .Resh],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 41 ∧ verseTotal .Hebrew v0_36 = 2514 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:10 (Pym 63, 3707). -/
def v0_37 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Tav, .Vav],
    [.Mem, .Resh, .Yod, .Bet, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Zayin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Qof, .Resh, .NunFinal],
    [.Mem, .Shin, .Yod, .Het, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 63 ∧ verseTotal .Hebrew v0_37 = 3707 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:11 (Pym 50, 3869). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.He, .Resh, .Mem, .Tav, .He],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.He, .Yod, .He],
    [.Mem, .Shin, .Resh, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 50 ∧ verseTotal .Hebrew v0_38 = 3869 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:12 (Pym 27, 930). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 27 ∧ verseTotal .Hebrew v0_39 = 930 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:13 (Pym 63, 3892). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Zayin, .Bet, .Het],
    [.Zayin, .Bet, .Het],
    [.Vav, .Bet, .Alef],
    [.Nun, .Ayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .Bet, .Shin, .Lamed],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .He, .Mem, .Zayin, .Lamed, .Gimel],
    [.Shin, .Lamed, .Shin],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 63 ∧ verseTotal .Hebrew v0_40 = 3892 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:14 (Pym 78, 4083). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He],
    [.Bet, .Kaf, .Yod, .Vav, .Resh],
    [.Alef, .Vav],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Alef, .Vav],
    [.Bet, .Qof, .Lamed, .Het, .Tav],
    [.Alef, .Vav],
    [.Bet, .Pe, .Resh, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.He, .Mem, .Zayin, .Lamed, .Gimel],
    [.Yod, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Vav],
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .Lamed, .He]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 78 ∧ verseTotal .Hebrew v0_41 = 4083 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:15 (Pym 77, 4970). -/
def v0_42 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Qof, .Tet, .Resh, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Vav, .Bet, .Alef],
    [.Nun, .Ayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Zayin, .Bet, .Het],
    [.Tav, .Nun, .He],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Tsadi, .Lamed, .Vav, .Tav],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Het],
    [.Mem, .Mem, .KafFinal],
    [.Bet, .Shin, .Resh],
    [.Mem, .Bet, .Shin, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Het, .Yod]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 77 ∧ verseTotal .Hebrew v0_42 = 4970 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:16 (Pym 77, 5368). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Yod, .Shin],
    [.Qof, .Tet, .Resh],
    [.Yod, .Qof, .Tet, .Yod, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Lamed, .Bet],
    [.Vav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Alef, .Vav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Tav, .Tav, .NunFinal],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Bet, .Het, .Zayin, .Qof, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 77 ∧ verseTotal .Hebrew v0_43 = 5368 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:17 (Pym 53, 3382). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Alef, .Tsadi, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 53 ∧ verseTotal .Hebrew v0_44 = 3382 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:18 (Pym 32, 2524). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .Shin, .Resh, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Resh],
    [.Het, .Gimel, .Vav, .Resh],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Bet, .Dalet]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 32 ∧ verseTotal .Hebrew v0_45 = 2524 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:19 (Pym 61, 3770). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Yod, .Lamed],
    [.Qof, .Tet, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Vav],
    [.Vav, .He, .Ayin, .Lamed, .Tav, .He],
    [.Lamed, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .Mem, .He],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin, .He],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 61 ∧ verseTotal .Hebrew v0_46 = 3770 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:20 (Pym 76, 6123). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Zayin, .Resh, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Alef, .Shin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Lamed, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 76 ∧ verseTotal .Hebrew v0_47 = 6123 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:21 (Pym 58, 4557). -/
def v0_48 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Het, .Nun, .He],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Shin, .Lamed, .Shin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 58 ∧ verseTotal .Hebrew v0_48 = 4557 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:22 (Pym 73, 6061). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Zayin, .Qof, .NunFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 73 ∧ verseTotal .Hebrew v0_49 = 6061 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:23 (Pym 59, 4181). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 59 ∧ verseTotal .Hebrew v0_50 = 4181 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:24 (Pym 41, 2092). -/
def v0_51 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Alef],
    [.Tet, .Vav, .Bet, .He],
    [.He, .Shin, .Mem, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Mem, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 41 ∧ verseTotal .Hebrew v0_51 = 2092 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:25 (Pym 79, 3483). -/
def v0_52 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Het, .Tet, .Alef],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .Het, .Tet, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Yod],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Mem, .Yod, .Tav, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 79 ∧ verseTotal .Hebrew v0_52 = 3483 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:26 (Pym 39, 1568). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Gimel, .Dalet, .Lamed],
    [.Vav, .Tet, .Vav, .Bet],
    [.Gimel, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 39 ∧ verseTotal .Hebrew v0_53 = 1568 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:27 (Pym 75, 3867). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Gimel, .Lamed, .He],
    [.Nun, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Bet, .He, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 75 ∧ verseTotal .Hebrew v0_54 = 3867 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:28 (Pym 87, 6780). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Yod],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Qof, .Tet, .Resh, .Tav],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 87 ∧ verseTotal .Hebrew v0_55 = 6780 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:29 (Pym 76, 5843). -/
def v0_56 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Bet, .Ayin, .Tet, .Vav],
    [.Bet, .Zayin, .Bet, .Het, .Yod],
    [.Vav, .Bet, .Mem, .Nun, .Het, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Tav, .Kaf, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Lamed, .He, .Bet, .Resh, .Yod, .Alef, .Kaf, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Nun, .Het, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Mem, .Yod]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 76 ∧ verseTotal .Hebrew v0_56 = 5843 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:30 (Pym 93, 4471). -/
def v0_57 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Vav, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Kaf, .Bet, .Dalet, .Yod],
    [.Alef, .Kaf, .Bet, .Dalet],
    [.Vav, .Bet, .Zayin, .Yod],
    [.Yod, .Qof, .Lamed, .Vav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 93 ∧ verseTotal .Hebrew v0_57 = 4471 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:31 (Pym 49, 3585). -/
def v0_58 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 49 ∧ verseTotal .Hebrew v0_58 = 3585 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:32 (Pym 51, 3227). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Tet, .Tav],
    [.Tsadi, .Resh],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Yod, .Bet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 51 ∧ verseTotal .Hebrew v0_59 = 3227 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:33 (Pym 67, 5200). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Resh, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef, .Dalet, .Yod, .Bet],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Resh, .Bet, .Yod, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 67 ∧ verseTotal .Hebrew v0_60 = 5200 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:34 (Pym 53, 2798). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.He, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Het, .Pe, .Nun, .Yod],
    [.Vav, .Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 53 ∧ verseTotal .Hebrew v0_61 = 2798 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:35 (Pym 72, 4453). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Yod, .Mem, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .He, .NunFinal],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .Yod],
    [.Vav, .Bet, .Nun, .Pe, .Shin, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Vav, .Bet, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Vav, .He, .Tav, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .Yod, .Het, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 72 ∧ verseTotal .Hebrew v0_62 = 4453 := ⟨rfl, rfl⟩

/-- 1 Samuel 2:36 (Pym 76, 5570). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Gimel, .Vav, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Kaf, .Resh],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Samekh, .Pe, .Het, .Nun, .Yod],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.He, .Kaf, .He, .Nun, .Vav, .Tav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Pe, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 76 ∧ verseTotal .Hebrew v0_63 = 5570 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:1 (Pym 60, 3627). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .Shin, .Resh, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Yod, .Qof, .Resh],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Nun, .Pe, .Resh, .TsadiFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 60 ∧ verseTotal .Hebrew v0_64 = 3627 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:2 (Pym 48, 2088). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .Bet],
    [.Bet, .Mem, .Qof, .Mem, .Vav],
    [.Vav, .Ayin, .Yod, .Nun, .Vav],
    [.He, .Het, .Lamed, .Vav],
    [.Kaf, .He, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 48 ∧ verseTotal .Hebrew v0_65 = 2088 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:3 (Pym 47, 2610). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Kaf, .Bet, .He],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Shin, .Kaf, .Bet],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 47 ∧ verseTotal .Hebrew v0_66 = 2610 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:4 (Pym 25, 1123). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 25 ∧ verseTotal .Hebrew v0_67 = 1123 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:5 (Pym 53, 3623). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Shin, .Vav, .Bet],
    [.Shin, .Kaf, .Bet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Bet]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 53 ∧ verseTotal .Hebrew v0_68 = 3623 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:6 (Pym 75, 4514). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Bet, .Nun, .Yod],
    [.Shin, .Vav, .Bet],
    [.Shin, .Kaf, .Bet]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 75 ∧ verseTotal .Hebrew v0_69 = 4514 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:7 (Pym 37, 1725). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tet, .Resh, .MemFinal],
    [.Yod, .Gimel, .Lamed, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 37 ∧ verseTotal .Hebrew v0_70 = 1725 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:8 (Pym 72, 4293). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Nun, .Ayin, .Resh]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 72 ∧ verseTotal .Hebrew v0_71 = 4293 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:9 (Pym 74, 3975). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Shin, .Kaf, .Bet],
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Bet, .Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 74 ∧ verseTotal .Hebrew v0_72 = 3975 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:10 (Pym 59, 3412). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Kaf, .Pe, .Ayin, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 59 ∧ verseTotal .Hebrew v0_73 = 3412 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:11 (Pym 58, 4292). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Tav, .Tsadi, .Lamed, .Yod, .Nun, .He],
    [.Shin, .Tav, .Yod],
    [.Alef, .Zayin, .Nun, .Yod, .Vav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 58 ∧ verseTotal .Hebrew v0_74 = 4292 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:12 (Pym 42, 2488). -/
def v0_75 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Qof, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.He, .Het, .Lamed],
    [.Vav, .Kaf, .Lamed, .He]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 42 ∧ verseTotal .Hebrew v0_75 = 2488 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:13 (Pym 61, 3228). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Dalet, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Pe, .Tet],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .He, .He],
    [.Bet, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 61 ∧ verseTotal .Hebrew v0_76 = 3228 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:14 (Pym 49, 3239). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .NunFinal],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Tav, .Kaf, .Pe, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Zayin, .Bet, .Het],
    [.Vav, .Bet, .Mem, .Nun, .Het, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 49 ∧ verseTotal .Hebrew v0_77 = 3239 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:15 (Pym 61, 4728). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Yod, .Resh, .Alef],
    [.Mem, .He, .Gimel, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 61 ∧ verseTotal .Hebrew v0_78 = 4728 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:16 (Pym 37, 2273). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 37 ∧ verseTotal .Hebrew v0_79 = 2273 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:17 (Pym 84, 4566). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Kaf, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Alef, .MemFinal],
    [.Tav, .Kaf, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 84 ∧ verseTotal .Hebrew v0_80 = 4566 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:18 (Pym 56, 2193). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Vav],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 56 ∧ verseTotal .Hebrew v0_81 = 2193 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:19 (Pym 40, 1368). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Pe, .Yod, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 40 ∧ verseTotal .Hebrew v0_82 = 1368 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:20 (Pym 44, 2127). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Yod],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 44 ∧ verseTotal .Hebrew v0_83 = 2127 := ⟨rfl, rfl⟩

/-- 1 Samuel 3:21 (Pym 46, 1884). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Resh, .Alef, .He],
    [.Bet, .Shin, .Lamed, .He],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 46 ∧ verseTotal .Hebrew v0_84 = 1884 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:1 (Pym 75, 5260). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Ayin, .Zayin, .Resh],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Het, .Nun, .Vav],
    [.Bet, .Alef, .Pe, .Qof]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 75 ∧ verseTotal .Hebrew v0_85 = 5260 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:2 (Pym 80, 6862). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Tet, .Shin],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Nun, .Gimel, .PeFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Bet, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Kaf, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 80 ∧ verseTotal .Hebrew v0_86 = 6862 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:3 (Pym 107, 5596). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .He],
    [.Nun, .Gimel, .Pe, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Qof, .Het, .He],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .Shin, .Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Qof, .Resh, .Bet, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.Alef, .Yod, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 107 ∧ verseTotal .Hebrew v0_87 = 5596 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:4 (Pym 85, 6201). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Shin, .Bet],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Pe, .Nun, .Yod],
    [.Vav, .Pe, .Yod, .Nun, .Het, .Samekh]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 85 ∧ verseTotal .Hebrew v0_88 = 6201 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:5 (Pym 57, 3453). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Vav, .Alef],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Resh, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Tav, .He, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 57 ∧ verseTotal .Hebrew v0_89 = 3453 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:6 (Pym 85, 5094). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.Qof, .Vav, .Lamed],
    [.He, .Tav, .Resh, .Vav, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 85 ∧ verseTotal .Hebrew v0_90 = 5094 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:7 (Pym 65, 4015). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Vav, .Yod],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 65 ∧ verseTotal .Hebrew v0_91 = 4015 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:8 (Pym 68, 2238). -/
def v0_92 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Yod],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Mem, .Yod, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Alef, .Dalet, .Yod, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Kaf, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 68 ∧ verseTotal .Hebrew v0_92 = 2238 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:9 (Pym 65, 4977). -/
def v0_93 : VerseOf .Hebrew := [
    [.He, .Tav, .Het, .Zayin, .Qof, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Lamed, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Tav, .MemFinal]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 65 ∧ verseTotal .Hebrew v0_93 = 4977 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:10 (Pym 74, 4500). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Gimel, .PeFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 74 ∧ verseTotal .Hebrew v0_94 = 4500 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:11 (Pym 37, 1883). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Lamed, .Qof, .Het],
    [.Vav, .Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Tav, .Vav],
    [.Het, .Pe, .Nun, .Yod],
    [.Vav, .Pe, .Yod, .Nun, .Het, .Samekh]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 37 ∧ verseTotal .Hebrew v0_95 = 1883 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:12 (Pym 55, 2727). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .He, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Lamed, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Mem, .Dalet, .Yod, .Vav],
    [.Qof, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 55 ∧ verseTotal .Hebrew v0_96 = 2727 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:13 (Pym 80, 3493). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Alef],
    [.Yod, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Tsadi, .Pe, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .Vav],
    [.Het, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Bet, .Alef],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Tav, .Zayin, .Ayin, .Qof],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 80 ∧ verseTotal .Hebrew v0_97 = 3493 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:14 (Pym 56, 2653). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Tsadi, .Ayin, .Qof, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Qof, .Vav, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Mem, .He, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Ayin, .Lamed, .Yod]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 56 ∧ verseTotal .Hebrew v0_98 = 2653 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:15 (Pym 40, 2781). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Qof, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Vav, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 40 ∧ verseTotal .Hebrew v0_99 = 2781 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:16 (Pym 66, 2906). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Bet, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Nun, .Samekh, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Nun, .Yod]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 66 ∧ verseTotal .Hebrew v0_100 = 2906 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:17 (Pym 89, 5224). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Bet, .Shin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Samekh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Gimel, .Pe, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Mem, .Tav, .Vav],
    [.Het, .Pe, .Nun, .Yod],
    [.Vav, .Pe, .Yod, .Nun, .Het, .Samekh],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Lamed, .Qof, .Het, .He]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 89 ∧ verseTotal .Hebrew v0_101 = 5224 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:18 (Pym 100, 7486). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Zayin, .Kaf, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Alef],
    [.Alef, .Het, .Resh, .Nun, .Yod, .Tav],
    [.Bet, .Ayin, .Dalet],
    [.Yod, .Dalet],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Tav, .Shin, .Bet, .Resh],
    [.Mem, .Pe, .Resh, .Qof, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Kaf, .Yod],
    [.Zayin, .Qof, .NunFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Bet, .Dalet],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 100 ∧ verseTotal .Hebrew v0_102 = 7486 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:19 (Pym 83, 6778). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Tav, .Vav],
    [.Alef, .Shin, .Tav],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.He, .Resh, .He],
    [.Lamed, .Lamed, .Tav],
    [.Vav, .Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Ayin, .He],
    [.Alef, .Lamed],
    [.He, .Lamed, .Qof, .Het],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav],
    [.Het, .Mem, .Yod, .He],
    [.Vav, .Alef, .Yod, .Shin, .He],
    [.Vav, .Tav, .Kaf, .Resh, .Ayin],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Kaf, .Yod],
    [.Nun, .He, .Pe, .Kaf, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Tsadi, .Resh, .Yod, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 83 ∧ verseTotal .Hebrew v0_103 = 6778 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:20 (Pym 56, 4801). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Ayin, .Tav],
    [.Mem, .Vav, .Tav, .He],
    [.Vav, .Tav, .Dalet, .Bet, .Resh, .Nun, .He],
    [.He, .Nun, .Tsadi, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Lamed, .Dalet, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Tav, .He],
    [.Lamed, .Bet, .He]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 56 ∧ verseTotal .Hebrew v0_104 = 4801 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:21 (Pym 60, 2966). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Alef, .Yod],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Gimel, .Lamed, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Lamed, .Qof, .Het],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Het, .Mem, .Yod, .He],
    [.Vav, .Alef, .Yod, .Shin, .He]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 60 ∧ verseTotal .Hebrew v0_105 = 2966 := ⟨rfl, rfl⟩

/-- 1 Samuel 4:22 (Pym 34, 1864). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Gimel, .Lamed, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Lamed, .Qof, .Het],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 34 ∧ verseTotal .Hebrew v0_106 = 1864 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:1 (Pym 43, 2484). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Mem, .Alef, .Bet, .NunFinal],
    [.He, .Ayin, .Zayin, .Resh],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet, .He]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 43 ∧ verseTotal .Hebrew v0_107 = 2484 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:2 (Pym 55, 3372). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Yod, .Gimel, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.Dalet, .Gimel, .Vav, .NunFinal]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 55 ∧ verseTotal .Hebrew v0_108 = 3372 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:3 (Pym 75, 4196). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Mem, .Vav],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Nun, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 75 ∧ verseTotal .Hebrew v0_109 = 4196 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:4 (Pym 93, 7072). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Nun, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Resh, .Alef, .Shin],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Vav, .Shin, .Tav, .Yod],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Kaf, .Resh, .Tav, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Pe, .Tav, .NunFinal],
    [.Resh, .Qof],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Nun, .Shin, .Alef, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 93 ∧ verseTotal .Hebrew v0_110 = 7072 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:5 (Pym 59, 2380). -/
def v0_111 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Resh, .Kaf, .Vav],
    [.Kaf, .He, .Nun, .Yod],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Pe, .Tav, .NunFinal],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Bet, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 59 ∧ verseTotal .Hebrew v0_111 = 2380 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:6 (Pym 54, 3157). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Bet, .Dalet],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Ayin, .Pe, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .Yod, .He]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 54 ∧ verseTotal .Hebrew v0_112 = 3157 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:7 (Pym 72, 3897). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Shin, .Tav, .He],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 72 ∧ verseTotal .Hebrew v0_113 = 3897 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:8 (Pym 101, 6758). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Gimel, .Tav],
    [.Yod, .Samekh, .Bet],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 101 ∧ verseTotal .Hebrew v0_114 = 6758 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:9 (Pym 80, 4294). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Samekh, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .He, .Vav, .Mem, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Pe, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 80 ∧ verseTotal .Hebrew v0_115 = 4294 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:10 (Pym 98, 5745). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Vav, .Alef],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.He, .Ayin, .Qof, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Samekh, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 98 ∧ verseTotal .Hebrew v0_116 = 5745 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:11 (Pym 114, 8220). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Mem, .Qof, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Tav],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Mem, .He, .Vav, .Mem, .Tav],
    [.Mem, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Bet, .Dalet, .He],
    [.Mem, .Alef, .Dalet],
    [.Yod, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 114 ∧ verseTotal .Hebrew v0_117 = 8220 := ⟨rfl, rfl⟩

/-- 1 Samuel 5:12 (Pym 41, 3615). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Tav, .Vav],
    [.He, .Kaf, .Vav],
    [.Bet, .Ayin, .Pe, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Shin, .Vav, .Ayin, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 41 ∧ verseTotal .Hebrew v0_118 = 3615 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:1 (Pym 31, 2224). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 31 ∧ verseTotal .Hebrew v0_119 = 2224 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:2 (Pym 65, 3532). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Dalet, .Ayin, .Nun, .Vav],
    [.Bet, .Mem, .He],
    [.Nun, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 65 ∧ verseTotal .Hebrew v0_120 = 3532 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:3 (Pym 88, 6754). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .MemFinal],
    [.Mem, .Shin, .Lamed, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Resh, .Yod, .Qof, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Shin, .Bet],
    [.Tav, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Shin, .MemFinal],
    [.Alef, .Zayin],
    [.Tav, .Resh, .Pe, .Alef, .Vav],
    [.Vav, .Nun, .Vav, .Dalet, .Ayin],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .Resh],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Kaf, .MemFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 88 ∧ verseTotal .Hebrew v0_121 = 6754 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:4 (Pym 86, 5711). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.He, .Alef, .Shin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Pe, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Ayin, .Kaf, .Bet, .Resh, .Yod],
    [.Zayin, .He, .Bet],
    [.Kaf, .Yod],
    [.Mem, .Gimel, .Pe, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Samekh, .Resh, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 86 ∧ verseTotal .Hebrew v0_122 = 5711 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:5 (Pym 97, 6396). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Tsadi, .Lamed, .Mem, .Yod],
    [.Ayin, .Pe, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tsadi, .Lamed, .Mem, .Yod],
    [.Ayin, .Kaf, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Qof, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 97 ∧ verseTotal .Hebrew v0_123 = 6396 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:6 (Pym 67, 4392). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Kaf, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Bet, .Dalet, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Tav, .Ayin, .Lamed, .Lamed],
    [.Bet, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 67 ∧ verseTotal .Hebrew v0_124 = 4392 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:7 (Pym 91, 8116). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Het, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Ayin, .Gimel, .Lamed, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Pe, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Vav, .Alef, .Samekh, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.Bet, .Ayin, .Gimel, .Lamed, .He],
    [.Vav, .He, .Shin, .Yod, .Bet, .Tav, .MemFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.He, .Bet, .Yod, .Tav, .He]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 91 ∧ verseTotal .Hebrew v0_125 = 8116 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:8 (Pym 81, 7187). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Bet, .Tav, .MemFinal],
    [.Lamed, .Vav],
    [.Alef, .Shin, .MemFinal],
    [.Tav, .Shin, .Yod, .Mem, .Vav],
    [.Bet, .Alef, .Resh, .Gimel, .Zayin],
    [.Mem, .Tsadi, .Dalet, .Vav],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Lamed, .KafFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 81 ∧ verseTotal .Hebrew v0_126 = 7187 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:9 (Pym 89, 4710). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Gimel, .Bet, .Vav, .Lamed, .Vav],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Vav, .Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Gimel, .Ayin, .He],
    [.Bet, .Nun, .Vav],
    [.Mem, .Qof, .Resh, .He],
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 89 ∧ verseTotal .Hebrew v0_127 = 4710 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:10 (Pym 56, 4317). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Shin, .Tav, .Yod],
    [.Pe, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .Vav, .MemFinal],
    [.Bet, .Ayin, .Gimel, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Bet, .Bet, .Yod, .Tav]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 56 ∧ verseTotal .Hebrew v0_128 = 4317 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:11 (Pym 55, 3390). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Gimel, .Zayin],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Kaf, .Bet, .Resh, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Lamed, .Mem, .Yod],
    [.Tet, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 55 ∧ verseTotal .Hebrew v0_129 = 3390 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:12 (Pym 95, 7129). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Resh, .Nun, .He],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Bet, .Mem, .Samekh, .Lamed, .He],
    [.Alef, .Het, .Tav],
    [.He, .Lamed, .Kaf, .Vav],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Gimel, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Vav, .Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 95 ∧ verseTotal .Hebrew v0_130 = 7129 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:13 (Pym 60, 4979). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Qof, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Lamed, .Resh, .Alef, .Vav, .Tav]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 60 ∧ verseTotal .Hebrew v0_131 = 4979 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:14 (Pym 81, 5480). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Gimel, .Lamed, .He],
    [.Bet, .Alef, .He],
    [.Alef, .Lamed],
    [.Shin, .Dalet, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Yod, .Tav],
    [.He, .Shin, .Mem, .Shin, .Yod],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Bet, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Qof, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 81 ∧ verseTotal .Hebrew v0_132 = 5480 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:15 (Pym 107, 5903). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Vav, .Resh, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Gimel, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Shin, .Mem, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.He, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 107 ∧ verseTotal .Hebrew v0_133 = 5903 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:16 (Pym 36, 2571). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Resh, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 36 ∧ verseTotal .Hebrew v0_134 = 2571 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:17 (Pym 75, 4297). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tet, .Het, .Resh, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Zayin, .He],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Gimel, .Tav],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 75 ∧ verseTotal .Hebrew v0_135 = 4297 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:18 (Pym 115, 7840). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Kaf, .Bet, .Resh, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Het, .Mem, .Shin, .Tav],
    [.He, .Samekh, .Resh, .Nun, .Yod, .MemFinal],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Pe, .Resh],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Bet, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Yod, .Het, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Yod, .Tav],
    [.He, .Shin, .Mem, .Shin, .Yod]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 115 ∧ verseTotal .Hebrew v0_136 = 7840 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:19 (Pym 83, 4555). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Bet, .Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Vav],
    [.Bet, .Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .Ayin, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Lamed, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 83 ∧ verseTotal .Hebrew v0_137 = 4555 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:20 (Pym 63, 3063). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Mem, .Yod],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Qof, .Dalet, .Vav, .Shin],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 63 ∧ verseTotal .Hebrew v0_138 = 3063 := ⟨rfl, rfl⟩

/-- 1 Samuel 6:21 (Pym 67, 4857). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Shin, .Bet, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Dalet, .Vav],
    [.He, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 67 ∧ verseTotal .Hebrew v0_139 = 4857 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:1 (Pym 86, 5695). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 86 ∧ verseTotal .Hebrew v0_140 = 5695 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:2 (Pym 72, 4799). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Shin, .Bet, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Nun, .He, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 72 ∧ verseTotal .Hebrew v0_141 = 4799 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:3 (Pym 122, 7786). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Nun, .Kaf, .Resh],
    [.Mem, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .He, .Vav],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Yod, .Tsadi, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 122 ∧ verseTotal .Hebrew v0_142 = 7786 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:4 (Pym 47, 3802). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Yod, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 47 ∧ verseTotal .Hebrew v0_143 = 3802 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:5 (Pym 46, 3184). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He],
    [.Vav, .Alef, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 46 ∧ verseTotal .Hebrew v0_144 = 3184 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:6 (Pym 92, 4836). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He],
    [.Vav, .Yod, .Shin, .Alef, .Bet, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tsadi, .Vav, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .MemFinal],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 92 ∧ verseTotal .Hebrew v0_145 = 4836 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:7 (Pym 85, 7320). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 85 ∧ verseTotal .Hebrew v0_146 = 7320 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:8 (Pym 62, 4081). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Het, .Resh, .Shin],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Zayin, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 62 ∧ verseTotal .Hebrew v0_147 = 4081 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:9 (Pym 70, 2393). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Tet, .Lamed, .He],
    [.Het, .Lamed, .Bet],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Nun, .He, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 70 ∧ verseTotal .Hebrew v0_148 = 2393 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:10 (Pym 94, 5125). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed, .He],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Gimel, .Shin, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Mem, .MemFinal],
    [.Vav, .Yod, .Nun, .Gimel, .Pe, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 94 ∧ verseTotal .Hebrew v0_149 = 5125 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:11 (Pym 52, 4558). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Kaf, .Resh]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 52 ∧ verseTotal .Hebrew v0_150 = 4558 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:12 (Pym 70, 4172). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Shin, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .He],
    [.Alef, .Bet, .NunFinal],
    [.He, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Dalet],
    [.He, .Nun, .He],
    [.Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 70 ∧ verseTotal .Hebrew v0_151 = 4172 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:13 (Pym 64, 3733). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin, .Vav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .He, .Yod],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 64 ∧ verseTotal .Hebrew v0_152 = 3733 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:14 (Pym 100, 8517). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet, .Nun, .He],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Tav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .NunFinal],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Alef, .Mem, .Resh, .Yod]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 100 ∧ verseTotal .Hebrew v0_153 = 8517 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:15 (Pym 26, 1868). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 26 ∧ verseTotal .Hebrew v0_154 = 1868 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:16 (Pym 61, 4069). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Yod],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Vav, .Samekh, .Bet, .Bet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Qof, .Vav, .Mem, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 61 ∧ verseTotal .Hebrew v0_155 = 4069 := ⟨rfl, rfl⟩

/-- 1 Samuel 7:17 (Pym 47, 4750). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet, .Tav, .Vav],
    [.He, .Resh, .Mem, .Tav, .He],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 47 ∧ verseTotal .Hebrew v0_156 = 4750 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:1 (Pym 37, 2921). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Zayin, .Qof, .NunFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 37 ∧ verseTotal .Hebrew v0_157 = 2921 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:2 (Pym 42, 2490). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Vav, .Alef, .Lamed],
    [.Vav, .Shin, .MemFinal],
    [.Mem, .Shin, .Nun, .He, .Vav],
    [.Alef, .Bet, .Yod, .He],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 42 ∧ verseTotal .Hebrew v0_158 = 2490 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:3 (Pym 44, 1717). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Bet, .Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Yod, .Tet, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Bet, .Tsadi, .Ayin],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Shin, .Het, .Dalet],
    [.Vav, .Yod, .Tet, .Vav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 44 ∧ verseTotal .Hebrew v0_159 = 1717 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:4 (Pym 35, 2455). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Mem, .Tav, .He]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 35 ∧ verseTotal .Hebrew v0_160 = 2455 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:5 (Pym 64, 3384). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Zayin, .Qof, .Nun, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Ayin, .Tav, .He],
    [.Shin, .Yod, .Mem, .He],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Pe, .Tet, .Nun, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 64 ∧ verseTotal .Hebrew v0_161 = 3384 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:6 (Pym 58, 3880). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.Tav, .Nun, .He],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Pe, .Tet, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 58 ∧ verseTotal .Hebrew v0_162 = 3880 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:7 (Pym 70, 3675). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Mem, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 70 ∧ verseTotal .Hebrew v0_163 = 3675 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:8 (Pym 79, 4273). -/
def v0_164 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.He, .Ayin, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.He, .Mem, .He],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 79 ∧ verseTotal .Hebrew v0_164 = 4273 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:9 (Pym 54, 3503). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed, .MemFinal],
    [.Alef, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Ayin, .Dalet],
    [.Tav, .Ayin, .Yod, .Dalet],
    [.Bet, .He, .MemFinal],
    [.Vav, .He, .Gimel, .Dalet, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 54 ∧ verseTotal .Hebrew v0_165 = 3503 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:10 (Pym 40, 2396). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Shin, .Alef, .Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Vav],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 40 ∧ verseTotal .Hebrew v0_166 = 2396 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:11 (Pym 74, 5031). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Yod, .Qof, .Het],
    [.Vav, .Shin, .MemFinal],
    [.Lamed, .Vav],
    [.Bet, .Mem, .Resh, .Kaf, .Bet, .Tav, .Vav],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Resh, .Tsadi, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Vav]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 74 ∧ verseTotal .Hebrew v0_167 = 5031 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:12 (Pym 67, 5593). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Vav, .MemFinal],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Resh, .Shin],
    [.Het, .Resh, .Yod, .Shin, .Vav],
    [.Vav, .Lamed, .Qof, .Tsadi, .Resh],
    [.Qof, .Tsadi, .Yod, .Resh, .Vav],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Resh, .Kaf, .Bet, .Vav]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 67 ∧ verseTotal .Hebrew v0_168 = 5593 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:13 (Pym 32, 2781). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Yod, .Qof, .Het],
    [.Lamed, .Resh, .Qof, .Het, .Vav, .Tav],
    [.Vav, .Lamed, .Tet, .Bet, .Het, .Vav, .Tav],
    [.Vav, .Lamed, .Alef, .Pe, .Vav, .Tav]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 32 ∧ verseTotal .Hebrew v0_169 = 2781 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:14 (Pym 45, 3235). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Dalet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Resh, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Yod, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Yod, .Qof, .Het],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 45 ∧ verseTotal .Hebrew v0_170 = 3235 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:15 (Pym 36, 2279). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Ayin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Kaf, .MemFinal],
    [.Yod, .Ayin, .Shin, .Resh],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Samekh, .Resh, .Yod, .Samekh, .Yod, .Vav],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 36 ∧ verseTotal .Hebrew v0_171 = 2279 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:16 (Pym 60, 4346). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Pe, .Het, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Het, .Vav, .Resh, .Yod, .Kaf, .MemFinal],
    [.He, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Vav, .Resh, .Yod, .Kaf, .MemFinal],
    [.Yod, .Qof, .Het],
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 60 ∧ verseTotal .Hebrew v0_172 = 4346 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:17 (Pym 25, 1841). -/
def v0_173 : VerseOf .Hebrew := [
    [.Tsadi, .Alef, .Nun, .Kaf, .MemFinal],
    [.Yod, .Ayin, .Shin, .Resh],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 25 ∧ verseTotal .Hebrew v0_173 = 1841 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:18 (Pym 58, 3033). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Ayin, .Qof, .Tav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 58 ∧ verseTotal .Hebrew v0_174 = 3033 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:19 (Pym 46, 1834). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .Nun, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 46 ∧ verseTotal .Hebrew v0_175 = 1834 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:20 (Pym 56, 2418). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Tet, .Nun, .Vav],
    [.Mem, .Lamed, .Kaf, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .Nun, .Vav]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 56 ∧ verseTotal .Hebrew v0_176 = 2418 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:21 (Pym 36, 1943). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 36 ∧ verseTotal .Hebrew v0_177 = 1943 := ⟨rfl, rfl⟩

/-- 1 Samuel 8:22 (Pym 68, 4195). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .He, .Mem, .Lamed, .Kaf, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Yod, .Resh, .Vav]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 68 ∧ verseTotal .Hebrew v0_178 = 4195 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:1 (Pym 64, 3523). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .NunFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Qof, .Yod, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Vav, .Resh, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Pe, .Yod, .Het],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Mem, .Yod, .Nun, .Yod],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 64 ∧ verseTotal .Hebrew v0_179 = 3523 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:2 (Pym 66, 2988). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Vav],
    [.He, .Yod, .He],
    [.Bet, .NunFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Het, .Vav, .Resh],
    [.Vav, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Shin, .Kaf, .Mem, .Vav],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Gimel, .Bet, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 66 ∧ verseTotal .Hebrew v0_180 = 2988 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:3 (Pym 76, 6483). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Bet, .Dalet, .Nun, .He],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Lamed, .Qof, .Yod, .Shin],
    [.Alef, .Bet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Tav, .Nun, .Tav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 76 ∧ verseTotal .Hebrew v0_181 = 6483 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:4 (Pym 73, 4195). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Mem, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 73 ∧ verseTotal .Hebrew v0_182 = 4195 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:5 (Pym 65, 3756). -/
def v0_183 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Bet, .Alef, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Vav, .PeFinal],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Kaf, .He],
    [.Vav, .Nun, .Shin, .Vav, .Bet, .He],
    [.Pe, .NunFinal],
    [.Yod, .Het, .Dalet, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Mem, .NunFinal],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Vav, .Dalet, .Alef, .Gimel],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 65 ∧ verseTotal .Hebrew v0_183 = 3756 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:6 (Pym 92, 5177). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Bet, .Vav, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Tav, .He],
    [.Nun, .Lamed, .Kaf, .He],
    [.Shin, .MemFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 92 ∧ verseTotal .Hebrew v0_184 = 5177 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:7 (Pym 77, 3838). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Lamed, .KafFinal],
    [.Vav, .Mem, .He],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.He, .Lamed, .Het, .MemFinal],
    [.Alef, .Zayin, .Lamed],
    [.Mem, .Kaf, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Tav, .Shin, .Vav, .Resh, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .He],
    [.Alef, .Tav, .Nun, .Vav]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 77 ∧ verseTotal .Hebrew v0_185 = 3838 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:8 (Pym 74, 5254). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Resh, .Bet, .Ayin],
    [.Shin, .Qof, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Nun, .Vav]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 74 ∧ verseTotal .Hebrew v0_186 = 5254 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:9 (Pym 73, 3787). -/
def v0_187 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .Lamed, .Kaf, .Tav, .Vav],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Ayin, .Dalet],
    [.He, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Lamed, .Nun, .Bet, .Yod, .Alef],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .He]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 73 ∧ verseTotal .Hebrew v0_187 = 3787 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:10 (Pym 53, 2984). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav],
    [.Tet, .Vav, .Bet],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Lamed, .Kaf, .He],
    [.Nun, .Lamed, .Kaf, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 53 ∧ verseTotal .Hebrew v0_188 = 2984 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:11 (Pym 60, 3369). -/
def v0_189 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Lamed, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Mem, .He],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Nun, .Ayin, .Resh, .Vav, .Tav],
    [.Yod, .Tsadi, .Alef, .Vav, .Tav],
    [.Lamed, .Shin, .Alef, .Bet],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He, .NunFinal],
    [.He, .Yod, .Shin],
    [.Bet, .Zayin, .He],
    [.He, .Resh, .Alef, .He]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 60 ∧ verseTotal .Hebrew v0_189 = 3369 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:12 (Pym 62, 3721). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Nun, .Yod, .Nun, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Nun, .He],
    [.Yod, .Shin],
    [.He, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .He, .Resh],
    [.Ayin, .Tav, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Alef],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Kaf, .Yod],
    [.Zayin, .Bet, .Het],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Bet, .Bet, .Mem, .He]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 62 ∧ verseTotal .Hebrew v0_190 = 3721 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:13 (Pym 109, 5758). -/
def v0_191 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Alef, .Kaf, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .NunFinal],
    [.Tav, .Mem, .Tsadi, .Alef, .Vav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.He, .Bet, .Mem, .Tav, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.He, .Zayin, .Bet, .Het],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Qof, .Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Ayin, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Vav],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.Tav, .Mem, .Tsadi, .Alef, .Vav, .NunFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 109 ∧ verseTotal .Hebrew v0_191 = 5758 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:14 (Pym 51, 3126). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Mem, .He],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Bet, .Mem, .He]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 51 ∧ verseTotal .Hebrew v0_192 = 3126 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:15 (Pym 39, 1762). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Zayin, .NunFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Vav, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 39 ∧ verseTotal .Hebrew v0_193 = 1762 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:16 (Pym 92, 7299). -/
def v0_194 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Mem, .Shin, .Het, .Tav, .Vav],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Alef, .He],
    [.Tsadi, .Ayin, .Qof, .Tav, .Vav],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 92 ∧ verseTotal .Hebrew v0_194 = 7299 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:17 (Pym 53, 3583). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Nun, .He, .Vav],
    [.He, .Nun, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Zayin, .He],
    [.Yod, .Ayin, .Tsadi, .Resh],
    [.Bet, .Ayin, .Mem, .Yod]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 53 ∧ verseTotal .Hebrew v0_195 = 3583 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:18 (Pym 48, 3458). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Resh, .Alef, .He]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 48 ∧ verseTotal .Hebrew v0_196 = 3458 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:19 (Pym 80, 4564). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Resh, .Alef, .He],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Bet, .Mem, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Mem, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod, .KafFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 80 ∧ verseTotal .Hebrew v0_197 = 4564 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:20 (Pym 80, 5825). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.He, .Alef, .Bet, .Dalet, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Vav, .Lamed, .Mem, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Mem, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Vav, .Alef],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 80 ∧ verseTotal .Hebrew v0_198 = 5825 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:21 (Pym 90, 5678). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .Mem, .Yod, .Nun, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Qof, .Tet, .Nun, .Yod],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Tav, .Yod],
    [.He, .Tsadi, .Ayin, .Resh, .He],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Shin, .Bet, .Tet, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 90 ∧ verseTotal .Hebrew v0_199 = 5678 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:22 (Pym 68, 5455). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Tav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Qof, .Resh, .Vav, .Alef, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Kaf, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 68 ∧ verseTotal .Hebrew v0_200 = 5455 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:23 (Pym 53, 5149). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Tet, .Bet, .Het],
    [.Tav, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 53 ∧ verseTotal .Hebrew v0_201 = 5149 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:24 (Pym 105, 6384). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .MemFinal],
    [.He, .Tet, .Bet, .Het],
    [.Alef, .Tav],
    [.He, .Shin, .Vav, .Qof],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.He, .Nun, .Shin, .Alef, .Resh],
    [.Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Shin, .Mem, .Vav, .Resh],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 105 ∧ verseTotal .Hebrew v0_202 = 6384 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:25 (Pym 30, 1383). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Mem, .He, .Bet, .Mem, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Gimel]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 30 ∧ verseTotal .Hebrew v0_203 = 1383 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:26 (Pym 84, 4832). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Mem, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Het, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Gimel],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .Mem, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Het, .Vav, .Tsadi, .He]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 84 ∧ verseTotal .Hebrew v0_204 = 4832 := ⟨rfl, rfl⟩

/-- 1 Samuel 9:27 (Pym 83, 4929). -/
def v0_205 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Yod, .Vav, .Resh, .Dalet, .Yod, .MemFinal],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Mem, .Dalet],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Mem, .Yod, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 83 ∧ verseTotal .Hebrew v0_205 = 4929 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:1 (Pym 64, 4051). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Pe, .KafFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Qof, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 64 ∧ verseTotal .Hebrew v0_206 = 4051 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:2 (Pym 126, 9036). -/
def v0_207 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Kaf, .Tav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Mem, .Tsadi, .Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Qof, .Bet, .Resh, .Tav],
    [.Resh, .Het, .Lamed],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Tsadi, .Lamed, .Tsadi, .Het],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tet, .Shin],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Vav, .Dalet, .Alef, .Gimel],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 126 ∧ verseTotal .Hebrew v0_207 = 9036 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:3 (Pym 108, 8095). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Pe, .Tav],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Vav, .Bet, .Alef, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Tav, .Bet, .Vav, .Resh],
    [.Vav, .Mem, .Tsadi, .Alef, .Vav, .KafFinal],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Nun, .Shin, .Alef],
    [.Shin, .Lamed, .Shin, .He],
    [.Gimel, .Dalet, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet],
    [.Nun, .Shin, .Alef],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Kaf, .Kaf, .Resh, .Vav, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet],
    [.Nun, .Shin, .Alef],
    [.Nun, .Bet, .Lamed],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 108 ∧ verseTotal .Hebrew v0_208 = 8095 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:4 (Pym 34, 2787). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .Tav, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 34 ∧ verseTotal .Hebrew v0_209 = 2787 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:5 (Pym 106, 6628). -/
def v0_210 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh],
    [.Kaf, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Nun, .Tsadi, .Bet, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Alef, .KafFinal],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Pe, .Gimel, .Ayin, .Tav],
    [.Het, .Bet, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Mem, .He, .Bet, .Mem, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Tav, .PeFinal],
    [.Vav, .Het, .Lamed, .Yod, .Lamed],
    [.Vav, .Kaf, .Nun, .Vav, .Resh],
    [.Vav, .He, .Mem, .He],
    [.Mem, .Tav, .Nun, .Bet, .Alef, .Yod, .MemFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 106 ∧ verseTotal .Hebrew v0_210 = 6628 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:6 (Pym 39, 2643). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Lamed, .Het, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Tav, .Nun, .Bet, .Yod, .Tav],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .Nun, .He, .Pe, .Kaf, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 39 ∧ verseTotal .Hebrew v0_211 = 2643 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:7 (Pym 49, 3169). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Yod, .Nun, .He],
    [.He, .Alef, .Tav, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 49 ∧ verseTotal .Hebrew v0_212 = 3169 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:8 (Pym 92, 6522). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Vav, .Het, .Lamed],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 92 ∧ verseTotal .Hebrew v0_213 = 6522 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:9 (Pym 67, 3447). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .He, .Pe, .Nun, .Tav, .Vav],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Mem, .Ayin, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet],
    [.Alef, .Het, .Resh],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Tav, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 67 ∧ verseTotal .Hebrew v0_214 = 3447 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:10 (Pym 59, 3683). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.He, .Gimel, .Bet, .Ayin, .Tav, .He],
    [.Vav, .He, .Nun, .He],
    [.Het, .Bet, .Lamed],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Tav, .Tsadi, .Lamed, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 59 ∧ verseTotal .Hebrew v0_215 = 3683 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:11 (Pym 85, 3989). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Dalet, .Ayin, .Vav],
    [.Mem, .Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .He],
    [.Zayin, .He],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Qof, .Yod, .Shin],
    [.He, .Gimel, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 85 ∧ verseTotal .Hebrew v0_216 = 3989 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:12 (Pym 48, 2678). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .Mem, .Yod],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Mem, .Shin, .Lamed],
    [.He, .Gimel, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Nun, .Bet, .Alef, .Yod, .MemFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 48 ∧ verseTotal .Hebrew v0_217 = 2678 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:13 (Pym 19, 1040). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Mem, .He, .Tav, .Nun, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Bet, .Mem, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 19 ∧ verseTotal .Hebrew v0_218 = 1040 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:14 (Pym 69, 4342). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Alef, .NunFinal],
    [.He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Vav, .Nun, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 69 ∧ verseTotal .Hebrew v0_219 = 4342 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:15 (Pym 34, 1479). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Mem, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 34 ∧ verseTotal .Hebrew v0_220 = 1479 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:16 (Pym 69, 3771). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet, .Vav],
    [.He, .Gimel, .Dalet],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 69 ∧ verseTotal .Hebrew v0_221 = 3771 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:17 (Pym 26, 1446). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 26 ∧ verseTotal .Hebrew v0_222 = 1446 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:18 (Pym 96, 6065). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Lamed, .Het, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 96 ∧ verseTotal .Hebrew v0_223 = 6065 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:19 (Pym 107, 7730). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Alef, .Samekh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Resh, .Ayin, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tsadi, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Pe, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 107 ∧ verseTotal .Hebrew v0_224 = 7730 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:20 (Pym 36, 2541). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Shin, .Bet, .Tet],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 36 ∧ verseTotal .Hebrew v0_225 = 2541 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:21 (Pym 65, 5114). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tet],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Vav, .Tav, .Lamed, .Kaf, .Dalet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Tet, .Resh, .Yod],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .NunFinal],
    [.Qof, .Yod, .Shin],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 65 ∧ verseTotal .Hebrew v0_226 = 5114 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:22 (Pym 52, 1487). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.He, .Bet, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.He, .Lamed, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Nun, .Het, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 52 ∧ verseTotal .Hebrew v0_227 = 1487 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:23 (Pym 48, 2676). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Tsadi, .Vav],
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Gimel, .Bet, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Shin, .Kaf, .Mem, .Vav],
    [.Vav, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 48 ∧ verseTotal .Hebrew v0_228 = 2676 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:24 (Pym 73, 3403). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh],
    [.Bet, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .He, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Resh, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 73 ∧ verseTotal .Hebrew v0_229 = 3403 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:25 (Pym 72, 4781). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Nun, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 72 ∧ verseTotal .Hebrew v0_230 = 4781 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:26 (Pym 47, 2394). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Gimel, .Bet, .Ayin, .Tav, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Ayin, .Mem, .Vav],
    [.He, .Het, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Gimel, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Lamed, .Bet, .MemFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 47 ∧ verseTotal .Hebrew v0_231 = 2394 := ⟨rfl, rfl⟩

/-- 1 Samuel 10:27 (Pym 52, 1795). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Zayin, .He],
    [.Vav, .Yod, .Bet, .Zayin, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Mem, .Het, .Resh, .Yod, .Shin]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 52 ∧ verseTotal .Hebrew v0_232 = 1795 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:1 (Pym 63, 4103). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Nun, .Het, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Bet, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Nun, .Het, .Shin],
    [.Kaf, .Resh, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 63 ∧ verseTotal .Hebrew v0_233 = 4103 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:2 (Pym 66, 4486). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Het, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Nun, .Yod],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Alef, .Kaf, .Resh, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Qof, .Vav, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .He],
    [.Het, .Resh, .Pe, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 66 ∧ verseTotal .Hebrew v0_234 = 4486 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:3 (Pym 81, 4431). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.He, .Resh, .PeFinal],
    [.Lamed, .Nun, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Lamed, .Het, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 81 ∧ verseTotal .Hebrew v0_235 = 4431 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:4 (Pym 61, 2766). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 61 ∧ verseTotal .Hebrew v0_236 = 2766 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:5 (Pym 66, 3881). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Bet, .Qof, .Resh],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Kaf, .Vav],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Bet, .Yod, .Shin]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 66 ∧ verseTotal .Hebrew v0_237 = 3881 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:6 (Pym 46, 2748). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Lamed, .Het],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 46 ∧ verseTotal .Hebrew v0_238 = 2748 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:7 (Pym 115, 5997). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Tsadi, .Mem, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Vav, .Yod, .Nun, .Tav, .Het, .He, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Het, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Bet, .Qof, .Resh, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Pe, .Het, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 115 ∧ verseTotal .Hebrew v0_239 = 5997 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:8 (Pym 50, 3317). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .MemFinal],
    [.Bet, .Bet, .Zayin, .Qof],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 50 ∧ verseTotal .Hebrew v0_240 = 3317 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:9 (Pym 93, 5511). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Mem, .Het, .Resh],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Bet, .Het, .MemFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Alef, .Nun, .Shin, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 93 ∧ verseTotal .Hebrew v0_241 = 5511 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:10 (Pym 48, 2642). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Mem, .Het, .Resh],
    [.Nun, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 48 ∧ verseTotal .Hebrew v0_242 = 2642 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:11 (Pym 106, 7604). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Bet, .Alef, .Shin, .Mem, .Resh, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Het, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Tsadi, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh, .Vav],
    [.Bet, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 106 ∧ verseTotal .Hebrew v0_243 = 7604 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:12 (Pym 49, 3087). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .Yod],
    [.He, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Tav, .Nun, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Mem, .Yod, .Tav, .MemFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 49 ∧ verseTotal .Hebrew v0_244 = 3087 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:13 (Pym 49, 3283). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 49 ∧ verseTotal .Hebrew v0_245 = 3283 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:14 (Pym 41, 1832). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Nun, .Het, .Dalet, .Shin],
    [.Shin, .MemFinal],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 41 ∧ verseTotal .Hebrew v0_246 = 1832 := ⟨rfl, rfl⟩

/-- 1 Samuel 11:15 (Pym 96, 4942). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .Kaf, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Shin, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Shin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 96 ∧ verseTotal .Hebrew v0_247 = 4942 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:1 (Pym 59, 3997). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Qof, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Mem, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 59 ∧ verseTotal .Hebrew v0_248 = 3997 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:2 (Pym 78, 5026). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Zayin, .Qof, .Nun, .Tav, .Yod],
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Nun, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .Nun, .Ayin, .Resh, .Yod],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 78 ∧ verseTotal .Hebrew v0_249 = 5026 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:3 (Pym 102, 7292). -/
def v0_250 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Nun, .Vav],
    [.Bet, .Yod],
    [.Nun, .Gimel, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Mem, .Shin, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.Shin, .Vav, .Resh],
    [.Mem, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Vav, .Het, .Mem, .Vav, .Resh],
    [.Mem, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod],
    [.Ayin, .Shin, .Qof, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Resh, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Mem, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Kaf, .Pe, .Resh],
    [.Vav, .Alef, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Vav],
    [.Vav, .Alef, .Shin, .Yod, .Bet],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 102 ∧ verseTotal .Hebrew v0_250 = 7292 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:4 (Pym 41, 3041). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Qof, .Tav, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Tsadi, .Vav, .Tav, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Tav],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 41 ∧ verseTotal .Hebrew v0_251 = 3041 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:5 (Pym 59, 2108). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Shin, .Yod, .Het, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Dalet]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 59 ∧ verseTotal .Hebrew v0_252 = 2108 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:6 (Pym 62, 5293). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 62 ∧ verseTotal .Hebrew v0_253 = 5293 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:7 (Pym 61, 5352). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Vav, .Alef, .Shin, .Pe, .Tet, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 61 ∧ verseTotal .Hebrew v0_254 = 5352 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:8 (Pym 90, 5602). -/
def v0_255 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 90 ∧ verseTotal .Hebrew v0_255 = 5602 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:9 (Pym 72, 4014). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Mem, .Kaf, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .MemFinal]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 72 ∧ verseTotal .Hebrew v0_256 = 4014 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:10 (Pym 83, 4614). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 83 ∧ verseTotal .Hebrew v0_257 = 4614 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:11 (Pym 67, 4826). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .Dalet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Pe, .Tav, .Het],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Bet, .Tet, .Het]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 67 ∧ verseTotal .Hebrew v0_258 = 4826 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:12 (Pym 67, 2890). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Het, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Kaf, .MemFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 67 ∧ verseTotal .Hebrew v0_259 = 2890 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:13 (Pym 46, 3911). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .Tav, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 46 ∧ verseTotal .Hebrew v0_260 = 3911 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:14 (Pym 88, 6399). -/
def v0_261 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Qof, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 88 ∧ verseTotal .Hebrew v0_261 = 6399 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:15 (Pym 54, 3280). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Resh, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Bet, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 54 ∧ verseTotal .Hebrew v0_262 = 3280 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:16 (Pym 46, 3053). -/
def v0_263 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Ayin, .Tav, .He],
    [.He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 46 ∧ verseTotal .Hebrew v0_263 = 3053 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:17 (Pym 84, 5488). -/
def v0_264 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Het, .Tet, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Qof, .Lamed, .Vav, .Tav],
    [.Vav, .Mem, .Tet, .Resh],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .Tav, .Kaf, .MemFinal],
    [.Resh, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 84 ∧ verseTotal .Hebrew v0_264 = 5488 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:18 (Pym 66, 3751). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Lamed, .Tav],
    [.Vav, .Mem, .Tet, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Yod, .Resh, .Alef],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 66 ∧ verseTotal .Hebrew v0_265 = 3751 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:19 (Pym 80, 3901). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Nun, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Pe, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Nun, .Vav],
    [.Resh, .Ayin, .He],
    [.Lamed, .Shin, .Alef, .Lamed],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 80 ∧ verseTotal .Hebrew v0_266 = 3901 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:20 (Pym 80, 5937). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Vav, .Resh, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 80 ∧ verseTotal .Hebrew v0_267 = 5937 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:21 (Pym 45, 2712). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Tav, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Tav, .He, .Vav],
    [.He, .Mem, .He]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 45 ∧ verseTotal .Hebrew v0_268 = 2712 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:22 (Pym 54, 3148). -/
def v0_269 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Shin, .Mem, .Vav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 54 ∧ verseTotal .Hebrew v0_269 = 3148 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:23 (Pym 63, 3031). -/
def v0_270 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Mem, .Het, .Tet, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Het, .Dalet, .Lamed],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet, .Kaf, .MemFinal],
    [.Vav, .He, .Vav, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Vav, .He, .Yod, .Shin, .Resh, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 63 ∧ verseTotal .Hebrew v0_270 = 3031 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:24 (Pym 51, 3534). -/
def v0_271 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Alef, .Mem, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 51 ∧ verseTotal .Hebrew v0_271 = 3534 := ⟨rfl, rfl⟩

/-- 1 Samuel 12:25 (Pym 26, 2221). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Resh, .Ayin],
    [.Tav, .Resh, .Ayin, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Kaf, .MemFinal],
    [.Tav, .Samekh, .Pe, .Vav]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 26 ∧ verseTotal .Hebrew v0_272 = 2221 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:1 (Pym 32, 2689). -/
def v0_273 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Nun, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 32 ∧ verseTotal .Hebrew v0_273 = 2689 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:2 (Pym 100, 6939). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Bet, .Mem, .Kaf, .Mem, .Shin],
    [.Vav, .Bet, .He, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.He, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Gimel, .Bet, .Ayin, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 100 ∧ verseTotal .Hebrew v0_274 = 6939 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:3 (Pym 74, 6708). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Nun, .Tsadi, .Yod, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 74 ∧ verseTotal .Hebrew v0_275 = 6708 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:4 (Pym 76, 5893). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Tsadi, .Yod, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Bet, .Alef, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 76 ∧ verseTotal .Hebrew v0_276 = 5893 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:5 (Pym 95, 8102). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Kaf, .Mem, .Shin],
    [.Qof, .Dalet, .Mem, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 95 ∧ verseTotal .Hebrew v0_277 = 8102 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:6 (Pym 69, 4455). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Shin],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tav, .Het, .Bet, .Alef, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Mem, .Ayin, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Vav, .Het, .Yod, .MemFinal],
    [.Vav, .Bet, .Samekh, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Resh, .Het, .Yod, .MemFinal],
    [.Vav, .Bet, .Bet, .Resh, .Vav, .Tav]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 69 ∧ verseTotal .Hebrew v0_278 = 4455 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:7 (Pym 57, 2848). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Gimel, .Dalet],
    [.Vav, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Het, .Resh, .Dalet, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 57 ∧ verseTotal .Hebrew v0_279 = 2848 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:8 (Pym 53, 2909). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Het, .Lamed],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Alef],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Yod, .Pe, .TsadiFinal],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 53 ∧ verseTotal .Hebrew v0_280 = 2909 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:9 (Pym 35, 1716). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 35 ∧ verseTotal .Hebrew v0_281 = 1716 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:10 (Pym 49, 3043). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Alef],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Lamed, .Bet, .Resh, .Kaf, .Vav]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 49 ∧ verseTotal .Hebrew v0_282 = 3043 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:11 (Pym 80, 5827). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Pe, .TsadiFinal],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Tav],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Yod, .MemFinal],
    [.Mem, .Kaf, .Mem, .Shin]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 80 ∧ verseTotal .Hebrew v0_283 = 5827 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:12 (Pym 55, 3385). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Ayin, .Tav, .He],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Het, .Lamed, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .Alef, .Pe, .Qof],
    [.Vav, .Alef, .Ayin, .Lamed, .He],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 55 ∧ verseTotal .Hebrew v0_284 = 3385 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:13 (Pym 82, 6538). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Samekh, .Kaf, .Lamed, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 82 ∧ verseTotal .Hebrew v0_285 = 6538 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:14 (Pym 73, 4950). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Bet, .Qof, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 73 ∧ verseTotal .Hebrew v0_286 = 4950 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:15 (Pym 63, 4220). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 63 ∧ verseTotal .Hebrew v0_287 = 4220 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:16 (Pym 55, 3303). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Ayin, .Mem, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Bet, .Ayin],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Het, .Nun, .Vav],
    [.Bet, .Mem, .Kaf, .Mem, .Shin]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 55 ∧ verseTotal .Hebrew v0_288 = 3303 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:17 (Pym 59, 5061). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Mem, .Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Alef, .Het, .Dalet],
    [.Yod, .Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .Pe, .Resh, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Shin, .Vav, .Ayin, .Lamed]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 59 ∧ verseTotal .Hebrew v0_289 = 5061 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:18 (Pym 63, 3631). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Alef, .Shin],
    [.Alef, .Het, .Dalet],
    [.Yod, .Pe, .Nun, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Vav, .He, .Resh, .Alef, .Shin],
    [.Alef, .Het, .Dalet],
    [.Yod, .Pe, .Nun, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.He, .Nun, .Shin, .Qof, .PeFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Yod],
    [.He, .Tsadi, .Bet, .Ayin, .Yod, .MemFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 63 ∧ verseTotal .Hebrew v0_290 = 3631 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:19 (Pym 53, 4229). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Het, .Resh, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .Ayin, .Shin, .Vav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Alef, .Vav],
    [.Het, .Nun, .Yod, .Tav]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 53 ∧ verseTotal .Hebrew v0_291 = 4229 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:20 (Pym 58, 6655). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Tet, .Vav, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Mem, .Het, .Resh, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Dalet, .Mem, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Het, .Resh, .Shin, .Tav, .Vav]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 58 ∧ verseTotal .Hebrew v0_292 = 6655 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:21 (Pym 56, 4402). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Pe, .Tsadi, .Yod, .Resh, .He],
    [.Pe, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Resh, .Shin, .Tav],
    [.Vav, .Lamed, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Lamed, .Shin],
    [.Qof, .Lamed, .Shin, .Vav, .NunFinal],
    [.Vav, .Lamed, .He, .Qof, .Resh, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Tsadi, .Yod, .Bet],
    [.He, .Dalet, .Resh, .Bet, .NunFinal]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 56 ∧ verseTotal .Hebrew v0_293 = 4402 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:22 (Pym 73, 5361). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Het, .Resh, .Bet],
    [.Vav, .Het, .Nun, .Yod, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Tav, .Mem, .Tsadi, .Alef],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Lamed, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 73 ∧ verseTotal .Hebrew v0_294 = 5361 := ⟨rfl, rfl⟩

/-- 1 Samuel 13:23 (Pym 23, 1842). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Tsadi, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Mem, .Kaf, .Mem, .Shin]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 23 ∧ verseTotal .Hebrew v0_295 = 1842 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:1 (Pym 79, 4401). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Lamed, .Kaf, .He],
    [.Vav, .Nun, .Ayin, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Lamed, .Zayin],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 79 ∧ verseTotal .Hebrew v0_296 = 4401 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:2 (Pym 55, 4970). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Resh, .Mem, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Gimel, .Resh, .Vav, .NunFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 55 ∧ verseTotal .Hebrew v0_297 = 4970 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:3 (Pym 70, 2310). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Tet, .Vav, .Bet],
    [.Alef, .Het, .Yod],
    [.Alef, .Yod, .Kaf, .Bet, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .He, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Nun, .Shin, .Alef],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 70 ∧ verseTotal .Hebrew v0_298 = 2310 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:4 (Pym 87, 6409). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Shin],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .NunFinal],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Mem, .He, .Ayin, .Bet, .Resh],
    [.Mem, .Zayin, .He],
    [.Vav, .Shin, .NunFinal],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Mem, .He, .Ayin, .Bet, .Resh],
    [.Mem, .Zayin, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Bet, .Vav, .Tsadi, .TsadiFinal],
    [.Vav, .Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Samekh, .Nun, .He]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 87 ∧ verseTotal .Hebrew v0_299 = 6409 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:5 (Pym 38, 1621). -/
def v0_300 : VerseOf .Hebrew := [
    [.He, .Shin, .NunFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Mem, .Tsadi, .Vav, .Qof],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Mem, .Vav, .Lamed],
    [.Mem, .Kaf, .Mem, .Shin],
    [.Vav, .He, .Alef, .Het, .Dalet],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Mem, .Vav, .Lamed],
    [.Gimel, .Bet, .Ayin]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 38 ∧ verseTotal .Hebrew v0_300 = 1621 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:6 (Pym 93, 4348). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Lamed, .Kaf, .He],
    [.Vav, .Nun, .Ayin, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Bet],
    [.He, .Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Tsadi, .Vav, .Resh],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Bet, .Resh, .Bet],
    [.Alef, .Vav],
    [.Bet, .Mem, .Ayin, .Tet]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 93 ∧ verseTotal .Hebrew v0_301 = 4348 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:7 (Pym 44, 2125). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Nun, .Tet, .He],
    [.Lamed, .KafFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Lamed, .Bet, .Bet, .KafFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 44 ∧ verseTotal .Hebrew v0_302 = 2125 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:8 (Pym 44, 1953). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 44 ∧ verseTotal .Hebrew v0_303 = 1953 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:9 (Pym 54, 2117). -/
def v0_304 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Dalet, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.He, .Gimel, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Mem, .Dalet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Ayin, .Lamed, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 54 ∧ verseTotal .Hebrew v0_304 = 2117 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:10 (Pym 49, 1957). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Vav, .Zayin, .He],
    [.Lamed, .Nun, .Vav],
    [.He, .Alef, .Vav, .Tav]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 49 ∧ verseTotal .Hebrew v0_305 = 1957 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:11 (Pym 64, 4755). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Het, .Bet, .Alef, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 64 ∧ verseTotal .Hebrew v0_306 = 4755 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:12 (Pym 103, 6368). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Tsadi, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Vav, .Dalet, .Yod, .Ayin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 103 ∧ verseTotal .Hebrew v0_307 = 6368 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:13 (Pym 68, 4117). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Mem, .Mem, .Vav, .Tav, .Tav],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 68 ∧ verseTotal .Hebrew v0_308 = 4117 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:14 (Pym 57, 4211). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Kaf, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Kaf, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Bet, .Het, .Tsadi, .Yod],
    [.Mem, .Ayin, .Nun, .He],
    [.Tsadi, .Mem, .Dalet],
    [.Shin, .Dalet, .He]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 57 ∧ verseTotal .Hebrew v0_309 = 4211 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:15 (Pym 67, 4505). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Het, .Resh, .Dalet, .He],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Mem, .Tsadi, .Bet],
    [.Vav, .He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Het, .Resh, .Dalet, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Tav, .Resh, .Gimel, .Zayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Het, .Resh, .Dalet, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 67 ∧ verseTotal .Hebrew v0_310 = 4505 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:16 (Pym 46, 1862). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Tsadi, .Pe, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Gimel, .Bet, .Ayin, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.Nun, .Mem, .Vav, .Gimel],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .He, .Lamed, .MemFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 46 ∧ verseTotal .Hebrew v0_311 = 1862 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:17 (Pym 64, 3679). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Pe, .Qof, .Dalet, .Vav],
    [.Nun, .Alef],
    [.Vav, .Resh, .Alef, .Vav],
    [.Mem, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Mem, .Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 64 ∧ verseTotal .Hebrew v0_312 = 3679 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:18 (Pym 61, 2401). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Het, .Yod, .He],
    [.He, .Gimel, .Yod, .Shin, .He],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 61 ∧ verseTotal .Hebrew v0_313 = 2401 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:19 (Pym 71, 3552). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Dalet],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .He, .Mem, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Resh, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Samekh, .PeFinal],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 71 ∧ verseTotal .Hebrew v0_314 = 3552 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:20 (Pym 66, 3315). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.He, .Yod, .Tav, .He],
    [.Het, .Resh, .Bet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Mem, .He, .Vav, .Mem, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 66 ∧ verseTotal .Hebrew v0_315 = 3315 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:21 (Pym 79, 6024). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .Mem, .MemFinal],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Vav, .Nun, .Tav, .NunFinal]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 79 ∧ verseTotal .Hebrew v0_316 = 6024 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:22 (Pym 65, 3984). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Tav, .Het, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Qof, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 65 ∧ verseTotal .Hebrew v0_317 = 3984 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:23 (Pym 43, 2716). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Bet, .Resh, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 43 ∧ verseTotal .Hebrew v0_318 = 2716 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:24 (Pym 86, 5239). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Gimel, .Shin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Nun, .Qof, .Mem, .Tav, .Yod],
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tet, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 86 ∧ verseTotal .Hebrew v0_319 = 5239 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:25 (Pym 30, 1534). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Vav],
    [.Bet, .Yod, .Ayin, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Shin],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 30 ∧ verseTotal .Hebrew v0_320 = 1534 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:26 (Pym 54, 2583). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Yod, .Ayin, .Resh],
    [.Vav, .He, .Nun, .He],
    [.He, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Shin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 54 ∧ verseTotal .Hebrew v0_321 = 2583 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:27 (Pym 88, 6154). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Bet, .He, .Shin, .Bet, .Yod, .Ayin],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Qof, .Tsadi, .He],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Tet, .Bet, .Lamed],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Yod, .Ayin, .Resh, .Tav],
    [.He, .Dalet, .Bet, .Shin],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Yod, .Vav],
    [.Vav, .Tav, .Resh, .Alef, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 88 ∧ verseTotal .Hebrew v0_322 = 6154 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:28 (Pym 67, 4148). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Bet, .Ayin],
    [.He, .Shin, .Bet, .Yod, .Ayin],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Ayin, .PeFinal],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 67 ∧ verseTotal .Hebrew v0_323 = 4148 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:29 (Pym 52, 3409). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Kaf, .Resh],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Alef, .Vav],
    [.Nun, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Tet, .Ayin, .Mem, .Tav, .Yod],
    [.Mem, .Ayin, .Tet],
    [.Dalet, .Bet, .Shin],
    [.He, .Zayin, .He]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 52 ∧ verseTotal .Hebrew v0_324 = 3409 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:30 (Pym 56, 3557). -/
def v0_325 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Shin, .Lamed, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Resh, .Bet, .Tav, .He],
    [.Mem, .Kaf, .He],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 56 ∧ verseTotal .Hebrew v0_325 = 3557 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:31 (Pym 39, 1841). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Mem, .Kaf, .Mem, .Shin],
    [.Alef, .Yod, .Lamed, .Nun, .He],
    [.Vav, .Yod, .Ayin, .PeFinal],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 39 ∧ verseTotal .Hebrew v0_326 = 1841 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:32 (Pym 54, 2807). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Lamed],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .MemFinal]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 54 ∧ verseTotal .Hebrew v0_327 = 2807 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:33 (Pym 68, 2154). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.He, .Ayin, .MemFinal],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Gimel, .Dalet, .Tav, .MemFinal],
    [.Gimel, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Bet, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 68 ∧ verseTotal .Hebrew v0_328 = 2154 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:34 (Pym 118, 7516). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Pe, .Tsadi, .Vav],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.He, .Gimel, .Yod, .Shin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Shin, .Vav, .Resh, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Shin, .Yod, .He, .Vav],
    [.Vav, .Shin, .Het, .Tet, .Tav, .MemFinal],
    [.Bet, .Zayin, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Tet, .Alef, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Vav, .Resh, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 118 ∧ verseTotal .Hebrew v0_329 = 7516 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:35 (Pym 37, 1569). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.He, .Het, .Lamed],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 37 ∧ verseTotal .Hebrew v0_330 = 1569 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:36 (Pym 103, 5421). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Resh, .Dalet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Nun, .Bet, .Zayin, .He],
    [.Bet, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Vav, .Resh],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Bet, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Nun, .Qof, .Resh, .Bet, .He],
    [.He, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 103 ∧ verseTotal .Hebrew v0_331 = 5421 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:37 (Pym 57, 3756). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Alef, .Resh, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Tav, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .He, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 57 ∧ verseTotal .Hebrew v0_332 = 3756 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:38 (Pym 52, 3342). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Gimel, .Shin, .Vav],
    [.He, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Vav, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Bet, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 52 ∧ verseTotal .Hebrew v0_333 = 3342 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:39 (Pym 61, 3799). -/
def v0_334 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Nun, .He, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 61 ∧ verseTotal .Hebrew v0_334 = 3799 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:40 (Pym 80, 4397). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Nun, .Yod],
    [.Vav, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Nun, .He, .Yod, .He],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 80 ∧ verseTotal .Hebrew v0_335 = 4397 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:41 (Pym 54, 2897). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Bet, .He],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 54 ∧ verseTotal .Hebrew v0_336 = 2897 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:42 (Pym 40, 2029). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Pe, .Yod, .Lamed, .Vav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 40 ∧ verseTotal .Hebrew v0_337 = 2029 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:43 (Pym 83, 5288). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Yod],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tet, .Ayin, .MemFinal],
    [.Tet, .Ayin, .Mem, .Tav, .Yod],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Mem, .Ayin, .Tet],
    [.Dalet, .Bet, .Shin],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 83 ∧ verseTotal .Hebrew v0_338 = 5288 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:44 (Pym 41, 3115). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 41 ∧ verseTotal .Hebrew v0_339 = 3115 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:45 (Pym 120, 8393). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Yod, .Shin, .Vav, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Pe, .Lamed],
    [.Mem, .Shin, .Ayin, .Resh, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Pe, .Dalet, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tav]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 120 ∧ verseTotal .Hebrew v0_340 = 8393 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:46 (Pym 36, 2755). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .MemFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 36 ∧ verseTotal .Hebrew v0_341 = 2755 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:47 (Pym 92, 4112). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Kaf, .Dalet],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Bet, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Bet, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Bet, .Mem, .Lamed, .Kaf, .Yod],
    [.Tsadi, .Vav, .Bet, .He],
    [.Vav, .Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Nun, .He],
    [.Yod, .Resh, .Shin, .Yod, .Ayin]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 92 ∧ verseTotal .Hebrew v0_342 = 4112 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:48 (Pym 34, 2614). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Het, .Yod, .Lamed],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Tsadi, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Samekh, .He, .Vav]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 34 ∧ verseTotal .Hebrew v0_343 = 2614 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:49 (Pym 64, 4729). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Shin, .Vav, .Yod],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod],
    [.Shin, .Vav, .Ayin],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Tav, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.He, .Bet, .Kaf, .Yod, .Resh, .He],
    [.Mem, .Resh, .Bet],
    [.Vav, .Shin, .MemFinal],
    [.He, .Qof, .Tet, .Nun, .He],
    [.Mem, .Yod, .Kaf, .Lamed]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 64 ∧ verseTotal .Hebrew v0_344 = 4729 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:50 (Pym 49, 4045). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Het, .Yod, .Nun, .Ayin, .MemFinal],
    [.Bet, .Tav],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Alef, .Bet, .Yod, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 49 ∧ verseTotal .Hebrew v0_345 = 4045 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:51 (Pym 28, 1384). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Yod, .Shin],
    [.Alef, .Bet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Nun, .Resh],
    [.Alef, .Bet, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Alef, .Lamed]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 28 ∧ verseTotal .Hebrew v0_346 = 1384 := ⟨rfl, rfl⟩

/-- 1 Samuel 14:52 (Pym 67, 3568). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Het, .Zayin, .Qof, .He],
    [.Ayin, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Resh, .Alef, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .NunFinal],
    [.Het, .Yod, .Lamed],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .He, .Vav],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 67 ∧ verseTotal .Hebrew v0_347 = 3568 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:1 (Pym 66, 4451). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav, .Yod],
    [.Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .Het, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 66 ∧ verseTotal .Hebrew v0_348 = 4451 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:2 (Pym 59, 5504). -/
def v0_349 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Lamed, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Ayin, .Lamed, .Tav, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 59 ∧ verseTotal .Hebrew v0_349 = 5504 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:3 (Pym 89, 6911). -/
def v0_350 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .He, .Het, .Resh, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Mem, .Tav, .He],
    [.Mem, .Alef, .Yod, .Shin],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Mem, .Ayin, .Lamed, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Vav, .Nun, .Qof],
    [.Mem, .Shin, .Vav, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .He],
    [.Mem, .Gimel, .Mem, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Het, .Mem, .Vav, .Resh]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 89 ∧ verseTotal .Hebrew v0_350 = 6911 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:4 (Pym 58, 4335). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .MemFinal],
    [.Bet, .Tet, .Lamed, .Alef, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 58 ∧ verseTotal .Hebrew v0_351 = 4335 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:5 (Pym 25, 1258). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.Ayin, .Yod, .Resh],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Resh, .Bet],
    [.Bet, .Nun, .Het, .Lamed]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 25 ∧ verseTotal .Hebrew v0_352 = 1258 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:6 (Pym 95, 6607). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.He, .Qof, .Yod, .Nun, .Yod],
    [.Lamed, .Kaf, .Vav],
    [.Samekh, .Resh, .Vav],
    [.Resh, .Dalet, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Pe, .NunFinal],
    [.Alef, .Samekh, .Pe, .KafFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Qof, .Yod, .Nun, .Yod],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Lamed, .Qof]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 95 ∧ verseTotal .Hebrew v0_353 = 6607 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:7 (Pym 39, 2769). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Mem, .Het, .Vav, .Yod, .Lamed, .He],
    [.Bet, .Vav, .Alef, .KafFinal],
    [.Shin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 39 ∧ verseTotal .Hebrew v0_354 = 2769 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:8 (Pym 38, 2717). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Shin],
    [.Alef, .Tav],
    [.Alef, .Gimel, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Het, .Yod],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 38 ∧ verseTotal .Hebrew v0_355 = 2717 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:9 (Pym 97, 3736). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Mem, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Gimel, .Gimel],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Yod, .Tet, .Bet],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Vav, .He, .Mem, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.He, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Nun, .Mem, .Bet, .Zayin, .He],
    [.Vav, .Nun, .Mem, .Samekh],
    [.Alef, .Tav, .He],
    [.He, .Het, .Resh, .Yod, .Mem, .Vav]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 97 ∧ verseTotal .Hebrew v0_356 = 3736 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:10 (Pym 22, 942). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 22 ∧ verseTotal .Hebrew v0_357 = 942 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:11 (Pym 73, 4312). -/
def v0_358 : VerseOf .Hebrew := [
    [.Nun, .Het, .Mem, .Tav, .Yod],
    [.Kaf, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Alef],
    [.He, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 73 ∧ verseTotal .Hebrew v0_358 = 4312 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:12 (Pym 79, 4381). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .He],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Tsadi, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Yod, .Dalet],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 79 ∧ verseTotal .Hebrew v0_359 = 4381 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:13 (Pym 53, 3282). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Qof, .Yod, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 53 ∧ verseTotal .Hebrew v0_360 = 3282 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:14 (Pym 46, 2495). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Mem, .He],
    [.Qof, .Vav, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.He, .Zayin, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Vav, .Qof, .Vav, .Lamed],
    [.He, .Bet, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Mem, .Ayin]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 46 ∧ verseTotal .Hebrew v0_361 = 2495 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:15 (Pym 76, 3928). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.He, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Mem, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .Tet, .Bet],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Vav, .Tav, .Resh],
    [.He, .Het, .Resh, .Mem, .Nun, .Vav]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 76 ∧ verseTotal .Hebrew v0_362 = 3928 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:16 (Pym 58, 3126). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Resh, .PeFinal],
    [.Vav, .Alef, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 58 ∧ verseTotal .Hebrew v0_363 = 3126 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:17 (Pym 64, 4384). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Qof, .Tet, .NunFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Resh, .Alef, .Shin],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Mem, .Shin, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 64 ∧ verseTotal .Hebrew v0_364 = 4384 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:18 (Pym 60, 4265). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Het, .Resh, .Mem, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Tav],
    [.Bet, .Vav],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 60 ∧ verseTotal .Hebrew v0_365 = 4265 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:19 (Pym 44, 3186). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Ayin, .Tet],
    [.Alef, .Lamed],
    [.He, .Shin, .Lamed, .Lamed],
    [.Vav, .Tav, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 44 ∧ verseTotal .Hebrew v0_366 = 3186 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:20 (Pym 82, 5763). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Gimel, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.He, .Het, .Resh, .Mem, .Tav, .Yod]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 82 ∧ verseTotal .Hebrew v0_367 = 5763 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:21 (Pym 47, 2494). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Ayin, .MemFinal],
    [.Mem, .He, .Shin, .Lamed, .Lamed],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.He, .Het, .Resh, .MemFinal],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 47 ∧ verseTotal .Hebrew v0_368 = 2494 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:22 (Pym 70, 3210). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Het, .Pe, .TsadiFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Shin, .Mem, .Ayin],
    [.Mem, .Zayin, .Bet, .Het],
    [.Tet, .Vav, .Bet],
    [.Lamed, .He, .Qof, .Shin, .Yod, .Bet],
    [.Mem, .Het, .Lamed, .Bet],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 70 ∧ verseTotal .Hebrew v0_369 = 3210 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:23 (Pym 52, 3603). -/
def v0_370 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Tav],
    [.Qof, .Samekh, .MemFinal],
    [.Mem, .Resh, .Yod],
    [.Vav, .Alef, .Vav, .NunFinal],
    [.Vav, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.He, .Pe, .Tsadi, .Resh],
    [.Yod, .Ayin, .NunFinal],
    [.Mem, .Alef, .Samekh, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Alef, .Samekh, .KafFinal],
    [.Mem, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 52 ∧ verseTotal .Hebrew v0_370 = 3603 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:24 (Pym 66, 5064). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 66 ∧ verseTotal .Hebrew v0_371 = 5064 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:25 (Pym 34, 2878). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .Shin, .Vav, .Bet],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 34 ∧ verseTotal .Hebrew v0_372 = 2878 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:26 (Pym 66, 3996). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh, .Tav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Alef, .Samekh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 66 ∧ verseTotal .Hebrew v0_373 = 3996 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:27 (Pym 32, 1760). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .Kaf, .Nun, .PeFinal],
    [.Mem, .Ayin, .Yod, .Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Ayin]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 32 ∧ verseTotal .Hebrew v0_374 = 1760 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:28 (Pym 59, 3739). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Qof, .Resh, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Lamed, .Resh, .Ayin, .KafFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 59 ∧ verseTotal .Hebrew v0_375 = 3739 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:29 (Pym 39, 1775). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Tsadi, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Qof, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Nun, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .He, .Nun, .Het, .MemFinal]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 39 ∧ verseTotal .Hebrew v0_376 = 1775 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:30 (Pym 65, 3946). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Ayin, .Tav, .He],
    [.Kaf, .Bet, .Dalet, .Nun, .Yod],
    [.Nun, .Alef],
    [.Nun, .Gimel, .Dalet],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Vav, .Bet],
    [.Ayin, .Mem, .Yod],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 65 ∧ verseTotal .Hebrew v0_377 = 3946 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:31 (Pym 32, 2374). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 32 ∧ verseTotal .Hebrew v0_378 = 2374 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:32 (Pym 65, 3707). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Gimel, .Yod, .Shin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Gimel, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Gimel, .Gimel],
    [.Mem, .Ayin, .Dalet, .Nun, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Gimel, .Gimel],
    [.Alef, .Kaf, .NunFinal],
    [.Samekh, .Resh],
    [.Mem, .Resh],
    [.He, .Mem, .Vav, .Tav]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 65 ∧ verseTotal .Hebrew v0_379 = 3707 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:33 (Pym 68, 4966). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Lamed, .He],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Resh, .Bet, .KafFinal],
    [.Kaf, .NunFinal],
    [.Tav, .Shin, .Kaf, .Lamed],
    [.Mem, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .KafFinal],
    [.Vav, .Yod, .Shin, .Samekh, .PeFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Gimel, .Gimel],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 68 ∧ verseTotal .Hebrew v0_380 = 4966 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:34 (Pym 36, 2802). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Mem, .Tav, .He],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 36 ∧ verseTotal .Hebrew v0_381 = 2802 := ⟨rfl, rfl⟩

/-- 1 Samuel 15:35 (Pym 77, 5378). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .PeFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Tav, .Vav],
    [.Kaf, .Yod],
    [.He, .Tav, .Alef, .Bet, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 77 ∧ verseTotal .Hebrew v0_382 = 5378 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:1 (Pym 104, 6770). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Tav, .Alef, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Nun, .Yod],
    [.Mem, .Alef, .Samekh, .Tav, .Yod, .Vav],
    [.Mem, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Alef],
    [.Qof, .Resh, .Nun, .KafFinal],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Lamed, .KafFinal],
    [.Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Lamed, .Het, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 104 ∧ verseTotal .Hebrew v0_383 = 6770 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:2 (Pym 71, 4538). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .He, .Resh, .Gimel, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Gimel, .Lamed, .Tav],
    [.Bet, .Qof, .Resh],
    [.Tav, .Qof, .Het],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Tav, .Yod]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 71 ∧ verseTotal .Hebrew v0_384 = 4538 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:3 (Pym 52, 4949). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Lamed, .Yod, .Shin, .Yod],
    [.Bet, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Vav, .Dalet, .Yod, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 52 ∧ verseTotal .Hebrew v0_385 = 4949 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:4 (Pym 63, 4485). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Het, .Resh, .Dalet, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .Vav, .Alef, .KafFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 63 ∧ verseTotal .Hebrew v0_386 = 4485 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:5 (Pym 69, 4898). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Tav, .Yod],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Bet, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Yod],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Zayin, .Bet, .Het]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 69 ∧ verseTotal .Hebrew v0_387 = 4898 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:6 (Pym 39, 1469). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Vav, .Alef, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.Nun, .Gimel, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Yod, .Het, .Vav]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 39 ∧ verseTotal .Hebrew v0_388 = 1469 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:7 (Pym 92, 4213). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Tet],
    [.Alef, .Lamed],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Gimel, .Bet, .He],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh, .Tav, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef, .He],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .Lamed, .Bet, .Bet]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 92 ∧ verseTotal .Hebrew v0_389 = 4213 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:8 (Pym 51, 2164). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Bet, .Zayin, .He],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 51 ∧ verseTotal .Hebrew v0_390 = 2164 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:9 (Pym 30, 1534). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .Shin, .Yod],
    [.Shin, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Bet, .Zayin, .He],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 30 ∧ verseTotal .Hebrew v0_391 = 1534 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:10 (Pym 53, 3285). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .Shin, .Yod],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Lamed, .He]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 53 ∧ verseTotal .Hebrew v0_392 = 3285 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:11 (Pym 89, 5136). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod],
    [.He, .Tav, .Mem, .Vav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Alef, .Resh],
    [.He, .Qof, .Tet, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Ayin, .He],
    [.Bet, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod],
    [.Shin, .Lamed, .Het, .He],
    [.Vav, .Qof, .Het, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Bet],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Vav],
    [.Pe, .He]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 89 ∧ verseTotal .Hebrew v0_393 = 5136 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:12 (Pym 63, 1984). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Pe, .He],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet],
    [.Resh, .Alef, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .MemFinal],
    [.Mem, .Shin, .Het, .He, .Vav],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 63 ∧ verseTotal .Hebrew v0_394 = 1984 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:13 (Pym 83, 5084). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Qof, .Resh, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .Yod, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Tav, .Tsadi, .Lamed, .Het],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Resh, .Mem, .Tav, .He]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 83 ∧ verseTotal .Hebrew v0_395 = 5084 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:14 (Pym 37, 2838). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Resh, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Bet, .Ayin, .Tav, .Tav, .Vav],
    [.Resh, .Vav, .Het],
    [.Resh, .Ayin, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 37 ∧ verseTotal .Hebrew v0_396 = 2838 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:15 (Pym 39, 1951). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Mem, .Bet, .Ayin, .Tav, .KafFinal]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 39 ∧ verseTotal .Hebrew v0_397 = 1951 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:16 (Pym 79, 3301). -/
def v0_398 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Bet, .Qof, .Shin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Nun, .Gimel, .NunFinal],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Nun, .Gimel, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 79 ∧ verseTotal .Hebrew v0_398 = 3301 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:17 (Pym 46, 2041). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Resh, .Alef, .Vav],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Yod, .Tet, .Yod, .Bet],
    [.Lamed, .Nun, .Gimel, .NunFinal],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 46 ∧ verseTotal .Hebrew v0_399 = 2041 := ⟨rfl, rfl⟩
