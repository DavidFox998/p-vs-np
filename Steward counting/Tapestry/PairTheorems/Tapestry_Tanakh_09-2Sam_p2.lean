/-!
# The Tapestry — Tanakh 09-2Sam, part 2 of 2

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


/-- 2 Samuel 15:34 (Pym 83, 5463). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Tav, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Mem, .Alef, .Zayin],
    [.Vav, .Ayin, .Tav, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .He, .Pe, .Resh, .Tav, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 83 ∧ verseTotal .Hebrew v1_0 = 5463 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:35 (Pym 73, 5038). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Shin, .MemFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Gimel, .Yod, .Dalet],
    [.Lamed, .Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 73 ∧ verseTotal .Hebrew v1_1 = 5038 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:36 (Pym 66, 5090). -/
def v1_2 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Lamed, .Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Mem, .Ayin, .Vav]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 66 ∧ verseTotal .Hebrew v1_2 = 5090 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:37 (Pym 33, 1895). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Het, .Vav, .Shin, .Yod],
    [.Resh, .Ayin, .He],
    [.Dalet, .Vav, .Dalet],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 33 ∧ verseTotal .Hebrew v1_3 = 1895 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:1 (Pym 90, 5291). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Resh],
    [.Mem, .Ayin, .Tet],
    [.Mem, .He, .Resh, .Alef, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Nun, .Ayin, .Resh],
    [.Mem, .Pe, .Yod],
    [.Bet, .Shin, .Tav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Tsadi, .Mem, .Dalet],
    [.Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Het, .Bet, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Tsadi, .Mem, .Vav, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Qof, .Yod, .TsadiFinal],
    [.Vav, .Nun, .Bet, .Lamed],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 90 ∧ verseTotal .Hebrew v1_4 = 5291 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:2 (Pym 91, 4497). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.He, .Het, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Resh, .Kaf, .Bet],
    [.Vav, .Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Vav, .He, .Qof, .Yod, .TsadiFinal],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .NunFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.He, .Yod, .Ayin, .PeFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 91 ∧ verseTotal .Hebrew v1_5 = 4497 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:3 (Pym 84, 4566). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 84 ∧ verseTotal .Hebrew v1_6 = 4566 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:4 (Pym 67, 4009). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.He, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Pe, .Yod],
    [.Bet, .Shin, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 67 ∧ verseTotal .Hebrew v1_7 = 4009 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:5 (Pym 70, 4381). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Dalet],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Mem, .Vav],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .Tsadi, .Vav, .Alef],
    [.Vav, .Mem, .Qof, .Lamed, .Lamed]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 70 ∧ verseTotal .Hebrew v1_8 = 4381 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:6 (Pym 60, 2444). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Qof, .Lamed],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Shin, .Mem, .Alef, .Lamed, .Vav]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 60 ∧ verseTotal .Hebrew v1_9 = 2444 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:7 (Pym 37, 1916). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Qof, .Lamed, .Lamed, .Vav],
    [.Tsadi, .Alef],
    [.Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.He, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.He, .Bet, .Lamed, .Yod, .Ayin, .Lamed]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 37 ∧ verseTotal .Hebrew v1_10 = 1916 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:8 (Pym 84, 6211). -/
def v1_11 : VerseOf .Hebrew := [
    [.He, .Shin, .Yod, .Bet],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Dalet, .Mem, .Yod],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Tav, .Het, .Tav, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .He, .Nun, .KafFinal],
    [.Bet, .Resh, .Ayin, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav, .He]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 84 ∧ verseTotal .Hebrew v1_11 = 6211 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:9 (Pym 69, 3913). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Yod, .Qof, .Lamed, .Lamed],
    [.He, .Kaf, .Lamed, .Bet],
    [.He, .Mem, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Ayin, .Bet, .Resh, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Samekh, .Yod, .Resh, .He],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 69 ∧ verseTotal .Hebrew v1_12 = 3913 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:10 (Pym 68, 3296). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Resh, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Lamed, .Lamed],
    [.Vav, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Qof, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Mem, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.Kaf, .NunFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 68 ∧ verseTotal .Hebrew v1_13 = 3296 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:11 (Pym 89, 4354). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Ayin, .Yod],
    [.Mem, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Bet, .NunFinal],
    [.He, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.He, .Nun, .Het, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Lamed, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 89 ∧ verseTotal .Hebrew v1_14 = 4354 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:12 (Pym 47, 2290). -/
def v1_15 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Vav, .Nun, .Yod],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Tet, .Vav, .Bet, .He],
    [.Tav, .Het, .Tav],
    [.Qof, .Lamed, .Lamed, .Tav, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 47 ∧ verseTotal .Hebrew v1_15 = 2290 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:13 (Pym 70, 3910). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Tsadi, .Lamed, .Ayin],
    [.He, .He, .Resh],
    [.Lamed, .Ayin, .Mem, .Tav, .Vav],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Yod, .Qof, .Lamed, .Lamed],
    [.Vav, .Yod, .Samekh, .Qof, .Lamed],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav, .Vav],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Bet, .Ayin, .Pe, .Resh]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 70 ∧ verseTotal .Hebrew v1_16 = 3910 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:14 (Pym 32, 2189). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Yod, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Pe, .Shin],
    [.Shin, .MemFinal]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 32 ∧ verseTotal .Hebrew v1_17 = 2189 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:15 (Pym 40, 2945). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 40 ∧ verseTotal .Hebrew v1_18 = 2945 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:16 (Pym 63, 3045). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Het, .Vav, .Shin, .Yod],
    [.He, .Alef, .Resh, .Kaf, .Yod],
    [.Resh, .Ayin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Vav, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 63 ∧ verseTotal .Hebrew v1_19 = 3045 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:17 (Pym 42, 3038). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Het, .Vav, .Shin, .Yod],
    [.Zayin, .He],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Resh, .Ayin, .KafFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 42 ∧ verseTotal .Hebrew v1_20 = 3038 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:18 (Pym 61, 3597). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Vav, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .He, .Yod, .He],
    [.Vav, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Bet]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 61 ∧ verseTotal .Hebrew v1_21 = 3597 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:19 (Pym 55, 2750). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Mem, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Bet, .Dalet],
    [.He, .Lamed, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Kaf, .NunFinal],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 55 ∧ verseTotal .Hebrew v1_22 = 2750 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:20 (Pym 34, 1934). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.He, .Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Tsadi, .He],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 34 ∧ verseTotal .Hebrew v1_23 = 1934 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:21 (Pym 88, 6600). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Lamed, .Gimel, .Shin, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Yod, .Het],
    [.Lamed, .Shin, .Mem, .Vav, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Alef, .Shin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Het, .Zayin, .Qof, .Vav],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 88 ∧ verseTotal .Hebrew v1_24 = 6600 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:22 (Pym 53, 2224). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Vav],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Alef, .He, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Gimel],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Lamed, .Gimel, .Shin, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 53 ∧ verseTotal .Hebrew v1_25 = 2224 := ⟨rfl, rfl⟩

/-- 2 Samuel 16:23 (Pym 69, 4821). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tsadi, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .TsadiFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef, .Lamed],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Gimel, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 69 ∧ verseTotal .Hebrew v1_26 = 4821 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:1 (Pym 62, 3616). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Alef, .Bet, .Het, .Resh, .He],
    [.Nun, .Alef],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Qof, .Vav, .Mem, .He],
    [.Vav, .Alef, .Resh, .Dalet, .Pe, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.He, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 62 ∧ verseTotal .Hebrew v1_27 = 3616 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:2 (Pym 64, 3806). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Gimel, .Ayin],
    [.Vav, .Resh, .Pe, .He],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Resh, .Dalet, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .Nun, .Samekh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 64 ∧ verseTotal .Hebrew v1_28 = 3806 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:3 (Pym 49, 3169). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Yod, .Bet, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Shin, .Vav, .Bet],
    [.He, .Kaf, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .Bet, .Qof, .Shin],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 49 ∧ verseTotal .Hebrew v1_29 = 3169 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:4 (Pym 36, 2158). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Shin, .Resh],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 36 ∧ verseTotal .Hebrew v1_30 = 2158 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:5 (Pym 45, 2290). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef],
    [.Nun, .Alef],
    [.Gimel, .MemFinal],
    [.Lamed, .Het, .Vav, .Shin, .Yod],
    [.He, .Alef, .Resh, .Kaf, .Yod],
    [.Vav, .Nun, .Shin, .Mem, .Ayin, .He],
    [.Mem, .He],
    [.Bet, .Pe, .Yod, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 45 ∧ verseTotal .Hebrew v1_31 = 2290 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:6 (Pym 73, 4442). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Het, .Vav, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.He, .Nun, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 73 ∧ verseTotal .Hebrew v1_32 = 4442 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:7 (Pym 47, 3019). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Vav, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet, .He],
    [.He, .Ayin, .Tsadi, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .TsadiFinal],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 47 ∧ verseTotal .Hebrew v1_33 = 3019 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:8 (Pym 86, 5569). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Vav, .Shin, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Mem, .Resh, .Yod],
    [.Nun, .Pe, .Shin],
    [.He, .Mem, .He],
    [.Kaf, .Dalet, .Bet],
    [.Shin, .Kaf, .Vav, .Lamed],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 86 ∧ verseTotal .Hebrew v1_34 = 5569 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:9 (Pym 86, 5704). -/
def v1_35 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Nun, .Het, .Bet, .Alef],
    [.Bet, .Alef, .Het, .Tav],
    [.He, .Pe, .Het, .Tav, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Alef, .Het, .Dalet],
    [.He, .Mem, .Qof, .Vav, .Mem, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Nun, .Pe, .Lamed],
    [.Bet, .He, .MemFinal],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Vav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Ayin],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Mem, .Gimel, .Pe, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 86 ∧ verseTotal .Hebrew v1_35 = 5704 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:10 (Pym 66, 3191). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Gimel, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Vav],
    [.Kaf, .Lamed, .Bet],
    [.He, .Alef, .Resh, .Yod, .He],
    [.He, .Mem, .Samekh],
    [.Yod, .Mem, .Samekh],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 66 ∧ verseTotal .Hebrew v1_36 = 3191 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:11 (Pym 67, 3904). -/
def v1_37 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Tsadi, .Tav, .Yod],
    [.He, .Alef, .Samekh, .PeFinal],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 67 ∧ verseTotal .Hebrew v1_37 = 3904 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:12 (Pym 84, 5341). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Alef, .Het, .Tav],
    [.He, .Mem, .Qof, .Vav, .Mem, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Shin, .MemFinal],
    [.Vav, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Pe, .Lamed],
    [.He, .Tet, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh],
    [.Bet, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 84 ∧ verseTotal .Hebrew v1_38 = 5341 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:13 (Pym 74, 4227). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Vav, .He, .Shin, .Yod, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Yod, .Alef],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Samekh, .Het, .Bet, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.He, .Nun, .Het, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Shin, .MemFinal],
    [.Gimel, .MemFinal],
    [.Tsadi, .Resh, .Vav, .Resh]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 74 ∧ verseTotal .Hebrew v1_39 = 4227 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:14 (Pym 104, 7225). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tet, .Vav, .Bet, .He],
    [.Ayin, .Tsadi, .Tav],
    [.Het, .Vav, .Shin, .Yod],
    [.He, .Alef, .Resh, .Kaf, .Yod],
    [.Mem, .Ayin, .Tsadi, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .He],
    [.Lamed, .He, .Pe, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Lamed, .Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Bet, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 104 ∧ verseTotal .Hebrew v1_40 = 7225 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:15 (Pym 84, 6551). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Vav, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Vav, .Kaf, .Zayin, .Alef, .Tav],
    [.Yod, .Ayin, .TsadiFinal],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Zayin, .Alef, .Tav],
    [.Vav, .Kaf, .Zayin, .Alef, .Tav],
    [.Yod, .Ayin, .Tsadi, .Tav, .Yod],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 84 ∧ verseTotal .Hebrew v1_41 = 6551 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:16 (Pym 82, 5422). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het, .Vav],
    [.Mem, .He, .Resh, .He],
    [.Vav, .He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .NunFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Bet, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Ayin, .Bet, .Vav, .Resh],
    [.Pe, .NunFinal],
    [.Yod, .Bet, .Lamed, .Ayin],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 82 ∧ verseTotal .Hebrew v1_42 = 5422 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:17 (Pym 89, 3242). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed],
    [.Vav, .He, .Lamed, .Kaf, .He],
    [.He, .Shin, .Pe, .Het, .He],
    [.Vav, .He, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Resh, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.He, .Ayin, .Yod, .Resh, .He]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 89 ∧ verseTotal .Hebrew v1_43 = 3242 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:18 (Pym 72, 4295). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .He, .Resh, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Vav],
    [.Bet, .Alef, .Resh],
    [.Bet, .Het, .Tsadi, .Resh, .Vav],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 72 ∧ verseTotal .Hebrew v1_44 = 4295 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:19 (Pym 52, 4688). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Pe, .Resh, .Shin],
    [.Alef, .Tav],
    [.He, .Mem, .Samekh, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Alef, .Resh],
    [.Vav, .Tav, .Shin, .Tet, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Resh, .Pe, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 52 ∧ verseTotal .Hebrew v1_45 = 4688 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:20 (Pym 96, 5293). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .He],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Alef, .Shin, .He],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 96 ∧ verseTotal .Hebrew v1_46 = 5293 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:21 (Pym 88, 3779). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .He, .Bet, .Alef, .Resh],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Qof, .Vav, .Mem, .Vav],
    [.Vav, .Ayin, .Bet, .Resh, .Vav],
    [.Mem, .He, .Resh, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 88 ∧ verseTotal .Hebrew v1_47 = 3779 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:22 (Pym 67, 4717). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .Vav, .Resh],
    [.He, .Bet, .Qof, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Dalet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 67 ∧ verseTotal .Hebrew v1_48 = 4717 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:23 (Pym 87, 5999). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.Ayin, .Tsadi, .Tav, .Vav],
    [.Vav, .Yod, .Het, .Bet, .Shin],
    [.Alef, .Tav],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Qof],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Qof, .Bet, .Resh],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 87 ∧ verseTotal .Hebrew v1_49 = 5999 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:24 (Pym 45, 2533). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .Alef],
    [.Mem, .Het, .Nun, .Yod, .Mem, .He],
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 45 ∧ verseTotal .Hebrew v1_50 = 2533 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:25 (Pym 84, 6982). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Shin, .Alef],
    [.Shin, .MemFinal],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Ayin, .Mem, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Shin, .Mem, .Vav],
    [.Yod, .Tav, .Resh, .Alef],
    [.He, .Yod, .Shin, .Resh, .Alef, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Gimel, .Lamed],
    [.Bet, .Tav],
    [.Nun, .Het, .Shin],
    [.Alef, .Het, .Vav, .Tav],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 84 ∧ verseTotal .Hebrew v1_51 = 6982 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:26 (Pym 23, 1397). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 23 ∧ verseTotal .Hebrew v1_52 = 1397 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:27 (Pym 73, 3281). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Vav, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Het, .Nun, .Yod, .Mem, .He],
    [.Vav, .Shin, .Bet, .Yod],
    [.Bet, .NunFinal],
    [.Nun, .Het, .Shin],
    [.Mem, .Resh, .Bet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Alef, .Lamed],
    [.Mem, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 73 ∧ verseTotal .Hebrew v1_53 = 3281 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:28 (Pym 50, 2983). -/
def v1_54 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Bet],
    [.Vav, .Samekh, .Pe, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Vav, .Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Qof, .Mem, .Het],
    [.Vav, .Qof, .Lamed, .Yod],
    [.Vav, .Pe, .Vav, .Lamed],
    [.Vav, .Ayin, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Qof, .Lamed, .Yod]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 50 ∧ verseTotal .Hebrew v1_54 = 2983 := ⟨rfl, rfl⟩

/-- 2 Samuel 17:29 (Pym 70, 4337). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Het, .Mem, .Alef, .He],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Shin, .Pe, .Vav, .Tav],
    [.Bet, .Qof, .Resh],
    [.He, .Gimel, .Yod, .Shin, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Resh, .Ayin, .Bet],
    [.Vav, .Ayin, .Yod, .PeFinal],
    [.Vav, .Tsadi, .Mem, .Alef],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 70 ∧ verseTotal .Hebrew v1_55 = 4337 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:1 (Pym 44, 3783). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 44 ∧ verseTotal .Hebrew v1_56 = 3783 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:2 (Pym 100, 6606). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Tav, .Yod],
    [.He, .Gimel, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Tsadi, .Alef],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 100 ∧ verseTotal .Hebrew v1_57 = 6606 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:3 (Pym 106, 5988). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Nun, .Samekh],
    [.Nun, .Nun, .Vav, .Samekh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Mem, .Tav, .Vav],
    [.Het, .Tsadi, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Bet],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Kaf, .Mem, .Nun, .Vav],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Lamed, .Ayin, .Zayin, .Yod, .Resh]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 106 ∧ verseTotal .Hebrew v1_58 = 5988 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:4 (Pym 71, 3345). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 71 ∧ verseTotal .Hebrew v1_59 = 3345 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:5 (Pym 86, 6156). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Tet],
    [.Lamed, .Yod],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 86 ∧ verseTotal .Hebrew v1_60 = 6156 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:6 (Pym 40, 2970). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Ayin, .MemFinal],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Yod, .Ayin, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 40 ∧ verseTotal .Hebrew v1_61 = 2970 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:7 (Pym 58, 3164). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Gimel, .Pe, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .MemFinal],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 58 ∧ verseTotal .Hebrew v1_62 = 3164 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:8 (Pym 63, 3688). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Nun, .Pe, .Tsadi, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Resh, .Bet],
    [.He, .Yod, .Ayin, .Resh],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Bet, .Ayin, .MemFinal],
    [.Mem, .Alef, .Shin, .Resh],
    [.Alef, .Kaf, .Lamed, .He],
    [.He, .Het, .Resh, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 63 ∧ verseTotal .Hebrew v1_63 = 3688 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:9 (Pym 112, 7355). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.He, .Pe, .Resh, .Dalet],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Pe, .Resh, .Dalet],
    [.Tav, .Het, .Tav],
    [.Shin, .Vav, .Bet, .KafFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Resh, .Alef, .Shin, .Vav],
    [.Bet, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Pe, .Resh, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Ayin, .Bet, .Resh]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 112 ∧ verseTotal .Hebrew v1_64 = 7355 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:10 (Pym 47, 2809). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Tav, .Lamed, .Vav, .Yod],
    [.Bet, .Alef, .Lamed, .He]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 47 ∧ verseTotal .Hebrew v1_65 = 2809 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:11 (Pym 70, 4988). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Alef, .Yod, .Tav],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.He, .Kaf, .Yod, .Tav, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Het, .Gimel, .Resh, .He],
    [.Alef, .Het, .Tav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 70 ∧ verseTotal .Hebrew v1_66 = 4988 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:12 (Pym 107, 6115). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Qof, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Nun, .Vav],
    [.Tsadi, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Resh, .Vav],
    [.Mem, .Yod],
    [.Bet, .Nun, .Ayin, .Resh],
    [.Bet, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 107 ∧ verseTotal .Hebrew v1_67 = 6115 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:13 (Pym 46, 3766). -/
def v1_68 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.Shin, .Qof, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Tav, .Yod, .Tsadi, .Bet],
    [.Mem, .Nun, .Gimel, .Dalet]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 46 ∧ verseTotal .Hebrew v1_68 = 3766 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:14 (Pym 69, 3117). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Alef, .Het, .Yod, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Lamed, .Shin, .He],
    [.Shin, .Bet, .Tet, .Yod, .MemFinal],
    [.Bet, .Kaf, .Pe, .Vav],
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .MemFinal],
    [.Bet, .Lamed, .Bet],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Het, .Yod],
    [.Bet, .Lamed, .Bet],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 69 ∧ verseTotal .Hebrew v1_69 = 3117 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:15 (Pym 44, 2768). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Ayin, .Shin, .Resh, .He],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Kaf, .Lamed, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 44 ∧ verseTotal .Hebrew v1_70 = 2768 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:16 (Pym 47, 3597). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Ayin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .Shin, .Pe, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 47 ∧ verseTotal .Hebrew v1_71 = 3597 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:17 (Pym 80, 4103). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.He, .Pe, .Het, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Tsadi, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Gimel, .Lamed],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Samekh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Vav]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 80 ∧ verseTotal .Hebrew v1_72 = 4103 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:18 (Pym 99, 5940). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Qof, .Het],
    [.Vav, .Yod, .Tsadi, .Bet],
    [.Lamed, .Vav],
    [.Bet, .Het, .Yod, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Zayin, .Kaf, .Yod, .Resh],
    [.Shin, .Mem, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Tsadi, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Yod, .Dalet],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 99 ∧ verseTotal .Hebrew v1_73 = 5940 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:19 (Pym 53, 2615). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Tsadi, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Bet, .Shin, .Resh, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Pe, .Tet, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 53 ∧ verseTotal .Hebrew v1_74 = 2615 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:20 (Pym 68, 4554). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Resh, .He],
    [.Alef, .Tav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Shin, .Resh, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tav]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 68 ∧ verseTotal .Hebrew v1_75 = 4554 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:21 (Pym 50, 3362). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Kaf, .Vav, .Shin, .Yod],
    [.Lamed, .KafFinal],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Kaf, .Vav, .Shin, .Yod],
    [.Lamed, .Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Resh, .TsadiFinal]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 50 ∧ verseTotal .Hebrew v1_76 = 3362 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:22 (Pym 94, 4388). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .He],
    [.Alef, .Resh, .Tsadi, .He],
    [.Nun, .Alef],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Tav, .He],
    [.Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Kaf, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Shin, .Vav, .Resh, .He],
    [.Mem, .Tsadi, .Alef, .Tav]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 94 ∧ verseTotal .Hebrew v1_77 = 4388 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:23 (Pym 49, 2986). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .He],
    [.Alef, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Resh, .Vav, .TsadiFinal],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Kaf, .Kaf, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Kaf, .Vav, .Shin, .Yod]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 49 ∧ verseTotal .Hebrew v1_78 = 2986 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:24 (Pym 71, 4128). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .He],
    [.Alef, .Lamed],
    [.Gimel, .Gimel],
    [.He, .Shin, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Resh, .TsadiFinal],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 71 ∧ verseTotal .Hebrew v1_79 = 4128 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:25 (Pym 53, 2121). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Tsadi, .Pe, .He],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Bet, .Shin, .Vav, .Resh, .He],
    [.Bet, .Pe, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Qof, .Resh, .Bet]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 53 ∧ verseTotal .Hebrew v1_80 = 2121 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:26 (Pym 65, 4219). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Tsadi, .Pe, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Resh, .TsadiFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Tsadi, .Pe, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Resh, .TsadiFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.Mem, .Bet, .Shin, .Resh]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 65 ∧ verseTotal .Hebrew v1_81 = 4219 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:27 (Pym 78, 4907). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Tsadi, .Pe, .He],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Mem, .Resh, .Vav, .Tsadi, .Tav],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Kaf, .Mem, .Resh, .Tsadi, .Tav],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Tet, .Vav, .Bet],
    [.Zayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Shin, .Vav, .Resh, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 78 ∧ verseTotal .Hebrew v1_82 = 4907 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:28 (Pym 98, 6191). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Pe, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Gimel, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal],
    [.Bet, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 98 ∧ verseTotal .Hebrew v1_83 = 6191 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:29 (Pym 84, 4776). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .He]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 84 ∧ verseTotal .Hebrew v1_84 = 4776 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:30 (Pym 27, 1154). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Samekh, .Bet],
    [.He, .Tav, .Yod, .Tsadi, .Bet],
    [.Kaf, .He],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 27 ∧ verseTotal .Hebrew v1_85 = 1154 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:31 (Pym 62, 3035). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Yod, .Tav, .Bet, .Shin, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Pe, .Tet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Qof, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 62 ∧ verseTotal .Hebrew v1_86 = 3035 := ⟨rfl, rfl⟩

/-- 2 Samuel 18:32 (Pym 79, 4154). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Nun, .Ayin, .Resh],
    [.Alef, .Yod, .Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Qof, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Resh, .Ayin, .He]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 79 ∧ verseTotal .Hebrew v1_87 = 4154 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:1 (Pym 88, 5702). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Gimel, .Zayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Vav, .Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Kaf, .Tav, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Vav, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Tav, .Het, .Tav, .Yod, .KafFinal],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 88 ∧ verseTotal .Hebrew v1_88 = 5702 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:2 (Pym 32, 1176). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Yod, .Vav, .Alef, .Bet],
    [.He, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Kaf, .He],
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 32 ∧ verseTotal .Hebrew v1_89 = 1176 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:3 (Pym 60, 2900). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.He, .Tav, .Shin, .Ayin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Bet, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Tsadi, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 60 ∧ verseTotal .Hebrew v1_90 = 2900 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:4 (Pym 55, 2564). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Gimel, .Nun, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Bet, .Vav, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Tav, .Gimel, .Nun, .Bet],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Kaf, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav, .Samekh, .MemFinal],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 55 ∧ verseTotal .Hebrew v1_91 = 2564 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:5 (Pym 51, 2099). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Tet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 51 ∧ verseTotal .Hebrew v1_92 = 2099 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:6 (Pym 94, 6491). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Bet, .Shin, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .Mem, .Mem, .Lamed, .Tet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Vav, .Nun, .Pe, .Shin],
    [.Nun, .Shin, .Yod, .KafFinal],
    [.Vav, .Nun, .Pe, .Shin],
    [.Pe, .Lamed, .Gimel, .Shin, .Yod, .KafFinal]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 94 ∧ verseTotal .Hebrew v1_93 = 6491 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:7 (Pym 100, 5393). -/
def v1_94 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Vav, .Lamed, .Shin, .Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .He, .Bet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Gimel, .Dalet, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Het, .Yod],
    [.Vav, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 100 ∧ verseTotal .Hebrew v1_94 = 5393 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:8 (Pym 99, 5916). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Vav, .MemFinal],
    [.Tsadi, .Alef],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .MemFinal],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .KafFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Resh, .Ayin, .He],
    [.Lamed, .KafFinal],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Nun, .Ayin, .Resh, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Tav, .He]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 99 ∧ verseTotal .Hebrew v1_95 = 5916 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:9 (Pym 81, 4185). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Samekh],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 81 ∧ verseTotal .Hebrew v1_96 = 4185 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:10 (Pym 88, 4745). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Nun, .Dalet, .Vav, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.Alef, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Lamed, .Tet, .Nun, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Resh, .Het],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 88 ∧ verseTotal .Hebrew v1_97 = 4745 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:11 (Pym 55, 4459). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Shin, .Het, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .Tav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 55 ∧ verseTotal .Hebrew v1_98 = 4459 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:12 (Pym 109, 5924). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Tav, .He, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 109 ∧ verseTotal .Hebrew v1_99 = 5924 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:13 (Pym 43, 3283). -/
def v1_100 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Vav, .Bet, .Shin, .Resh, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .He, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 43 ∧ verseTotal .Hebrew v1_100 = 3283 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:14 (Pym 78, 5239). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Ayin, .Mem, .Shin, .Alef],
    [.Tav, .Mem, .Resh, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Vav, .Bet, .Shin, .Resh, .Yod],
    [.Alef, .Tav, .He],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Yod, .Vav, .Alef, .Bet]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 78 ∧ verseTotal .Hebrew v1_101 = 5239 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:15 (Pym 51, 2557). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Vav, .Bet],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 51 ∧ verseTotal .Hebrew v1_102 = 2557 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:16 (Pym 65, 3679). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Alef],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 65 ∧ verseTotal .Hebrew v1_103 = 3679 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:17 (Pym 58, 3432). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.He, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 58 ∧ verseTotal .Hebrew v1_104 = 3432 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:18 (Pym 75, 5105). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Tsadi, .Yod, .Bet, .Alef],
    [.Nun, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Het, .Mem, .Shin, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Tsadi, .Lamed, .Het, .Vav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 75 ∧ verseTotal .Hebrew v1_105 = 5105 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:19 (Pym 70, 4410). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh, .He],
    [.He, .Ayin, .Bet, .Resh, .He],
    [.Lamed, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 70 ∧ verseTotal .Hebrew v1_106 = 4410 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:20 (Pym 84, 4699). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Het, .Shin, .Bet],
    [.Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Vav, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 84 ∧ verseTotal .Hebrew v1_107 = 4699 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:21 (Pym 63, 3999). -/
def v1_108 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Alef, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 63 ∧ verseTotal .Hebrew v1_108 = 3999 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:22 (Pym 53, 4182). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Tav, .Het, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 53 ∧ verseTotal .Hebrew v1_109 = 4182 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:23 (Pym 87, 4586). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Shin, .Tet, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .Mem, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 87 ∧ verseTotal .Hebrew v1_110 = 4586 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:24 (Pym 32, 2199). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 32 ∧ verseTotal .Hebrew v1_111 = 2199 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:25 (Pym 88, 6044). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Pe, .Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Yod, .Resh, .Dalet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.Shin, .Pe, .Mem, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .Bet, .Samekh],
    [.Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Kaf, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 88 ∧ verseTotal .Hebrew v1_112 = 6044 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:26 (Pym 52, 3377). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Pe, .Yod, .Bet, .Shin, .Tav]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 52 ∧ verseTotal .Hebrew v1_113 = 3377 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:27 (Pym 70, 2956). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Resh, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Het, .Bet, .Shin, .He],
    [.Lamed, .Yod],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Alef, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Pe, .Samekh, .Het],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 70 ∧ verseTotal .Hebrew v1_114 = 2956 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:28 (Pym 54, 1471). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Gimel, .Lamed],
    [.Bet, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 54 ∧ verseTotal .Hebrew v1_115 = 1471 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:29 (Pym 83, 4797). -/
def v1_116 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Vav, .Tav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Shin, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Alef, .Kaf, .Lamed, .Yod],
    [.Shin, .Lamed, .Het, .Nun, .KafFinal],
    [.Vav, .Mem, .He],
    [.Yod, .Shin],
    [.Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Lamed, .Zayin, .Ayin, .Qof],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 83 ∧ verseTotal .Hebrew v1_116 = 4797 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:30 (Pym 50, 3810). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Tsadi, .Yod, .Bet, .Alef],
    [.Tav, .Het, .Lamed, .Qof, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 50 ∧ verseTotal .Hebrew v1_117 = 3810 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:31 (Pym 55, 3542). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Pe, .Yod, .Bet, .Shin, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Yod, .Qof, .Het],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 55 ∧ verseTotal .Hebrew v1_118 = 3542 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:32 (Pym 49, 3008). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 49 ∧ verseTotal .Hebrew v1_119 = 3008 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:33 (Pym 63, 3229). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.Zayin, .Qof, .NunFinal],
    [.Mem, .Alef, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .Lamed, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Shin, .Yod, .Bet, .Tav, .Vav],
    [.Bet, .Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Vav, .Alef],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 63 ∧ verseTotal .Hebrew v1_120 = 3229 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:34 (Pym 46, 3370). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 46 ∧ verseTotal .Hebrew v1_121 = 3370 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:35 (Pym 46, 2363). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Mem, .He],
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 46 ∧ verseTotal .Hebrew v1_122 = 2363 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:36 (Pym 110, 7262). -/
def v1_123 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Alef, .Dalet, .Ayin],
    [.Bet, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Resh, .Ayin],
    [.Alef, .MemFinal],
    [.Yod, .Tet, .Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Shin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Vav, .Tav],
    [.Vav, .Lamed, .Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Mem, .Shin, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 110 ∧ verseTotal .Hebrew v1_123 = 7262 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:37 (Pym 49, 2504). -/
def v1_124 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Yod, .Gimel, .Mem, .Lamed, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Mem, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 49 ∧ verseTotal .Hebrew v1_124 = 2504 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:38 (Pym 76, 3997). -/
def v1_125 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet],
    [.Nun, .Alef],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav],
    [.Bet, .Ayin, .Yod, .Resh, .Yod],
    [.Ayin, .MemFinal],
    [.Qof, .Bet, .Resh],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Mem, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Mem, .He, .MemFinal],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 76 ∧ verseTotal .Hebrew v1_125 = 3997 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:39 (Pym 61, 3917). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .Yod],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Kaf, .Mem, .He, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Het, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 61 ∧ verseTotal .Hebrew v1_126 = 3917 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:40 (Pym 55, 3069). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Yod, .Shin, .Qof],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 55 ∧ verseTotal .Hebrew v1_127 = 3069 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:41 (Pym 61, 2762). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed, .He],
    [.Vav, .Kaf, .Mem, .He, .NunFinal],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Het, .Tsadi, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 61 ∧ verseTotal .Hebrew v1_128 = 2762 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:42 (Pym 97, 4985). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Gimel, .Nun, .Bet, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 97 ∧ verseTotal .Hebrew v1_129 = 4985 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:43 (Pym 85, 4220). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Het, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.He, .Alef, .Kaf, .Vav, .Lamed],
    [.Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Nun, .Shin, .Alef, .Tav],
    [.Nun, .Shin, .Alef],
    [.Lamed, .Nun, .Vav]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 85 ∧ verseTotal .Hebrew v1_130 = 4220 := ⟨rfl, rfl⟩

/-- 2 Samuel 19:44 (Pym 119, 7835). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.He, .Qof, .Lamed, .Tav, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Yod],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Vav, .Yod, .Qof, .Shin],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 119 ∧ verseTotal .Hebrew v1_131 = 7835 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:1 (Pym 93, 5839). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Nun, .Qof, .Resh, .Alef],
    [.Alef, .Yod, .Shin],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Vav, .Shin, .Mem, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Alef, .Yod, .Shin],
    [.Yod, .Mem, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Pe, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Het, .Lamed, .Qof],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 93 ∧ verseTotal .Hebrew v1_132 = 5839 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:2 (Pym 69, 3782). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Dalet, .Bet, .Qof, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 69 ∧ verseTotal .Hebrew v1_133 = 3782 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:3 (Pym 117, 9815). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Pe, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Yod, .Het],
    [.Lamed, .Shin, .Mem, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Vav, .Yod, .Kaf, .Lamed, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Tsadi, .Resh, .Resh, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Tav, .NunFinal],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Het, .Yod, .Vav, .Tav]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 117 ∧ verseTotal .Hebrew v1_134 = 9815 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:4 (Pym 48, 3499). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Shin, .Alef],
    [.He, .Zayin, .Ayin, .Qof],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Pe, .He],
    [.Ayin, .Mem, .Dalet]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 48 ∧ verseTotal .Hebrew v1_135 = 3499 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:5 (Pym 40, 2170). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Shin, .Alef],
    [.Lamed, .He, .Zayin, .Ayin, .Yod, .Qof],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Yod, .Het, .Resh],
    [.Mem, .NunFinal],
    [.He, .Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Dalet, .Vav]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 40 ∧ verseTotal .Hebrew v1_136 = 2170 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:6 (Pym 92, 5834). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Ayin, .Tav, .He],
    [.Yod, .Resh, .Ayin],
    [.Lamed, .Nun, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Mem, .NunFinal],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Pe, .NunFinal],
    [.Mem, .Tsadi, .Alef],
    [.Lamed, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .He, .Tsadi, .Yod, .Lamed],
    [.Ayin, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 92 ∧ verseTotal .Hebrew v1_137 = 5834 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:7 (Pym 68, 4134). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 68 ∧ verseTotal .Hebrew v1_138 = 4134 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:8 (Pym 91, 5196). -/
def v1_139 : VerseOf .Hebrew := [
    [.He, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Mem, .Shin, .Alef],
    [.Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Het, .Gimel, .Vav, .Resh],
    [.Mem, .Dalet, .Vav],
    [.Lamed, .Bet, .Shin, .Vav],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Het, .Gimel, .Vav, .Resh],
    [.Het, .Resh, .Bet],
    [.Mem, .Tsadi, .Mem, .Dalet, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .Vav],
    [.Bet, .Tav, .Ayin, .Resh, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .Tav, .Pe, .Lamed]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 91 ∧ verseTotal .Hebrew v1_139 = 5196 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:9 (Pym 53, 3173). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Ayin, .Mem, .Shin, .Alef],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Het, .Yod],
    [.Vav, .Tav, .Het, .Zayin],
    [.Yod, .Dalet],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .Zayin, .Qof, .NunFinal],
    [.Ayin, .Mem, .Shin, .Alef],
    [.Lamed, .Nun, .Shin, .Qof],
    [.Lamed, .Vav]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 53 ∧ verseTotal .Hebrew v1_140 = 3173 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:10 (Pym 94, 5484). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Shin, .Alef],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Mem, .Resh],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Bet, .He],
    [.Alef, .Lamed],
    [.He, .Het, .Mem, .Shin],
    [.Vav, .Yod, .Shin, .Pe, .KafFinal],
    [.Mem, .Ayin, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Nun, .He],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 94 ∧ verseTotal .Hebrew v1_141 = 5484 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:11 (Pym 56, 2782). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Nun, .Ayin, .Resh, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod, .Vav, .Alef, .Bet],
    [.Vav, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Vav, .Alef, .Bet]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 56 ∧ verseTotal .Hebrew v1_142 = 2782 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:12 (Pym 93, 5322). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Shin, .Alef],
    [.Mem, .Tav, .Gimel, .Lamed, .Lamed],
    [.Bet, .Dalet, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Mem, .Samekh, .Lamed, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Shin, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Samekh, .Lamed, .He],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Gimel, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Mem, .Dalet]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 93 ∧ verseTotal .Hebrew v1_143 = 5322 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:13 (Pym 47, 2824). -/
def v1_144 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Gimel, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Samekh, .Lamed, .He],
    [.Ayin, .Bet, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 47 ∧ verseTotal .Hebrew v1_144 = 2824 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:14 (Pym 55, 2594). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Lamed, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Lamed, .He, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .PeFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 55 ∧ verseTotal .Hebrew v1_145 = 2594 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:15 (Pym 82, 4577). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Alef, .Bet, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Ayin, .Kaf, .He],
    [.Vav, .Yod, .Shin, .Pe, .Kaf, .Vav],
    [.Samekh, .Lamed, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Bet, .Het, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Mem, .Shin, .Het, .Yod, .Tav, .MemFinal],
    [.Lamed, .He, .Pe, .Yod, .Lamed],
    [.He, .Het, .Vav, .Mem, .He]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 82 ∧ verseTotal .Hebrew v1_146 = 4577 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:16 (Pym 56, 3356). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Shin, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Qof, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.He, .Nun, .He],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 56 ∧ verseTotal .Hebrew v1_147 = 3356 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:17 (Pym 64, 4588). -/
def v1_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.He, .Alef, .Tav, .He],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 64 ∧ verseTotal .Hebrew v1_148 = 4588 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:18 (Pym 46, 3415). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Lamed],
    [.Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Bet, .Alef, .Bet, .Lamed],
    [.Vav, .Kaf, .NunFinal],
    [.He, .Tav, .Mem, .Vav]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 46 ∧ verseTotal .Hebrew v1_149 = 3415 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:19 (Pym 57, 4403). -/
def v1_150 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Mem, .Yod],
    [.Alef, .Mem, .Vav, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .He],
    [.Mem, .Bet, .Qof, .Shin],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .He],
    [.Tav, .Bet, .Lamed, .Ayin],
    [.Nun, .Het, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 57 ∧ verseTotal .Hebrew v1_150 = 4403 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:20 (Pym 39, 1528). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Bet, .Lamed, .Ayin],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Shin, .Het, .Yod, .Tav]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 39 ∧ verseTotal .Hebrew v1_151 = 1528 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:21 (Pym 107, 6268). -/
def v1_152 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Shin, .Mem, .Vav],
    [.Nun, .Shin, .Alef],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.He, .Nun, .He],
    [.Resh, .Alef, .Shin, .Vav],
    [.Mem, .Shin, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Vav, .Mem, .He]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 107 ∧ verseTotal .Hebrew v1_152 = 6268 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:22 (Pym 104, 7242). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Het, .Kaf, .Mem, .Tav, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Shin, .Bet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Pe, .Tsadi, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 104 ∧ verseTotal .Hebrew v1_153 = 7242 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:23 (Pym 45, 1941). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.He, .Pe, .Lamed, .Tav, .Yod]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 45 ∧ verseTotal .Hebrew v1_154 = 1941 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:24 (Pym 31, 1265). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Samekh],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Lamed, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 31 ∧ verseTotal .Hebrew v1_155 = 1265 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:25 (Pym 23, 1607). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Yod, .Alef],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 23 ∧ verseTotal .Hebrew v1_156 = 1607 := ⟨rfl, rfl⟩

/-- 2 Samuel 20:26 (Pym 22, 695). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Yod, .Resh, .Alef],
    [.He, .Yod, .Alef, .Resh, .Yod],
    [.He, .Yod, .He],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 22 ∧ verseTotal .Hebrew v1_157 = 695 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:1 (Pym 92, 6173). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Yod, .Mem, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Dalet, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Gimel, .Bet, .Ayin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 92 ∧ verseTotal .Hebrew v1_158 = 6173 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:2 (Pym 113, 6437). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Gimel, .Bet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .Gimel, .Bet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Yod, .Tav, .Resh],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .He, .Kaf, .Tav, .MemFinal],
    [.Bet, .Qof, .Nun, .Alef, .Tav, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 113 ∧ verseTotal .Hebrew v1_159 = 6437 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:3 (Pym 49, 2496). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Bet, .Mem, .He],
    [.Alef, .Kaf, .Pe, .Resh],
    [.Vav, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 49 ∧ verseTotal .Hebrew v1_160 = 2496 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:4 (Pym 83, 4733). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.He, .Gimel, .Bet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 83 ∧ verseTotal .Hebrew v1_161 = 4733 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:5 (Pym 56, 3579). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Dalet, .Mem, .He],
    [.Lamed, .Nun, .Vav],
    [.Nun, .Shin, .Mem, .Dalet, .Nun, .Vav],
    [.Mem, .He, .Tav, .Yod, .Tsadi, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 56 ∧ verseTotal .Hebrew v1_162 = 3579 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:6 (Pym 66, 3745). -/
def v1_163 : VerseOf .Hebrew := [
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .He, .Vav, .Qof, .Ayin, .Nun, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Bet, .Ayin, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Het, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav, .NunFinal]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 66 ∧ verseTotal .Hebrew v1_163 = 3745 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:7 (Pym 71, 5038). -/
def v1_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Mem, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Pe, .Yod],
    [.Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Nun, .Tav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 71 ∧ verseTotal .Hebrew v1_164 = 5038 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:8 (Pym 99, 8428). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Resh, .Tsadi, .Pe, .He],
    [.Bet, .Tav],
    [.Alef, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Pe, .Bet, .Shin, .Tav],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Shin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Ayin, .Dalet, .Resh, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.He, .Mem, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 99 ∧ verseTotal .Hebrew v1_165 = 8428 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:9 (Pym 81, 5742). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Gimel, .Bet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Yod, .Ayin, .MemFinal],
    [.Bet, .He, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Shin, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet],
    [.Vav, .He, .MemFinal],
    [.He, .Mem, .Tav, .Vav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Lamed, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 81 ∧ verseTotal .Hebrew v1_166 = 5742 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:10 (Pym 102, 8110). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Resh, .Tsadi, .Pe, .He],
    [.Bet, .Tav],
    [.Alef, .Yod, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Qof],
    [.Vav, .Tav, .Tet, .He, .Vav],
    [.Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Tsadi, .Vav, .Resh],
    [.Mem, .Tav, .Het, .Lamed, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Ayin, .Dalet],
    [.Nun, .Tav, .KafFinal],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .He],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav, .Het],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 102 ∧ verseTotal .Hebrew v1_167 = 8110 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:11 (Pym 34, 3287). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Resh, .Tsadi, .Pe, .He],
    [.Bet, .Tav],
    [.Alef, .Yod, .He],
    [.Pe, .Lamed, .Gimel, .Shin],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 34 ∧ verseTotal .Hebrew v1_168 = 3287 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:12 (Pym 114, 10513). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Mem, .Alef, .Tav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Nun, .Bet, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Resh, .Het, .Bet],
    [.Bet, .Yod, .Tav],
    [.Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Vav, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Gimel, .Lamed, .Bet, .Ayin]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 114 ∧ verseTotal .Hebrew v1_169 = 10513 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:13 (Pym 55, 4873). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Mem, .Vav, .Qof, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 55 ∧ verseTotal .Hebrew v1_170 = 4873 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:14 (Pym 88, 6144). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Tsadi, .Lamed, .Ayin],
    [.Bet, .Qof, .Bet, .Resh],
    [.Qof, .Yod, .Shin],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 88 ∧ verseTotal .Hebrew v1_171 = 6144 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:15 (Pym 63, 4445). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .PeFinal],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 63 ∧ verseTotal .Hebrew v1_172 = 4445 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:16 (Pym 72, 5867). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Lamed, .Yod, .Dalet, .Yod],
    [.He, .Resh, .Pe, .He],
    [.Vav, .Mem, .Shin, .Qof, .Lamed],
    [.Qof, .Yod, .Nun, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Het, .Gimel, .Vav, .Resh],
    [.Het, .Dalet, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 72 ∧ verseTotal .Hebrew v1_173 = 5867 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:17 (Pym 91, 6740). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Alef, .Zayin],
    [.Nun, .Shin, .Bet, .Ayin, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav, .Nun, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He],
    [.Alef, .Tav],
    [.Nun, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 91 ∧ verseTotal .Hebrew v1_174 = 6740 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:18 (Pym 65, 4173). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Gimel, .Vav, .Bet],
    [.Ayin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.He, .Kaf, .He],
    [.Samekh, .Bet, .Kaf, .Yod],
    [.He, .Het, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Lamed, .Dalet, .Yod],
    [.He, .Resh, .Pe, .He]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 65 ∧ verseTotal .Hebrew v1_175 = 4173 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:19 (Pym 80, 5360). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Gimel, .Vav, .Bet],
    [.Ayin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Lamed, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Ayin, .Resh, .Yod],
    [.Alef, .Resh, .Gimel, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Lamed, .Het, .Mem, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.He, .Gimel, .Tav, .Yod],
    [.Vav, .Ayin, .TsadiFinal],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Kaf, .Mem, .Nun, .Vav, .Resh],
    [.Alef, .Resh, .Gimel, .Yod, .MemFinal]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 80 ∧ verseTotal .Hebrew v1_176 = 5360 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:20 (Pym 80, 5802). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Gimel, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Alef, .Tsadi, .Bet, .Ayin, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tsadi, .Bet, .Ayin, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Shin, .Shin],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .Dalet],
    [.Lamed, .He, .Resh, .Pe, .He]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 80 ∧ verseTotal .Hebrew v1_177 = 5802 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:21 (Pym 35, 2319). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Het, .Yod],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 35 ∧ verseTotal .Hebrew v1_178 = 2319 := ⟨rfl, rfl⟩

/-- 2 Samuel 21:22 (Pym 42, 2161). -/
def v1_179 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .He],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .He, .Resh, .Pe, .He],
    [.Bet, .Gimel, .Tav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 42 ∧ verseTotal .Hebrew v1_179 = 2161 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:1 (Pym 61, 3170). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Vav, .Mem, .Kaf, .PeFinal],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 61 ∧ verseTotal .Hebrew v1_180 = 3170 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:2 (Pym 27, 1218). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Lamed, .Ayin, .Yod],
    [.Vav, .Mem, .Tsadi, .Dalet, .Tav, .Yod],
    [.Vav, .Mem, .Pe, .Lamed, .Tet, .Yod],
    [.Lamed, .Yod]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 27 ∧ verseTotal .Hebrew v1_181 = 1218 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:3 (Pym 50, 3208). -/
def v1_182 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Alef, .Het, .Samekh, .He],
    [.Bet, .Vav],
    [.Mem, .Gimel, .Nun, .Yod],
    [.Vav, .Qof, .Resh, .NunFinal],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Mem, .Shin, .Gimel, .Bet, .Yod],
    [.Vav, .Mem, .Nun, .Vav, .Samekh, .Yod],
    [.Mem, .Shin, .Ayin, .Yod],
    [.Mem, .Het, .Mem, .Samekh],
    [.Tav, .Shin, .Ayin, .Nun, .Yod]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 50 ∧ verseTotal .Hebrew v1_182 = 3208 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:4 (Pym 22, 879). -/
def v1_183 : VerseOf .Hebrew := [
    [.Mem, .He, .Lamed, .Lamed],
    [.Alef, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Alef, .Yod, .Bet, .Yod],
    [.Alef, .Vav, .Shin, .Ayin]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 22 ∧ verseTotal .Hebrew v1_183 = 879 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:5 (Pym 30, 2031). -/
def v1_184 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Pe, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .Bet, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Nun, .Het, .Lamed, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Yod, .Bet, .Ayin, .Tav, .Nun, .Yod]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 30 ∧ verseTotal .Hebrew v1_184 = 2031 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:6 (Pym 24, 1609). -/
def v1_185 : VerseOf .Hebrew := [
    [.Het, .Bet, .Lamed, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Samekh, .Bet, .Nun, .Yod],
    [.Qof, .Dalet, .Mem, .Nun, .Yod],
    [.Mem, .Qof, .Shin, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 24 ∧ verseTotal .Hebrew v1_185 = 1609 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:7 (Pym 51, 2596). -/
def v1_186 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .He, .Yod, .Kaf, .Lamed, .Vav],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Vav]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 51 ∧ verseTotal .Hebrew v1_186 = 2596 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:8 (Pym 44, 4262). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Ayin, .Shin],
    [.Vav, .Tav, .Resh, .Ayin, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Samekh, .Dalet, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav],
    [.Vav, .Yod, .Tav, .Gimel, .Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Het, .Resh, .He],
    [.Lamed, .Vav]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 44 ∧ verseTotal .Hebrew v1_187 = 4262 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:9 (Pym 34, 2013). -/
def v1_188 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Ayin, .Shin, .NunFinal],
    [.Bet, .Alef, .Pe, .Vav],
    [.Vav, .Alef, .Shin],
    [.Mem, .Pe, .Yod, .Vav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Gimel, .Het, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 34 ∧ verseTotal .Hebrew v1_188 = 2013 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:10 (Pym 24, 2078). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 24 ∧ verseTotal .Hebrew v1_189 = 2078 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:11 (Pym 28, 1423). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Resh, .Vav, .Bet],
    [.Vav, .Yod, .Ayin, .PeFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Resh, .Vav, .Het]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 28 ∧ verseTotal .Hebrew v1_190 = 1423 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:12 (Pym 33, 3558). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tav],
    [.Het, .Shin, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Vav],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Het, .Shin, .Resh, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Bet, .Yod],
    [.Shin, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 33 ∧ verseTotal .Hebrew v1_191 = 3558 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:13 (Pym 18, 791). -/
def v1_192 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Gimel, .He],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Bet, .Ayin, .Resh, .Vav],
    [.Gimel, .Het, .Lamed, .Yod],
    [.Alef, .Shin]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 18 ∧ verseTotal .Hebrew v1_192 = 791 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:14 (Pym 27, 1600). -/
def v1_193 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.Mem, .NunFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .Vav]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 27 ∧ verseTotal .Hebrew v1_193 = 1600 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:15 (Pym 23, 1141). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Yod, .Tsadi, .MemFinal],
    [.Bet, .Resh, .Qof],
    [.Vav, .Yod, .He, .Mem, .MemFinal]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 23 ∧ verseTotal .Hebrew v1_194 = 1141 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:16 (Pym 43, 3287). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Pe, .Qof, .Yod],
    [.Yod, .MemFinal],
    [.Yod, .Gimel, .Lamed, .Vav],
    [.Mem, .Samekh, .Dalet, .Vav, .Tav],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Gimel, .Ayin, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Shin, .Mem, .Tav],
    [.Resh, .Vav, .Het],
    [.Alef, .Pe, .Vav]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 43 ∧ verseTotal .Hebrew v1_195 = 3287 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:17 (Pym 27, 1644). -/
def v1_196 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .Qof, .Het, .Nun, .Yod],
    [.Yod, .Mem, .Shin, .Nun, .Yod],
    [.Mem, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 27 ∧ verseTotal .Hebrew v1_196 = 1644 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:18 (Pym 28, 1048). -/
def v1_197 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Ayin, .Zayin],
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Tsadi, .Vav],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 28 ∧ verseTotal .Hebrew v1_197 = 1048 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:19 (Pym 28, 854). -/
def v1_198 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Dalet, .Mem, .Nun, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Ayin, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 28 ∧ verseTotal .Hebrew v1_198 = 854 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:20 (Pym 25, 1216). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Mem, .Resh, .Het, .Bet],
    [.Alef, .Tav, .Yod],
    [.Yod, .Het, .Lamed, .Tsadi, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 25 ∧ verseTotal .Hebrew v1_199 = 1216 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:21 (Pym 28, 1401). -/
def v1_200 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Mem, .Lamed, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Kaf, .Bet, .Resh],
    [.Yod, .Dalet, .Yod],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Yod]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 28 ∧ verseTotal .Hebrew v1_200 = 1401 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:22 (Pym 28, 2343). -/
def v1_201 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Resh, .Tav, .Yod],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Shin, .Ayin, .Tav, .Yod],
    [.Mem, .Alef, .Lamed, .He, .Yod]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 28 ∧ verseTotal .Hebrew v1_201 = 2343 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:23 (Pym 30, 1575). -/
def v1_202 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Vav],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 30 ∧ verseTotal .Hebrew v1_202 = 1575 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:24 (Pym 23, 1681). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod, .He],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Shin, .Tav, .Mem, .Resh, .He],
    [.Mem, .Ayin, .Vav, .Nun, .Yod]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 23 ∧ verseTotal .Hebrew v1_203 = 1681 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:25 (Pym 29, 1473). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Kaf, .Bet, .Resh, .Yod],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 29 ∧ verseTotal .Hebrew v1_204 = 1473 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:26 (Pym 25, 2755). -/
def v1_205 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Tav, .Tav, .Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Tav, .Tav, .Mem, .MemFinal]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 25 ∧ verseTotal .Hebrew v1_205 = 2755 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:27 (Pym 19, 2860). -/
def v1_206 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Nun, .Bet, .Resh],
    [.Tav, .Tav, .Bet, .Resh],
    [.Vav, .Ayin, .MemFinal],
    [.Ayin, .Qof, .Shin],
    [.Tav, .Tav, .Pe, .Lamed]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 19 ∧ verseTotal .Hebrew v1_206 = 2860 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:28 (Pym 30, 2809). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Ayin, .Nun, .Yod],
    [.Tav, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Pe, .Yod, .Lamed]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 30 ∧ verseTotal .Hebrew v1_207 = 2809 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:29 (Pym 26, 1130). -/
def v1_208 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Nun, .Yod, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Gimel, .Yod, .He],
    [.Het, .Shin, .Kaf, .Yod]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 26 ∧ verseTotal .Hebrew v1_208 = 1130 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:30 (Pym 25, 963). -/
def v1_209 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Kaf, .He],
    [.Alef, .Resh, .Vav, .TsadiFinal],
    [.Gimel, .Dalet, .Vav, .Dalet],
    [.Bet, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Lamed, .Gimel],
    [.Shin, .Vav, .Resh]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 25 ∧ verseTotal .Hebrew v1_209 = 963 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:31 (Pym 40, 2120). -/
def v1_210 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Resh, .Vav, .Pe, .He],
    [.Mem, .Gimel, .NunFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Het, .Samekh, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 40 ∧ verseTotal .Hebrew v1_210 = 2120 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:32 (Pym 34, 903). -/
def v1_211 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Yod],
    [.Tsadi, .Vav, .Resh],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 34 ∧ verseTotal .Hebrew v1_211 = 903 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:33 (Pym 23, 1553). -/
def v1_212 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.Mem, .Ayin, .Vav, .Zayin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Vav, .Yod, .Tav, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 23 ∧ verseTotal .Hebrew v1_212 = 1553 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:34 (Pym 29, 1815). -/
def v1_213 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Vav, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Kaf, .Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet, .Nun, .Yod]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 29 ∧ verseTotal .Hebrew v1_213 = 1815 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:35 (Pym 30, 2611). -/
def v1_214 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Mem, .Dalet],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Het, .Tav],
    [.Qof, .Shin, .Tav],
    [.Nun, .Het, .Vav, .Shin, .He],
    [.Zayin, .Resh, .Ayin, .Tav, .Yod]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 30 ∧ verseTotal .Hebrew v1_214 = 2611 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:36 (Pym 23, 2597). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Mem, .Gimel, .NunFinal],
    [.Yod, .Shin, .Ayin, .KafFinal],
    [.Vav, .Ayin, .Nun, .Tav, .KafFinal],
    [.Tav, .Resh, .Bet, .Nun, .Yod]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 23 ∧ verseTotal .Hebrew v1_215 = 2597 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:37 (Pym 26, 2219). -/
def v1_216 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Het, .Yod, .Bet],
    [.Tsadi, .Ayin, .Dalet, .Yod],
    [.Tav, .Het, .Tav, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Ayin, .Dalet, .Vav],
    [.Qof, .Resh, .Samekh, .Lamed, .Yod]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 26 ∧ verseTotal .Hebrew v1_216 = 2219 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:38 (Pym 30, 1630). -/
def v1_217 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Dalet, .Pe, .He],
    [.Alef, .Yod, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 30 ∧ verseTotal .Hebrew v1_217 = 1630 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:39 (Pym 32, 1714). -/
def v1_218 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Alef, .Mem, .Het, .Tsadi, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Vav, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 32 ∧ verseTotal .Hebrew v1_218 = 1714 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:40 (Pym 28, 2592). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .Resh, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Tav, .Kaf, .Resh, .Yod, .Ayin],
    [.Qof, .Mem, .Yod],
    [.Tav, .Het, .Tav, .Nun, .Yod]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 28 ∧ verseTotal .Hebrew v1_219 = 2592 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:41 (Pym 25, 2212). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Bet, .Yod],
    [.Tav, .Tav, .He],
    [.Lamed, .Yod],
    [.Ayin, .Resh, .PeFinal],
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Vav, .Alef, .Tsadi, .Mem, .Yod, .Tav, .MemFinal]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 25 ∧ verseTotal .Hebrew v1_220 = 2212 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:42 (Pym 24, 1127). -/
def v1_221 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Ayin, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Yod, .Ayin],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .MemFinal]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 24 ∧ verseTotal .Hebrew v1_221 = 1127 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:43 (Pym 31, 2230). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Het, .Qof, .MemFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Tet, .Yod, .Tet],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Alef, .Dalet, .Qof, .MemFinal],
    [.Alef, .Resh, .Qof, .Ayin, .MemFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 31 ∧ verseTotal .Hebrew v1_222 = 2230 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:44 (Pym 44, 3338). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Lamed, .Tet, .Nun, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Nun, .Yod],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 44 ∧ verseTotal .Hebrew v1_223 = 3338 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:45 (Pym 29, 2086). -/
def v1_224 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Yod, .Tav, .Kaf, .Het, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Shin, .Mem, .Vav, .Ayin],
    [.Alef, .Zayin, .NunFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 29 ∧ verseTotal .Hebrew v1_224 = 2086 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:46 (Pym 24, 1402). -/
def v1_225 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Yod, .Bet, .Lamed, .Vav],
    [.Vav, .Yod, .Het, .Gimel, .Resh, .Vav],
    [.Mem, .Mem, .Samekh, .Gimel, .Resh, .Vav, .Tav, .MemFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 24 ∧ verseTotal .Hebrew v1_225 = 1402 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:47 (Pym 30, 1572). -/
def v1_226 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Resh, .Vav, .KafFinal],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Vav, .Resh],
    [.Yod, .Shin, .Ayin, .Yod]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 30 ∧ verseTotal .Hebrew v1_226 = 1572 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:48 (Pym 28, 2465). -/
def v1_227 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.He, .Nun, .Tav, .NunFinal],
    [.Nun, .Qof, .Mem, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Mem, .Vav, .Resh, .Yod, .Dalet],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .Nun, .Yod]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 28 ∧ verseTotal .Hebrew v1_227 = 2465 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:49 (Pym 39, 2267). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Tsadi, .Yod, .Alef, .Yod],
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Vav, .Mem, .Qof, .Mem, .Yod],
    [.Tav, .Resh, .Vav, .Mem, .Mem, .Nun, .Yod],
    [.Mem, .Alef, .Yod, .Shin],
    [.Het, .Mem, .Samekh, .Yod, .MemFinal],
    [.Tav, .Tsadi, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 39 ∧ verseTotal .Hebrew v1_228 = 2267 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:50 (Pym 26, 932). -/
def v1_229 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Mem, .KafFinal],
    [.Alef, .Zayin, .Mem, .Resh]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 26 ∧ verseTotal .Hebrew v1_229 = 932 := ⟨rfl, rfl⟩

/-- 2 Samuel 22:51 (Pym 44, 2405). -/
def v1_230 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Dalet, .Yod, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Mem, .Shin, .Yod, .Het, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 44 ∧ verseTotal .Hebrew v1_230 = 2405 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:1 (Pym 69, 3571). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.He, .Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Vav, .Nun, .Alef, .MemFinal],
    [.He, .Gimel, .Bet, .Resh],
    [.He, .Qof, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Yod, .Het],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Nun, .Ayin, .Yod, .MemFinal],
    [.Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 69 ∧ verseTotal .Hebrew v1_231 = 3571 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:2 (Pym 24, 1436). -/
def v1_232 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Vav, .Mem, .Lamed, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Lamed, .Shin, .Vav, .Nun, .Yod]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 24 ∧ verseTotal .Hebrew v1_232 = 1436 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:3 (Pym 50, 3611). -/
def v1_233 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Tsadi, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Yod, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 50 ∧ verseTotal .Hebrew v1_233 = 3611 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:4 (Pym 39, 3234). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Alef, .Vav, .Resh],
    [.Bet, .Qof, .Resh],
    [.Yod, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Vav, .Tav],
    [.Mem, .Nun, .Gimel, .He],
    [.Mem, .Mem, .Tet, .Resh],
    [.Dalet, .Shin, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 39 ∧ verseTotal .Hebrew v1_234 = 3234 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:5 (Pym 64, 3689). -/
def v1_235 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Bet, .Yod, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Yod],
    [.Ayin, .Resh, .Vav, .Kaf, .He],
    [.Bet, .Kaf, .Lamed],
    [.Vav, .Shin, .Mem, .Resh, .He],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Pe, .TsadiFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Mem, .Yod, .Het]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 64 ∧ verseTotal .Hebrew v1_235 = 3689 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:6 (Pym 28, 754). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Kaf, .Qof, .Vav, .TsadiFinal],
    [.Mem, .Nun, .Dalet],
    [.Kaf, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Qof, .Het, .Vav]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 28 ∧ verseTotal .Hebrew v1_236 = 754 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:7 (Pym 42, 3596). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .He, .MemFinal],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Ayin, .TsadiFinal],
    [.Het, .Nun, .Yod, .Tav],
    [.Vav, .Bet, .Alef, .Shin],
    [.Shin, .Resh, .Vav, .PeFinal],
    [.Yod, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Shin, .Bet, .Tav]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 42 ∧ verseTotal .Hebrew v1_237 = 3596 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:8 (Pym 74, 5865). -/
def v1_238 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Yod, .Shin, .Bet],
    [.Bet, .Shin, .Bet, .Tav],
    [.Tav, .Het, .Kaf, .Mem, .Nun, .Yod],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.He, .Vav, .Alef],
    [.Ayin, .Dalet, .Yod, .Nun, .Vav],
    [.He, .Ayin, .Tsadi, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 74 ∧ verseTotal .Hebrew v1_238 = 5865 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:9 (Pym 74, 4550). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Vav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Dalet, .Dalet, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Het, .Yod],
    [.Bet, .Shin, .Lamed, .Shin, .He],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Het, .Resh, .Pe, .MemFinal],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 74 ∧ verseTotal .Hebrew v1_239 = 4550 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:10 (Pym 85, 4460). -/
def v1_240 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Qof, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Ayin, .He],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Tav, .Dalet, .Bet, .Qof],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.He, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Alef, .KafFinal],
    [.Lamed, .Pe, .Shin, .Tet]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 85 ∧ verseTotal .Hebrew v1_240 = 4460 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:11 (Pym 73, 5504). -/
def v1_241 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Shin, .Mem, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Gimel, .Alef],
    [.He, .Resh, .Resh, .Yod],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Het, .Yod, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .MemFinal],
    [.Het, .Lamed, .Qof, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Mem, .Lamed, .Alef, .He],
    [.Ayin, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Nun, .Samekh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 73 ∧ verseTotal .Hebrew v1_241 = 5504 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:12 (Pym 50, 3783). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Het, .Lamed, .Qof, .He],
    [.Vav, .Yod, .Tsadi, .Yod, .Lamed, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 50 ∧ verseTotal .Hebrew v1_242 = 3783 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:13 (Pym 68, 5408). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Mem, .He, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Resh, .Tav],
    [.Ayin, .Dalet, .Lamed, .MemFinal],
    [.Vav, .Het, .Yod, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Het, .Nun, .He],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 68 ∧ verseTotal .Hebrew v1_243 = 5408 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:14 (Pym 30, 1671). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Alef, .Zayin],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Tsadi, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 30 ∧ verseTotal .Hebrew v1_244 = 1671 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:15 (Pym 41, 3115). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Vav, .He],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Shin, .Qof, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Bet, .Alef, .Resh],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 41 ∧ verseTotal .Hebrew v1_245 = 3115 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:16 (Pym 92, 6877). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Ayin, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Bet, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Bet, .Alef, .Resh],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Shin, .Tav, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Samekh, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 92 ∧ verseTotal .Hebrew v1_246 = 6877 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:17 (Pym 74, 6000). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Shin, .Tav, .Yod],
    [.Zayin, .Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Nun, .Pe, .Shin, .Vav, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Shin, .Tav, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 74 ∧ verseTotal .Hebrew v1_247 = 6000 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:18 (Pym 68, 5521). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Resh, .Resh],
    [.Alef, .Tav],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Lamed, .Lamed],
    [.Vav, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .Lamed, .Shin, .He]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 68 ∧ verseTotal .Hebrew v1_248 = 5521 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:19 (Pym 36, 2231). -/
def v1_249 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Shin, .He],
    [.He, .Kaf, .Yod],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.He, .Shin, .Lamed, .Shin, .He],
    [.Lamed, .Alef],
    [.Bet, .Alef]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 36 ∧ verseTotal .Hebrew v1_249 = 2231 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:20 (Pym 87, 4318). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod],
    [.Resh, .Bet],
    [.Pe, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Qof, .Bet, .Tsadi, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Alef, .Resh, .Alef, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Vav, .He, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Alef, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Gimel]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 87 ∧ verseTotal .Hebrew v1_250 = 4318 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:21 (Pym 81, 5302). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Resh, .Alef, .He],
    [.Vav, .Bet, .Yod, .Dalet],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Het, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Shin, .Bet, .Tet],
    [.Vav, .Yod, .Gimel, .Zayin, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Mem, .Yod, .Dalet],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Vav, .Yod, .He, .Resh, .Gimel, .He, .Vav],
    [.Bet, .Het, .Nun, .Yod, .Tav, .Vav]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 81 ∧ verseTotal .Hebrew v1_251 = 5302 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:22 (Pym 35, 1920). -/
def v1_252 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .Lamed, .Shin, .He],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 35 ∧ verseTotal .Hebrew v1_252 = 1920 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:23 (Pym 41, 2830). -/
def v1_253 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.He, .Shin, .Lamed, .Shin, .He],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Vav, .Yod, .Shin, .Mem, .He, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Mem, .Ayin, .Tav, .Vav]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 41 ∧ verseTotal .Hebrew v1_253 = 2830 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:24 (Pym 34, 1821). -/
def v1_254 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Dalet, .Vav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 34 ∧ verseTotal .Hebrew v1_254 = 1821 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:25 (Pym 18, 941). -/
def v1_255 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.He, .Het, .Resh, .Dalet, .Yod],
    [.Alef, .Lamed, .Yod, .Qof, .Alef],
    [.He, .Het, .Resh, .Dalet, .Yod]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 18 ∧ verseTotal .Hebrew v1_255 = 941 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:26 (Pym 23, 1656). -/
def v1_256 : VerseOf .Hebrew := [
    [.Het, .Lamed, .TsadiFinal],
    [.He, .Pe, .Lamed, .Tet, .Yod],
    [.Ayin, .Yod, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.Ayin, .Qof, .Shin],
    [.He, .Tav, .Qof, .Vav, .Ayin, .Yod]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 23 ∧ verseTotal .Hebrew v1_256 = 1656 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:27 (Pym 21, 2050). -/
def v1_257 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod, .Ayin, .Zayin, .Resh],
    [.He, .Ayin, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Het, .Shin, .Tav, .Yod]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 21 ∧ verseTotal .Hebrew v1_257 = 2050 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:28 (Pym 20, 1057). -/
def v1_258 : VerseOf .Hebrew := [
    [.Tsadi, .Lamed, .Mem, .Vav, .NunFinal],
    [.He, .Alef, .Het, .Het, .Yod],
    [.Mem, .He, .Resh, .Yod],
    [.He, .Nun, .Tet, .Pe, .Tav, .Yod]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 20 ∧ verseTotal .Hebrew v1_258 = 1057 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:29 (Pym 37, 2187). -/
def v1_259 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Nun, .He],
    [.He, .Nun, .Tet, .Pe, .Tav, .Yod],
    [.Alef, .Tav, .Yod],
    [.Bet, .NunFinal],
    [.Resh, .Yod, .Bet, .Yod],
    [.Mem, .Gimel, .Bet, .Ayin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 37 ∧ verseTotal .Hebrew v1_259 = 2187 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:30 (Pym 22, 1413). -/
def v1_260 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Pe, .Resh, .Ayin, .Tav, .Nun, .Yod],
    [.He, .Dalet, .Yod],
    [.Mem, .Nun, .Het, .Lamed, .Yod],
    [.Gimel, .Ayin, .Shin]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 22 ∧ verseTotal .Hebrew v1_260 = 1413 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:31 (Pym 25, 1646). -/
def v1_261 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod],
    [.Ayin, .Lamed, .Bet, .Vav, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Tav, .Yod],
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.He, .Bet, .Resh, .Het, .Mem, .Yod]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 25 ∧ verseTotal .Hebrew v1_261 = 1646 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:32 (Pym 25, 1462). -/
def v1_262 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Het, .Bet, .Alef],
    [.He, .Shin, .Ayin, .Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 25 ∧ verseTotal .Hebrew v1_262 = 1462 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:33 (Pym 23, 1993). -/
def v1_263 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.He, .He, .Resh, .Resh, .Yod],
    [.Alef, .Het, .Yod, .Alef, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Resh, .Resh],
    [.He, .Alef, .Resh, .Resh, .Yod]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 23 ∧ verseTotal .Hebrew v1_263 = 1993 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:34 (Pym 39, 1720). -/
def v1_264 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Samekh, .Bet, .Yod],
    [.Bet, .NunFinal],
    [.He, .Mem, .Ayin, .Kaf, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.He, .Gimel, .Lamed, .Nun, .Yod]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 39 ∧ verseTotal .Hebrew v1_264 = 1720 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:35 (Pym 19, 1187). -/
def v1_265 : VerseOf .Hebrew := [
    [.Het, .Tsadi, .Resh, .Vav],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .Yod],
    [.Pe, .Ayin, .Resh, .Yod],
    [.He, .Alef, .Resh, .Bet, .Yod]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 19 ∧ verseTotal .Hebrew v1_265 = 1187 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:36 (Pym 20, 817). -/
def v1_266 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Tsadi, .Bet, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Dalet, .Yod]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 20 ∧ verseTotal .Hebrew v1_266 = 817 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:37 (Pym 35, 2078). -/
def v1_267 : VerseOf .Hebrew := [
    [.Tsadi, .Lamed, .Qof],
    [.He, .Ayin, .Mem, .Nun, .Yod],
    [.Nun, .Het, .Resh, .Yod],
    [.He, .Bet, .Alef, .Resh, .Tav, .Yod],
    [.Nun, .Shin, .Alef, .Yod],
    [.Kaf, .Lamed, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Yod, .He]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 35 ∧ verseTotal .Hebrew v1_267 = 2078 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:38 (Pym 17, 1736). -/
def v1_268 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Resh, .Alef],
    [.He, .Yod, .Tav, .Resh, .Yod],
    [.Gimel, .Resh, .Bet],
    [.He, .Yod, .Tav, .Resh, .Yod]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 17 ∧ verseTotal .Hebrew v1_268 = 1736 := ⟨rfl, rfl⟩

/-- 2 Samuel 23:39 (Pym 21, 1758). -/
def v1_269 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 21 ∧ verseTotal .Hebrew v1_269 = 1758 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:1 (Pym 57, 4183). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Het, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Mem, .Nun, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 57 ∧ verseTotal .Hebrew v1_270 = 4183 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:2 (Pym 81, 6000). -/
def v1_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Shin, .Resh],
    [.He, .Het, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Shin, .Vav, .Tet],
    [.Nun, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Pe, .Qof, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 81 ∧ verseTotal .Hebrew v1_271 = 6000 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:3 (Pym 88, 2781). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .He, .MemFinal],
    [.Vav, .Kaf, .He, .MemFinal],
    [.Mem, .Alef, .He],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 88 ∧ verseTotal .Hebrew v1_272 = 2781 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:4 (Pym 68, 3783). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 68 ∧ verseTotal .Hebrew v1_273 = 3783 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:5 (Pym 53, 3345). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Nun, .Het, .Lamed],
    [.He, .Gimel, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Ayin, .Zayin, .Resh]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 53 ∧ verseTotal .Hebrew v1_274 = 3345 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:6 (Pym 49, 2135). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Tav, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Dalet, .Nun, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Vav, .Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 49 ∧ verseTotal .Hebrew v1_275 = 2135 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:7 (Pym 49, 2027). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Tsadi, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 49 ∧ verseTotal .Hebrew v1_276 = 2027 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:8 (Pym 45, 3344). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Qof, .Tsadi, .He],
    [.Tav, .Shin, .Ayin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 45 ∧ verseTotal .Hebrew v1_277 = 3344 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:9 (Pym 81, 6189). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Mem, .Pe, .Qof, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod, .Lamed],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 81 ∧ verseTotal .Hebrew v1_278 = 6189 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:10 (Pym 89, 5829). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Lamed, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Samekh, .Pe, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Bet, .Resh],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Kaf, .Lamed, .Tav, .Yod],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 89 ∧ verseTotal .Hebrew v1_279 = 5829 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:11 (Pym 41, 1143). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Het, .Zayin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 41 ∧ verseTotal .Hebrew v1_280 = 1143 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:12 (Pym 56, 3132). -/
def v1_281 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Shin],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Vav, .Tet, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Het, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Het, .Tav],
    [.Mem, .He, .MemFinal],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 56 ∧ verseTotal .Hebrew v1_281 = 3132 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:13 (Pym 121, 8014). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Dalet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Tav, .Bet, .Vav, .Alef],
    [.Lamed, .KafFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Nun, .Samekh, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tsadi, .Resh, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Resh, .Dalet, .Pe, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.He, .Yod, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Ayin, .Tav, .He],
    [.Dalet, .Ayin],
    [.Vav, .Resh, .Alef, .He],
    [.Mem, .He],
    [.Alef, .Shin, .Yod, .Bet],
    [.Shin, .Lamed, .Het, .Yod],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 121 ∧ verseTotal .Hebrew v1_282 = 8014 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:14 (Pym 55, 1692). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Gimel, .Dalet],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Nun, .Pe, .Lamed, .He],
    [.Nun, .Alef],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Resh, .Het, .Mem, .Vav],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Pe, .Lamed, .He]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 55 ∧ verseTotal .Hebrew v1_283 = 1692 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:15 (Pym 63, 4512). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .He, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Mem, .Tav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 63 ∧ verseTotal .Hebrew v1_284 = 4512 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:16 (Pym 97, 5359). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Shin, .Het, .Tav, .He],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Bet, .Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Ayin, .Tav, .He],
    [.He, .Resh, .PeFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Gimel, .Resh, .NunFinal],
    [.He, .Alef, .Vav, .Resh, .Nun, .He],
    [.He, .Yod, .Bet, .Samekh, .Yod]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 97 ∧ verseTotal .Hebrew v1_285 = 5359 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:17 (Pym 92, 4584). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Mem, .Kaf, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Ayin, .Vav, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .Vav],
    [.Tav, .He, .Yod],
    [.Nun, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Yod],
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 92 ∧ verseTotal .Hebrew v1_286 = 4584 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:18 (Pym 55, 1410). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Dalet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Lamed, .He],
    [.He, .Qof, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Zayin, .Bet, .Het],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.Alef, .Resh, .Nun, .Yod, .He],
    [.He, .Yod, .Bet, .Samekh, .Yod]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 55 ∧ verseTotal .Hebrew v1_287 = 1410 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:19 (Pym 24, 1011). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Gimel, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 24 ∧ verseTotal .Hebrew v1_288 = 1011 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:20 (Pym 64, 4020). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Qof, .PeFinal],
    [.Alef, .Resh, .Vav, .Nun, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Resh, .Vav, .Nun, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Pe, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 64 ∧ verseTotal .Hebrew v1_289 = 4020 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:21 (Pym 83, 4356). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Nun, .He],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Qof, .Nun, .Vav, .Tav],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Ayin, .Tsadi, .Resh],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 83 ∧ verseTotal .Hebrew v1_290 = 4356 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:22 (Pym 70, 2683). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .Qof, .Het],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Vav],
    [.Resh, .Alef, .He],
    [.He, .Bet, .Qof, .Resh],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Vav, .He, .Mem, .Resh, .Gimel, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.He, .Bet, .Qof, .Resh],
    [.Lamed, .Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 70 ∧ verseTotal .Hebrew v1_291 = 2683 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:23 (Pym 48, 2089). -/
def v1_292 : VerseOf .Hebrew := [
    [.He, .Kaf, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Resh, .Vav, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .Resh, .Tsadi, .KafFinal]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 48 ∧ verseTotal .Hebrew v1_292 = 2089 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:24 (Pym 94, 5187). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Vav, .Nun, .He],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Qof, .Nun, .Vav],
    [.Alef, .Qof, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Mem, .Het, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Het, .Nun, .MemFinal],
    [.Vav, .Yod, .Qof, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 94 ∧ verseTotal .Hebrew v1_293 = 5187 := ⟨rfl, rfl⟩

/-- 2 Samuel 24:25 (Pym 63, 4196). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Ayin, .Tsadi, .Resh],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 63 ∧ verseTotal .Hebrew v1_294 = 4196 := ⟨rfl, rfl⟩
