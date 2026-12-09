/-!
# The Tapestry — Tanakh 39-2Chr, part 1 of 3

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


/-- 2 Chronicles 1:1 (Pym 49, 2023). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed, .He, .Vav],
    [.Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 49 ∧ verseTotal .Hebrew v0_0 = 2023 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:2 (Pym 65, 4885). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 65 ∧ verseTotal .Hebrew v0_1 = 4885 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:3 (Pym 73, 3678). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Bet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.He, .Yod, .He],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 73 ∧ verseTotal .Hebrew v0_2 = 3678 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:4 (Pym 59, 2496). -/
def v0_3 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Ayin, .Lamed, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Nun, .Tet, .He],
    [.Lamed, .Vav],
    [.Alef, .He, .Lamed],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 59 ∧ verseTotal .Hebrew v0_3 = 2496 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:5 (Pym 62, 4388). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Dalet, .Resh, .Shin, .He, .Vav],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .He, .Qof, .He, .Lamed]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 62 ∧ verseTotal .Hebrew v0_4 = 4388 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:6 (Pym 55, 3483). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 55 ∧ verseTotal .Hebrew v0_5 = 3483 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:7 (Pym 40, 2011). -/
def v0_6 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Alef, .Lamed],
    [.Mem, .He],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 40 ∧ verseTotal .Hebrew v0_6 = 2011 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:8 (Pym 51, 3581). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Mem, .Lamed, .Kaf, .Tav, .Nun, .Yod],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 51 ∧ verseTotal .Hebrew v0_7 = 3581 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:9 (Pym 55, 3130). -/
def v0_8 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Alef, .Mem, .NunFinal],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Mem, .Lamed, .Kaf, .Tav, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 55 ∧ verseTotal .Hebrew v0_8 = 3130 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:10 (Pym 57, 2659). -/
def v0_9 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Mem, .Dalet, .Ayin],
    [.Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Tsadi, .Alef, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Bet, .Vav, .Alef, .He],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Zayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 57 ∧ verseTotal .Hebrew v0_9 = 2659 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:11 (Pym 124, 10247). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Vav, .Tav, .Shin, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Mem, .Dalet, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Pe, .Vav, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 124 ∧ verseTotal .Hebrew v0_10 = 10247 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:12 (Pym 74, 3919). -/
def v0_11 : VerseOf .Hebrew := [
    [.He, .Het, .Kaf, .Mem, .He],
    [.Vav, .He, .Mem, .Dalet, .Ayin],
    [.Nun, .Tav, .Vav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Vav, .Nun, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .NunFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 74 ∧ verseTotal .Hebrew v0_11 = 3919 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:13 (Pym 51, 2804). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 51 ∧ verseTotal .Hebrew v0_12 = 2804 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:14 (Pym 83, 5665). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Yod, .Het, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 83 ∧ verseTotal .Hebrew v0_13 = 5665 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:15 (Pym 63, 5094). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Kaf, .Shin, .Qof, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Pe, .Lamed, .He],
    [.Lamed, .Resh, .Bet]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 63 ∧ verseTotal .Hebrew v0_14 = 5094 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:16 (Pym 51, 2707). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Tsadi, .Alef],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Vav, .Alef],
    [.Samekh, .Het, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Qof, .Vav, .Alef],
    [.Yod, .Qof, .Het, .Vav],
    [.Bet, .Mem, .Het, .Yod, .Resh]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 51 ∧ verseTotal .Hebrew v0_15 = 2707 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:17 (Pym 80, 3976). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Resh, .Kaf, .Bet, .He],
    [.Bet, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Bet, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 80 ∧ verseTotal .Hebrew v0_16 = 3976 := ⟨rfl, rfl⟩

/-- 2 Chronicles 1:18 (Pym 35, 2878). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 35 ∧ verseTotal .Hebrew v0_17 = 2878 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:1 (Pym 70, 5491). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Samekh, .Bet, .Lamed],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Tsadi, .Bet],
    [.Bet, .He, .Resh],
    [.Vav, .Mem, .Nun, .Tsadi, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 70 ∧ verseTotal .Hebrew v0_18 = 5491 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:2 (Pym 69, 5827). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Lamed],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 69 ∧ verseTotal .Hebrew v0_19 = 5827 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:3 (Pym 120, 8309). -/
def v0_20 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Bet, .Vav, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .He, .Qof, .Dalet, .Yod, .Shin],
    [.Lamed, .Vav],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Qof, .Tet, .Resh, .Tav],
    [.Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Vav, .Lamed, .Ayin, .Resh, .Bet],
    [.Lamed, .Shin, .Bet, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 120 ∧ verseTotal .Hebrew v0_20 = 8309 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:4 (Pym 40, 1447). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Bet, .Vav, .Nun, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 40 ∧ verseTotal .Hebrew v0_21 = 1447 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:5 (Pym 77, 4443). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Yod, .Ayin, .Tsadi, .Resh],
    [.Kaf, .Het],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Kaf, .Lamed, .He, .Vav],
    [.Vav, .Mem, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Bet, .Nun, .He],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 77 ∧ verseTotal .Hebrew v0_22 = 4443 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:6 (Pym 115, 7926). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Bet, .Alef, .Resh, .Gimel, .Vav, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Lamed],
    [.Vav, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Lamed, .Pe, .Tav, .Het],
    [.Pe, .Tav, .Vav, .Het, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 115 ∧ verseTotal .Hebrew v0_23 = 7926 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:7 (Pym 87, 4353). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het],
    [.Lamed, .Yod],
    [.Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .Gimel, .Vav, .Mem, .Yod, .MemFinal],
    [.Mem, .He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Resh, .Vav, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 87 ∧ verseTotal .Hebrew v0_24 = 4353 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:8 (Pym 40, 1840). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Bet, .Vav, .Nun, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Pe, .Lamed, .Alef]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 40 ∧ verseTotal .Hebrew v0_25 = 1840 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:9 (Pym 100, 8035). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Het, .Tet, .Bet, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Resh, .Tav, .Yod],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Mem, .Kaf, .Vav, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 100 ∧ verseTotal .Hebrew v0_26 = 8035 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:10 (Pym 55, 3793). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Resh],
    [.Bet, .Kaf, .Tav, .Bet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Alef, .He, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Nun, .Tav, .Nun, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 55 ∧ verseTotal .Hebrew v0_27 = 3793 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:11 (Pym 104, 7496). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Shin, .Kaf, .Lamed],
    [.Vav, .Bet, .Yod, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 104 ∧ verseTotal .Hebrew v0_28 = 7496 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:12 (Pym 31, 2062). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Bet, .Yod, .Nun, .He],
    [.Lamed, .Het, .Vav, .Resh, .MemFinal],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 31 ∧ verseTotal .Hebrew v0_29 = 2062 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:13 (Pym 143, 9237). -/
def v0_30 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Shin, .He],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Dalet, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Resh, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Nun, .Het, .Shin, .Tav],
    [.Bet, .Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Bet, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Bet, .Bet, .Vav, .TsadiFinal],
    [.Vav, .Bet, .Kaf, .Resh, .Mem, .Yod, .Lamed],
    [.Vav, .Lamed, .Pe, .Tav, .Het],
    [.Kaf, .Lamed],
    [.Pe, .Tav, .Vav, .Het],
    [.Vav, .Lamed, .Het, .Shin, .Bet],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Shin, .Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Ayin, .MemFinal],
    [.Het, .Kaf, .Mem, .Yod, .KafFinal],
    [.Vav, .Het, .Kaf, .Mem, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 143 ∧ verseTotal .Hebrew v0_30 = 9237 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:14 (Pym 45, 2937). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Het, .Tet, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .He, .Yod, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Shin, .Lamed, .Het],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 45 ∧ verseTotal .Hebrew v0_31 = 2937 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:15 (Pym 67, 4733). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Kaf, .Resh, .Tav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Tsadi, .Resh, .Kaf, .KafFinal],
    [.Vav, .Nun, .Bet, .Yod, .Alef, .MemFinal],
    [.Lamed, .KafFinal],
    [.Resh, .Pe, .Samekh, .Dalet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .MemFinal],
    [.Yod, .Pe, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 67 ∧ verseTotal .Hebrew v0_32 = 4733 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:16 (Pym 93, 7242). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Gimel, .Yod, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Pe, .Resh, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 93 ∧ verseTotal .Hebrew v0_33 = 7242 := ⟨rfl, rfl⟩

/-- 2 Chronicles 2:17 (Pym 67, 5085). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .He, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Samekh, .Bet, .Lamed],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Tsadi, .Bet],
    [.Bet, .He, .Resh],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Mem, .Nun, .Tsadi, .Het, .Yod, .MemFinal],
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 67 ∧ verseTotal .Hebrew v0_34 = 5085 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:1 (Pym 85, 5099). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .He, .Resh],
    [.He, .Mem, .Vav, .Resh, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Resh, .Alef, .He],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 85 ∧ verseTotal .Hebrew v0_35 = 5099 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:2 (Pym 36, 3140). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Shin, .Nun, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 36 ∧ verseTotal .Hebrew v0_36 = 3140 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:3 (Pym 68, 5555). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Vav, .Samekh, .Dalet],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Alef, .Resh, .KafFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Bet, .Mem, .Dalet, .He],
    [.He, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Alef, .Mem, .Vav, .Tav],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Alef, .Mem, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 68 ∧ verseTotal .Hebrew v0_37 = 5555 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:4 (Pym 72, 4338). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Resh, .Het, .Bet],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Mem, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Bet, .He],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Pe, .He, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Mem, .He],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 72 ∧ verseTotal .Hebrew v0_38 = 4338 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:5 (Pym 55, 4163). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Het, .Pe, .He],
    [.Ayin, .TsadiFinal],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Pe, .He, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .Vav, .Bet],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Shin, .Resh, .Vav, .Tav]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 55 ∧ verseTotal .Hebrew v0_39 = 4163 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:6 (Pym 36, 2858). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Lamed, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Zayin, .He, .Bet],
    [.Pe, .Resh, .Vav, .Yod, .MemFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 36 ∧ verseTotal .Hebrew v0_40 = 2858 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:7 (Pym 57, 5035). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .PeFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Qof, .Resh, .Vav, .Tav],
    [.He, .Samekh, .Pe, .Yod, .MemFinal],
    [.Vav, .Qof, .Yod, .Resh, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Dalet, .Lamed, .Tav, .Vav, .Tav, .Yod, .Vav],
    [.Zayin, .He, .Bet],
    [.Vav, .Pe, .Tav, .Het],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Resh, .Vav, .Tav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 57 ∧ verseTotal .Hebrew v0_41 = 5035 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:8 (Pym 81, 7025). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Resh, .Het, .Bet],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Mem, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .Bet, .Vav],
    [.Alef, .Mem, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Pe, .He, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 81 ∧ verseTotal .Hebrew v0_42 = 7025 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:9 (Pym 39, 2808). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Mem, .Samekh, .Mem, .Resh, .Vav, .Tav],
    [.Lamed, .Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Vav, .Tav],
    [.Het, .Pe, .He],
    [.Zayin, .He, .Bet]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 39 ∧ verseTotal .Hebrew v0_43 = 2808 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:10 (Pym 48, 3773). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Bet, .Yod, .Tav],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Tsadi, .Ayin, .Tsadi, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Pe, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 48 ∧ verseTotal .Hebrew v0_44 = 3773 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:11 (Pym 86, 6360). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .Pe, .Yod],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Resh, .Kaf, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Nun, .PeFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Mem, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Mem, .Gimel, .Ayin, .Tav],
    [.Lamed, .Qof, .Yod, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Kaf, .Nun, .PeFinal],
    [.He, .Alef, .Het, .Resh, .Tav],
    [.Alef, .Mem, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Mem, .Gimel, .Yod, .Ayin],
    [.Lamed, .Kaf, .Nun, .PeFinal],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Alef, .Het, .Resh]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 86 ∧ verseTotal .Hebrew v0_45 = 6360 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:12 (Pym 66, 4390). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .PeFinal],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Mem, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Mem, .Gimel, .Yod, .Ayin],
    [.Lamed, .Qof, .Yod, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Kaf, .Nun, .PeFinal],
    [.He, .Alef, .Het, .Resh, .Tav],
    [.Alef, .Mem, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Dalet, .Bet, .Qof, .He],
    [.Lamed, .Kaf, .Nun, .PeFinal],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Alef, .Het, .Resh]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 66 ∧ verseTotal .Hebrew v0_46 = 4390 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:13 (Pym 55, 3417). -/
def v0_47 : VerseOf .Hebrew := [
    [.Kaf, .Nun, .Pe, .Yod],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 55 ∧ verseTotal .Hebrew v0_47 = 3417 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:14 (Pym 45, 3562). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Pe, .Resh, .Kaf, .Tav],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Lamed],
    [.Vav, .Bet, .Vav, .TsadiFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 45 ∧ verseTotal .Hebrew v0_48 = 3562 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:15 (Pym 59, 5729). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .He, .Tsadi, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Alef, .Mem, .Vav, .Tav],
    [.Het, .Mem, .Shin]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 59 ∧ verseTotal .Hebrew v0_49 = 5729 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:16 (Pym 54, 5898). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Resh, .Shin, .Resh, .Vav, .Tav],
    [.Bet, .Dalet, .Bet, .Yod, .Resh],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .Shin, .Resh, .Shin, .Resh, .Vav, .Tav]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 54 ∧ verseTotal .Hebrew v0_50 = 5898 := ⟨rfl, rfl⟩

/-- 2 Chronicles 3:17 (Pym 71, 3329). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Alef, .Het, .Dalet],
    [.Mem, .He, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod],
    [.Bet, .Ayin, .Zayin]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 71 ∧ verseTotal .Hebrew v0_51 = 3329 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:1 (Pym 50, 4557). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Zayin, .Bet, .Het],
    [.Nun, .Het, .Shin, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Vav, .Mem, .Tav, .Vav]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 50 ∧ verseTotal .Hebrew v0_52 = 4557 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:2 (Pym 74, 5869). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Mem, .Vav, .Tsadi, .Qof],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He],
    [.Mem, .Shin, .Pe, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Pe, .Tav, .Vav],
    [.Ayin, .Gimel, .Vav, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Het, .Mem, .Shin],
    [.Bet, .Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Vav, .Qof, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Yod, .Samekh, .Bet],
    [.Alef, .Tav, .Vav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 74 ∧ verseTotal .Hebrew v0_53 = 5869 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:3 (Pym 79, 5621). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Mem, .Vav, .Tav],
    [.Bet, .Qof, .Resh, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Vav, .Bet, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He],
    [.Mem, .Qof, .Yod, .Pe, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Yod, .Tsadi, .Vav, .Qof, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Qof, .Tav, .Vav]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 79 ∧ verseTotal .Hebrew v0_54 = 5621 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:4 (Pym 97, 6550). -/
def v0_55 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Qof, .Resh],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Nun, .Gimel, .Bet, .He],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Vav, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 97 ∧ verseTotal .Hebrew v0_55 = 6550 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:5 (Pym 54, 5111). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Yod, .Vav],
    [.Tet, .Pe, .Het],
    [.Vav, .Shin, .Pe, .Tav, .Vav],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Shin, .Pe, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.Pe, .Resh, .Het],
    [.Shin, .Vav, .Shin, .Nun, .He],
    [.Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Yod, .Kaf, .Yod, .Lamed]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 54 ∧ verseTotal .Hebrew v0_56 = 5111 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:6 (Pym 81, 4941). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Yod, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Het, .Mem, .Shin, .He],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Mem, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Lamed, .Resh, .Het, .Tsadi, .He],
    [.Bet, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Yod, .Dalet, .Yod, .Het, .Vav],
    [.Bet, .MemFinal],
    [.Vav, .He, .Yod, .MemFinal],
    [.Lamed, .Resh, .Het, .Tsadi, .He],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 81 ∧ verseTotal .Hebrew v0_57 = 4941 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:7 (Pym 51, 4363). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Mem, .Nun, .Resh, .Vav, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Het, .Mem, .Shin],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Shin, .Mem, .Alef, .Vav, .Lamed]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 51 ∧ verseTotal .Hebrew v0_58 = 4363 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:8 (Pym 58, 3978). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Yod, .Nun, .Het],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Het, .Mem, .Shin, .He],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Mem, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Zayin, .Resh, .Qof, .Yod],
    [.Zayin, .He, .Bet],
    [.Mem, .Alef, .He]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 58 ∧ verseTotal .Hebrew v0_59 = 3978 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:9 (Pym 52, 4152). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Het, .Tsadi, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Zayin, .Resh, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Lamed, .Ayin, .Zayin, .Resh, .He],
    [.Vav, .Dalet, .Lamed, .Tav, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Tsadi, .Pe, .He],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 52 ∧ verseTotal .Hebrew v0_60 = 4152 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:10 (Pym 31, 2342). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Kaf, .Tav, .PeFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Mem, .Vav, .Lamed],
    [.Nun, .Gimel, .Bet, .He]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 31 ∧ verseTotal .Hebrew v0_61 = 2342 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:11 (Pym 79, 6937). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.He, .Samekh, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 79 ∧ verseTotal .Hebrew v0_62 = 6937 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:12 (Pym 85, 9446). -/
def v0_63 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Lamed, .Vav, .Tav],
    [.Vav, .He, .Kaf, .Tav, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Kaf, .Vav, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 85 ∧ verseTotal .Hebrew v0_63 = 9446 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:13 (Pym 87, 8746). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Lamed, .Shin, .Tav, .Yod],
    [.He, .Shin, .Bet, .Kaf, .Vav, .Tav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Kaf, .He],
    [.He, .Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 87 ∧ verseTotal .Hebrew v0_64 = 8746 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:14 (Pym 32, 3347). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 32 ∧ verseTotal .Hebrew v0_65 = 3347 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:15 (Pym 27, 2977). -/
def v0_66 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 27 ∧ verseTotal .Hebrew v0_66 = 2977 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:16 (Pym 72, 5805). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Lamed, .Gimel, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Het, .Shin, .Tav],
    [.Mem, .Resh, .Vav, .Qof]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 72 ∧ verseTotal .Hebrew v0_67 = 5805 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:17 (Pym 42, 2300). -/
def v0_68 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Kaf, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Tsadi, .Qof, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Bet, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Bet, .Yod, .NunFinal],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Tsadi, .Resh, .Dalet, .Tav, .He]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 42 ∧ verseTotal .Hebrew v0_68 = 2300 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:18 (Pym 42, 2886). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Het, .Qof, .Resh],
    [.Mem, .Shin, .Qof, .Lamed],
    [.He, .Nun, .Het, .Shin, .Tav]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 42 ∧ verseTotal .Hebrew v0_69 = 2886 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:19 (Pym 64, 4434). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.He, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 64 ∧ verseTotal .Hebrew v0_70 = 4434 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:20 (Pym 42, 3284). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Nun, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Resh, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Yod, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 42 ∧ verseTotal .Hebrew v0_71 = 3284 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:21 (Pym 33, 1741). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Resh, .Het],
    [.Vav, .He, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .He, .Mem, .Lamed, .Qof, .Het, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.He, .Vav, .Alef],
    [.Mem, .Kaf, .Lamed, .Vav, .Tav],
    [.Zayin, .He, .Bet]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 33 ∧ verseTotal .Hebrew v0_72 = 1741 := ⟨rfl, rfl⟩

/-- 2 Chronicles 4:22 (Pym 86, 7370). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .He, .Kaf, .Pe, .Vav, .Tav],
    [.Vav, .He, .Mem, .Het, .Tav, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Vav, .Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav, .Yod, .Vav],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Vav, .Tav],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Dalet, .Lamed, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .He, .Yod, .Kaf, .Lamed],
    [.Zayin, .He, .Bet]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 86 ∧ verseTotal .Hebrew v0_73 = 7370 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:1 (Pym 95, 7160). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 95 ∧ verseTotal .Hebrew v0_74 = 7160 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:2 (Pym 98, 7463). -/
def v0_75 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Qof, .He, .Yod, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Yod, .Alef],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 98 ∧ verseTotal .Hebrew v0_75 = 7463 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:3 (Pym 37, 1914). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Gimel],
    [.He, .Vav, .Alef],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Ayin, .Yod]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 37 ∧ verseTotal .Hebrew v0_76 = 1914 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:4 (Pym 33, 1860). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 33 ∧ verseTotal .Hebrew v0_77 = 1860 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:5 (Pym 59, 3586). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .He, .Lamed],
    [.He, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 59 ∧ verseTotal .Hebrew v0_78 = 3586 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:6 (Pym 73, 4109). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Nun, .Vav],
    [.Mem, .Resh, .Bet]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 73 ∧ verseTotal .Hebrew v0_79 = 4109 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:7 (Pym 70, 4524). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Yod, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Kaf, .Nun, .Pe, .Yod],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 70 ∧ verseTotal .Hebrew v0_80 = 4524 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:8 (Pym 65, 2788). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Kaf, .Samekh, .Vav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 65 ∧ verseTotal .Hebrew v0_81 = 2788 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:9 (Pym 70, 2813). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Resh, .Yod, .Kaf, .Vav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 70 ∧ verseTotal .Hebrew v0_82 = 2813 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:10 (Pym 62, 5800). -/
def v0_83 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Alef, .Resh, .Vav, .NunFinal],
    [.Resh, .Qof],
    [.Shin, .Nun, .Yod],
    [.He, .Lamed, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 62 ∧ verseTotal .Hebrew v0_83 = 5800 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:11 (Pym 58, 3665). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Tsadi, .Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Resh],
    [.Lamed, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 58 ∧ verseTotal .Hebrew v0_84 = 3665 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:12 (Pym 123, 6893). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Lamed, .He, .Yod, .Mem, .NunFinal],
    [.Lamed, .Yod, .Dalet, .Tav, .Vav, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Vav, .TsadiFinal],
    [.Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Mem, .Het, .Tsadi, .Resh, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 123 ∧ verseTotal .Hebrew v0_85 = 6893 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:13 (Pym 128, 6580). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Lamed, .Mem, .Het, .Tsadi, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Ayin],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Vav, .Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .He, .Resh, .Yod, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed, .Yod],
    [.He, .Shin, .Yod, .Resh],
    [.Vav, .Bet, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Alef],
    [.Ayin, .Nun, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 128 ∧ verseTotal .Hebrew v0_86 = 6580 := ⟨rfl, rfl⟩

/-- 2 Chronicles 5:14 (Pym 54, 2731). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Vav, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 54 ∧ verseTotal .Hebrew v0_87 = 2731 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:1 (Pym 26, 1679). -/
def v0_88 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Shin, .Kaf, .Vav, .NunFinal],
    [.Bet, .Ayin, .Resh, .Pe, .Lamed]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 26 ∧ verseTotal .Hebrew v0_88 = 1679 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:2 (Pym 33, 2110). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Zayin, .Bet, .Lamed],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Shin, .Bet, .Tav, .KafFinal],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 33 ∧ verseTotal .Hebrew v0_89 = 2110 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:3 (Pym 46, 2937). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Vav, .Mem, .Dalet]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 46 ∧ verseTotal .Hebrew v0_90 = 2937 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:4 (Pym 54, 2721). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Pe, .Yod, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Bet, .Yod, .Dalet, .Yod, .Vav],
    [.Mem, .Lamed, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 54 ∧ verseTotal .Hebrew v0_91 = 2721 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:5 (Pym 101, 8571). -/
def v0_92 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .Alef, .Yod, .Shin],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 101 ∧ verseTotal .Hebrew v0_92 = 8571 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:6 (Pym 47, 3401). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Het, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Bet, .Het, .Resh],
    [.Bet, .Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 47 ∧ verseTotal .Hebrew v0_93 = 3401 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:7 (Pym 40, 2095). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 40 ∧ verseTotal .Hebrew v0_94 = 2095 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:8 (Pym 62, 3092). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod],
    [.He, .Tet, .Yod, .Bet, .Vav, .Tav],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 62 ∧ verseTotal .Hebrew v0_95 = 3092 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:9 (Pym 46, 2899). -/
def v0_96 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Nun, .KafFinal],
    [.He, .Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .Het, .Lamed, .Tsadi, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 46 ∧ verseTotal .Hebrew v0_96 = 2899 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:10 (Pym 85, 5748). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Qof, .Vav, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Bet, .Nun, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 85 ∧ verseTotal .Hebrew v0_97 = 5748 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:11 (Pym 43, 4673). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 43 ∧ verseTotal .Hebrew v0_98 = 4673 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:12 (Pym 39, 1878). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .Vav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 39 ∧ verseTotal .Hebrew v0_99 = 1878 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:13 (Pym 118, 9363). -/
def v0_100 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Yod, .Vav, .Resh],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Zayin, .Resh, .He],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Alef, .Mem, .Vav, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .Vav],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .Vav],
    [.He, .Shin, .Mem, .Yod, .Mem, .He]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 118 ∧ verseTotal .Hebrew v0_100 = 9363 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:14 (Pym 76, 3594). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .He, .Het, .Samekh, .Dalet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .MemFinal]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 76 ∧ verseTotal .Hebrew v0_101 = 3594 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:15 (Pym 55, 4478). -/
def v0_102 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .Dalet, .KafFinal],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 55 ∧ verseTotal .Hebrew v0_102 = 4478 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:16 (Pym 118, 10172). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Qof],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Tav, .Vav, .Resh, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 118 ∧ verseTotal .Hebrew v0_103 = 10172 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:17 (Pym 42, 2708). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Alef, .Mem, .NunFinal],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 42 ∧ verseTotal .Hebrew v0_104 = 2708 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:18 (Pym 71, 4297). -/
def v0_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Alef, .Mem, .Nun, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Kaf, .Lamed, .Vav, .KafFinal],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 71 ∧ verseTotal .Hebrew v0_105 = 4297 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:19 (Pym 66, 5211). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Nun, .Tav, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.He, .Resh, .Nun, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Tav, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Mem, .Tav, .Pe, .Lamed, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 66 ∧ verseTotal .Hebrew v0_106 = 5211 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:20 (Pym 90, 6970). -/
def v0_107 : VerseOf .Hebrew := [
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Pe, .Tav, .Het, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Shin, .Mem, .KafFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Ayin],
    [.Alef, .Lamed],
    [.He, .Tav, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 90 ∧ verseTotal .Hebrew v0_107 = 6970 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:21 (Pym 79, 7415). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Mem, .Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Vav, .Samekh, .Lamed, .Het, .Tav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 79 ∧ verseTotal .Hebrew v0_108 = 7415 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:22 (Pym 51, 2287). -/
def v0_109 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Het, .Tet, .Alef],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Bet, .Vav],
    [.Alef, .Lamed, .He],
    [.Lamed, .He, .Alef, .Lamed, .Tav, .Vav],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 51 ∧ verseTotal .Hebrew v0_109 = 2287 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:23 (Pym 75, 8246). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Shin, .Pe, .Tet, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Lamed, .Tav, .Tav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Lamed, .He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Tav, .Vav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 75 ∧ verseTotal .Hebrew v0_110 = 8246 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:24 (Pym 72, 3969). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Nun, .Gimel, .PeFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Vav, .He, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Vav, .He, .Tav, .Het, .Nun, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 72 ∧ verseTotal .Hebrew v0_111 = 3969 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:25 (Pym 66, 6110). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 66 ∧ verseTotal .Hebrew v0_112 = 6110 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:26 (Pym 74, 4238). -/
def v0_113 : VerseOf .Hebrew := [
    [.Bet, .He, .Ayin, .Tsadi, .Resh],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Tet, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Mem, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Nun, .MemFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 74 ∧ verseTotal .Hebrew v0_113 = 4238 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:27 (Pym 93, 8049). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .He],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Mem, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 93 ∧ verseTotal .Hebrew v0_114 = 8049 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:28 (Pym 82, 3677). -/
def v0_115 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .Bet],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Dalet, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Resh, .Qof, .Vav, .NunFinal],
    [.Alef, .Resh, .Bet, .He],
    [.Vav, .Het, .Samekh, .Yod, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Ayin, .Resh, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Gimel, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Het, .Lamed, .He]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 82 ∧ verseTotal .Hebrew v0_115 = 3677 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:29 (Pym 75, 4769). -/
def v0_116 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Tav, .Pe, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Tav, .Het, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Nun, .Gimel, .Ayin, .Vav],
    [.Vav, .Mem, .Kaf, .Alef, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 75 ∧ verseTotal .Hebrew v0_116 = 4769 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:30 (Pym 82, 7500). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 82 ∧ verseTotal .Hebrew v0_117 = 7500 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:31 (Pym 60, 4092). -/
def v0_118 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Resh, .Alef, .Vav, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 60 ∧ verseTotal .Hebrew v0_118 = 4092 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:32 (Pym 92, 4473). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .Kaf, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Dalet, .KafFinal],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Vav, .Zayin, .Resh, .Vav, .Ayin, .KafFinal],
    [.He, .Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 92 ∧ verseTotal .Hebrew v0_119 = 4473 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:33 (Pym 119, 10228). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Kaf, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Nun, .Kaf, .Resh, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav, .KafFinal],
    [.Kaf, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Nun, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 119 ∧ verseTotal .Hebrew v0_120 = 10228 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:34 (Pym 82, 6498). -/
def v0_121 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav],
    [.Bet, .He],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .KafFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 82 ∧ verseTotal .Hebrew v0_121 = 6498 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:35 (Pym 37, 5212). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Nun, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .MemFinal]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 37 ∧ verseTotal .Hebrew v0_122 = 5212 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:36 (Pym 74, 4152). -/
def v0_123 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Het, .Tet, .Alef],
    [.Vav, .Alef, .Nun, .Pe, .Tav],
    [.Bet, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Vav, .Shin, .Bet, .Vav, .MemFinal],
    [.Shin, .Vav, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Alef, .Vav],
    [.Qof, .Resh, .Vav, .Bet, .He]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 74 ∧ verseTotal .Hebrew v0_123 = 4152 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:37 (Pym 69, 4595). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Vav, .He, .Tav, .Het, .Nun, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.He, .Ayin, .Vav, .Yod, .Nun, .Vav],
    [.Vav, .Resh, .Shin, .Ayin, .Nun, .Vav]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 69 ∧ verseTotal .Hebrew v0_124 = 4595 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:38 (Pym 95, 9082). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .KafFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 95 ∧ verseTotal .Hebrew v0_125 = 9082 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:39 (Pym 66, 7344). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Kaf, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 66 ∧ verseTotal .Hebrew v0_126 = 7344 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:40 (Pym 47, 3707). -/
def v0_127 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .He, .Yod, .Vav],
    [.Nun, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Pe, .Tav, .Het, .Vav, .Tav],
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Qof, .Shin, .Bet, .Vav, .Tav],
    [.Lamed, .Tav, .Pe, .Lamed, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 47 ∧ verseTotal .Hebrew v0_127 = 3707 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:41 (Pym 73, 3471). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav, .Het, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Zayin, .KafFinal],
    [.Kaf, .He, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Vav, .Het, .Samekh, .Yod, .Dalet, .Yod, .KafFinal],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Bet, .Tet, .Vav, .Bet]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 73 ∧ verseTotal .Hebrew v0_128 = 3471 := ⟨rfl, rfl⟩

/-- 2 Chronicles 6:42 (Pym 40, 1837). -/
def v0_129 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Bet],
    [.Pe, .Nun, .Yod],
    [.Mem, .Shin, .Yod, .Het, .Yod, .KafFinal],
    [.Zayin, .Kaf, .Resh, .He],
    [.Lamed, .Het, .Samekh, .Dalet, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 40 ∧ verseTotal .Hebrew v0_129 = 1837 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:1 (Pym 64, 3996). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Vav, .He, .Alef, .Shin],
    [.Yod, .Resh, .Dalet, .He],
    [.Mem, .He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .He, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 64 ∧ verseTotal .Hebrew v0_130 = 3996 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:2 (Pym 48, 1739). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 48 ∧ verseTotal .Hebrew v0_131 = 1739 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:3 (Pym 92, 5172). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.Bet, .Resh, .Dalet, .Tav],
    [.He, .Alef, .Shin],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Kaf, .Resh, .Ayin, .Vav],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Ayin, .Lamed],
    [.He, .Resh, .Tsadi, .Pe, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Vav, .He, .Vav, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 92 ∧ verseTotal .Hebrew v0_132 = 5172 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:4 (Pym 27, 552). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 27 ∧ verseTotal .Hebrew v0_133 = 552 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:5 (Pym 78, 4565). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.He, .Bet, .Qof, .Resh],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Het, .Nun, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 78 ∧ verseTotal .Hebrew v0_134 = 4565 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:6 (Pym 116, 5520). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .Tav, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Shin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Bet, .He, .Lamed, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Het, .Tsadi, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Gimel, .Dalet, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 116 ∧ verseTotal .Hebrew v0_135 = 5520 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:7 (Pym 112, 8993). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Tav, .Vav, .KafFinal],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet, .Yod],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Vav, .Lamed],
    [.Lamed, .He, .Kaf, .Yod, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet, .Yod, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 112 ∧ verseTotal .Hebrew v0_136 = 8993 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:8 (Pym 67, 4548). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Het, .Gimel],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Qof, .He, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 67 ∧ verseTotal .Hebrew v0_137 = 4548 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:9 (Pym 53, 4337). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Ayin, .Tsadi, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Het, .Nun, .Kaf, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Ayin, .Shin, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Gimel],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 53 ∧ verseTotal .Hebrew v0_138 = 4337 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:10 (Pym 90, 5689). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Het, .Yod, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet, .Yod],
    [.Lamed, .Bet],
    [.Ayin, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 90 ∧ verseTotal .Hebrew v0_139 = 5689 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:11 (Pym 67, 4981). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Bet, .Yod, .Tav, .Vav],
    [.He, .Tsadi, .Lamed, .Yod, .Het]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 67 ∧ verseTotal .Hebrew v0_140 = 4981 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:12 (Pym 61, 4500). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .KafFinal],
    [.Vav, .Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Zayin, .Bet, .Het]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 61 ∧ verseTotal .Hebrew v0_141 = 4500 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:13 (Pym 56, 2500). -/
def v0_142 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Ayin, .Tsadi, .Resh],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Tet, .Resh],
    [.Vav, .He, .NunFinal],
    [.Alef, .Tsadi, .Vav, .He],
    [.Ayin, .Lamed],
    [.Het, .Gimel, .Bet],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Shin, .Lamed, .Het],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Mem, .Yod]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 56 ∧ verseTotal .Hebrew v0_142 = 2500 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:14 (Pym 94, 6309). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Pe, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .He, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Samekh, .Lamed, .Het],
    [.Lamed, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Resh, .Pe, .Alef],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 94 ∧ verseTotal .Hebrew v0_143 = 6309 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:15 (Pym 39, 3570). -/
def v0_144 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Yod, .Vav],
    [.Pe, .Tav, .Het, .Vav, .Tav],
    [.Vav, .Alef, .Zayin, .Nun, .Yod],
    [.Qof, .Shin, .Bet, .Vav, .Tav],
    [.Lamed, .Tav, .Pe, .Lamed, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 39 ∧ verseTotal .Hebrew v0_144 = 3570 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:16 (Pym 62, 4832). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Vav, .He, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Shin, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 62 ∧ verseTotal .Hebrew v0_145 = 4832 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:17 (Pym 61, 5140). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .MemFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Vav, .Het, .Qof, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Shin, .Mem, .Vav, .Resh]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 61 ∧ verseTotal .Hebrew v0_146 = 5140 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:18 (Pym 61, 5025). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Yod, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 61 ∧ verseTotal .Hebrew v0_147 = 5025 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:19 (Pym 76, 7062). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Shin, .Vav, .Bet, .Vav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 76 ∧ verseTotal .Hebrew v0_148 = 7062 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:20 (Pym 84, 8000). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Alef, .Shin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .Nun, .Vav],
    [.Lamed, .Mem, .Shin, .Lamed],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Nun, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 84 ∧ verseTotal .Hebrew v0_149 = 8000 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:21 (Pym 65, 3884). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Bet, .Mem, .He],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 65 ∧ verseTotal .Hebrew v0_150 = 3884 := ⟨rfl, rfl⟩

/-- 2 Chronicles 7:22 (Pym 108, 6164). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 108 ∧ verseTotal .Hebrew v0_151 = 6164 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:1 (Pym 41, 3833). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 41 ∧ verseTotal .Hebrew v0_152 = 3833 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:2 (Pym 48, 4532). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 48 ∧ verseTotal .Hebrew v0_153 = 4532 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:3 (Pym 24, 1238). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Het, .Mem, .Tav],
    [.Tsadi, .Vav, .Bet, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 24 ∧ verseTotal .Hebrew v0_154 = 1238 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:4 (Pym 40, 3687). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Tav, .Dalet, .Mem, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Samekh, .Kaf, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Bet, .Het, .Mem, .Tav]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 40 ∧ verseTotal .Hebrew v0_155 = 3687 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:5 (Pym 59, 5066). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .Vav, .NunFinal],
    [.He, .Tav, .Het, .Tav, .Vav, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Het, .Vav, .Mem, .Vav, .Tav],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Yod, .Het]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 59 ∧ verseTotal .Hebrew v0_156 = 5066 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:6 (Pym 107, 9976). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Samekh, .Kaf, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Shin, .Qof],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Qof],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Shin, .Lamed, .Tav, .Vav]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 107 ∧ verseTotal .Hebrew v0_157 = 9976 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:7 (Pym 54, 3206). -/
def v0_158 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 54 ∧ verseTotal .Hebrew v0_158 = 3206 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:8 (Pym 63, 3961). -/
def v0_159 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Vav, .Tav, .Resh, .Vav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Mem, .Samekh],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 63 ∧ verseTotal .Hebrew v0_159 = 3961 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:9 (Pym 74, 5871). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Kaf, .Yod],
    [.He, .Mem, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Shin, .Resh, .Yod],
    [.Shin, .Lamed, .Yod, .Shin, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Yod],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 74 ∧ verseTotal .Hebrew v0_160 = 5871 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:10 (Pym 44, 3021). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Resh, .Yod],
    [.He, .Nun, .Tsadi, .Yod, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.He, .Resh, .Dalet, .Yod, .MemFinal],
    [.Bet, .Ayin, .MemFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 44 ∧ verseTotal .Hebrew v0_161 = 3021 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:11 (Pym 95, 6809). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Ayin, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 95 ∧ verseTotal .Hebrew v0_162 = 6809 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:12 (Pym 44, 2048). -/
def v0_163 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.He, .Ayin, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 44 ∧ verseTotal .Hebrew v0_163 = 2048 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:13 (Pym 87, 6967). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Kaf, .Mem, .Tsadi, .Vav, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Shin, .Bet, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Vav, .Ayin, .Dalet, .Vav, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.Bet, .Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Gimel],
    [.He, .Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 87 ∧ verseTotal .Hebrew v0_164 = 6967 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:14 (Pym 129, 8651). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Tav],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .Tav, .MemFinal],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Vav, .Lamed, .Shin, .Resh, .Tav],
    [.Nun, .Gimel, .Dalet],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Vav, .He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .MemFinal],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 129 ∧ verseTotal .Hebrew v0_165 = 8651 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:15 (Pym 41, 2280). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 41 ∧ verseTotal .Hebrew v0_166 = 2280 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:16 (Pym 49, 3419). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .NunFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Samekh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 49 ∧ verseTotal .Hebrew v0_167 = 3419 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:17 (Pym 42, 2662). -/
def v0_168 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.He, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Ayin, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 42 ∧ verseTotal .Hebrew v0_168 = 2662 := ⟨rfl, rfl⟩

/-- 2 Chronicles 8:18 (Pym 103, 4829). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Lamed, .Vav],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Vav, .Nun, .Yod, .Vav, .Tav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod],
    [.Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Vav, .Pe, .Yod, .Resh, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 103 ∧ verseTotal .Hebrew v0_169 = 4829 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:1 (Pym 126, 9494). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Shin, .Mem, .Ayin, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Lamed, .Nun, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Het, .Yod, .Dalet, .Vav, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Het, .Yod, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .He]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 126 ∧ verseTotal .Hebrew v0_170 = 9494 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:2 (Pym 45, 2542). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Ayin, .Lamed, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 45 ∧ verseTotal .Hebrew v0_171 = 2542 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:3 (Pym 32, 3625). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 32 ∧ verseTotal .Hebrew v0_172 = 3625 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:4 (Pym 89, 5327). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Kaf, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Vav],
    [.Vav, .Mem, .Vav, .Shin, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Mem, .Ayin, .Mem, .Dalet],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Lamed, .Bet, .Vav, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Shin, .Qof, .Yod, .Vav],
    [.Vav, .Mem, .Lamed, .Bet, .Vav, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Yod, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .He],
    [.Resh, .Vav, .Het]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 89 ∧ verseTotal .Hebrew v0_173 = 5327 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:5 (Pym 46, 3979). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .Tsadi, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 46 ∧ verseTotal .Hebrew v0_174 = 3979 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:6 (Pym 80, 6428). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Mem, .Nun, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav, .Yod],
    [.Vav, .Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Yod],
    [.Het, .Tsadi, .Yod],
    [.Mem, .Resh, .Bet, .Yod, .Tav],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal],
    [.Yod, .Samekh, .Pe, .Tav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Vav, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 80 ∧ verseTotal .Hebrew v0_175 = 6428 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:7 (Pym 50, 3719). -/
def v0_176 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .KafFinal],
    [.Vav, .Alef, .Shin, .Resh, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Lamed, .He],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 50 ∧ verseTotal .Hebrew v0_176 = 3719 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:8 (Pym 105, 6285). -/
def v0_177 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .KafFinal],
    [.Lamed, .Tav, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Alef, .He, .Bet, .Tav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 105 ∧ verseTotal .Hebrew v0_177 = 6285 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:9 (Pym 79, 5681). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet],
    [.Vav, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Bet, .Shin, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 79 ∧ verseTotal .Hebrew v0_178 = 5681 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:10 (Pym 60, 2434). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Zayin, .He, .Bet],
    [.Mem, .Alef, .Vav, .Pe, .Yod, .Resh],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Ayin, .Tsadi, .Yod],
    [.Alef, .Lamed, .Gimel, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 60 ∧ verseTotal .Hebrew v0_179 = 2434 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:11 (Pym 84, 5026). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Alef, .Lamed, .Gimel, .Vav, .Mem, .Yod, .MemFinal],
    [.Mem, .Samekh, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Resh, .Alef, .Vav],
    [.Kaf, .He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 84 ∧ verseTotal .Hebrew v0_180 = 5026 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:12 (Pym 76, 5402). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .He, .Pe, .KafFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Resh, .Tsadi, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 76 ∧ verseTotal .Hebrew v0_181 = 5402 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:13 (Pym 50, 4768). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Shin, .Qof, .Lamed],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Alef, .Het, .Tav],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Kaf, .Kaf, .Resh, .Yod],
    [.Zayin, .He, .Bet]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 50 ∧ verseTotal .Hebrew v0_182 = 4768 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:14 (Pym 63, 3436). -/
def v0_183 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Alef, .Nun, .Shin, .Yod],
    [.He, .Tav, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Het, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Pe, .Het, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 63 ∧ verseTotal .Hebrew v0_183 = 3436 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:15 (Pym 54, 3992). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Tsadi, .Nun, .He],
    [.Zayin, .He, .Bet],
    [.Shin, .Het, .Vav, .Tet],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Shin, .Het, .Vav, .Tet],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Nun, .He],
    [.He, .Alef, .Het, .Tav]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 54 ∧ verseTotal .Hebrew v0_184 = 3992 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:16 (Pym 66, 4819). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Mem, .Gimel, .Nun, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Shin, .Het, .Vav, .Tet],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Gimel, .NunFinal],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Resh],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 66 ∧ verseTotal .Hebrew v0_185 = 4819 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:17 (Pym 30, 1386). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Samekh, .Alef],
    [.Shin, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Tsadi, .Pe, .He, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 30 ∧ verseTotal .Hebrew v0_186 = 1386 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:18 (Pym 75, 5086). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Shin],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Vav, .Kaf, .Bet, .Shin],
    [.Bet, .Zayin, .He, .Bet],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Mem, .Alef, .Het, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Vav, .Tav],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Yod, .Dalet, .Vav, .Tav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 75 ∧ verseTotal .Hebrew v0_187 = 5086 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:19 (Pym 53, 4199). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Shin],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 53 ∧ verseTotal .Hebrew v0_188 = 4199 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:20 (Pym 70, 3419). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Shin, .Qof, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Resh],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Nun, .Het, .Shin, .Bet],
    [.Bet, .Yod, .Mem, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 70 ∧ verseTotal .Hebrew v0_189 = 3419 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:21 (Pym 90, 8432). -/
def v0_190 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.He, .Lamed, .Kaf, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Het, .Vav, .Resh, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Lamed, .Shin, .Lamed, .Vav, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef, .Nun, .He],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Nun, .Shin, .Alef, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Shin, .Nun, .He, .Bet, .Yod, .MemFinal],
    [.Vav, .Qof, .Vav, .Pe, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Kaf, .Yod, .Yod, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 90 ∧ verseTotal .Hebrew v0_190 = 8432 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:22 (Pym 33, 1688). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Shin, .Resh],
    [.Vav, .Het, .Kaf, .Mem, .He]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 33 ∧ verseTotal .Hebrew v0_191 = 1688 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:23 (Pym 53, 4307). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Lamed, .Bet, .Vav]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 53 ∧ verseTotal .Hebrew v0_192 = 4307 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:24 (Pym 66, 4333). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Nun, .Shin, .Qof],
    [.Vav, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Dalet, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 66 ∧ verseTotal .Hebrew v0_193 = 4333 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:25 (Pym 80, 5886). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Yod, .Het, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 80 ∧ verseTotal .Hebrew v0_194 = 5886 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:26 (Pym 47, 2686). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 47 ∧ verseTotal .Hebrew v0_195 = 2686 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:27 (Pym 56, 4668). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Kaf, .Shin, .Qof, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Pe, .Lamed, .He],
    [.Lamed, .Resh, .Bet]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 56 ∧ verseTotal .Hebrew v0_196 = 4668 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:28 (Pym 34, 2002). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Tsadi, .Yod, .Alef, .Yod, .MemFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 34 ∧ verseTotal .Hebrew v0_197 = 2002 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:29 (Pym 98, 5556). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Bet, .Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .He],
    [.He, .Shin, .Yod, .Lamed, .Vav, .Nun, .Yod],
    [.Vav, .Bet, .Het, .Zayin, .Vav, .Tav],
    [.Yod, .Ayin, .Dalet, .Yod],
    [.He, .Het, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 98 ∧ verseTotal .Hebrew v0_198 = 5556 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:30 (Pym 34, 2438). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 34 ∧ verseTotal .Hebrew v0_199 = 2438 := ⟨rfl, rfl⟩

/-- 2 Chronicles 9:31 (Pym 53, 3204). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 53 ∧ verseTotal .Hebrew v0_200 = 3204 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:1 (Pym 37, 2283). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Shin, .Kaf, .Mem, .He],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 37 ∧ verseTotal .Hebrew v0_201 = 2283 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:2 (Pym 61, 3717). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Het],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 61 ∧ verseTotal .Hebrew v0_202 = 3717 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:3 (Pym 48, 2507). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 48 ∧ verseTotal .Hebrew v0_203 = 2507 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:4 (Pym 60, 4077). -/
def v0_204 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Qof, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Nun, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Qof, .Lamed],
    [.Mem, .Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Qof, .Shin, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .Vav],
    [.He, .Kaf, .Bet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 60 ∧ verseTotal .Hebrew v0_204 = 4077 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:5 (Pym 35, 2085). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 35 ∧ verseTotal .Hebrew v0_205 = 2085 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:6 (Pym 82, 4620). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .He, .Yod, .Tav, .Vav],
    [.Het, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 82 ∧ verseTotal .Hebrew v0_206 = 4620 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:7 (Pym 74, 3331). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Lamed, .He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Resh, .Tsadi, .Yod, .Tav, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 74 ∧ verseTotal .Hebrew v0_207 = 3331 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:8 (Pym 58, 3928). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Tsadi, .He, .Vav],
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 58 ∧ verseTotal .Hebrew v0_208 = 3928 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:9 (Pym 73, 4747). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .Bet],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Qof, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 73 ∧ verseTotal .Hebrew v0_209 = 4747 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:10 (Pym 106, 6732). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Kaf, .Bet, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.He, .Qof, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Qof, .Tet, .Nun, .Yod],
    [.Ayin, .Bet, .He],
    [.Mem, .Mem, .Tav, .Nun, .Yod],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 106 ∧ verseTotal .Hebrew v0_210 = 6732 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:11 (Pym 63, 3055). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Bet, .Yod],
    [.He, .Ayin, .Mem, .Yod, .Samekh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Yod, .Samekh, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Vav, .Tet, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 63 ∧ verseTotal .Hebrew v0_211 = 3055 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:12 (Pym 62, 3717). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Shin, .Yod]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 62 ∧ verseTotal .Hebrew v0_212 = 3717 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:13 (Pym 37, 2359). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Qof, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 37 ∧ verseTotal .Hebrew v0_213 = 2359 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:14 (Pym 73, 3782). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Ayin, .Tsadi, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .Bet, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .Yod],
    [.Yod, .Samekh, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Vav, .Tet, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 73 ∧ verseTotal .Hebrew v0_214 = 3782 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:15 (Pym 84, 4100). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Nun, .Samekh, .Bet, .He],
    [.Mem, .Ayin, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Het, .Yod, .He, .Vav],
    [.He, .Shin, .Lamed, .Vav, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 84 ∧ verseTotal .Hebrew v0_215 = 4100 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:16 (Pym 112, 6077). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Lamed, .Nun, .Vav],
    [.Het, .Lamed, .Qof],
    [.Bet, .Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 112 ∧ verseTotal .Hebrew v0_216 = 6077 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:17 (Pym 39, 1869). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 39 ∧ verseTotal .Hebrew v0_217 = 1869 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:18 (Pym 87, 6004). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Samekh],
    [.Vav, .Yod, .Resh, .Gimel, .Mem, .Vav],
    [.Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.He, .Tav, .Alef, .Mem, .TsadiFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 87 ∧ verseTotal .Hebrew v0_218 = 6004 := ⟨rfl, rfl⟩

/-- 2 Chronicles 10:19 (Pym 28, 1603). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Ayin, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 28 ∧ verseTotal .Hebrew v0_219 = 1603 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:1 (Pym 92, 5402). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Resh, .Het, .Bet, .Ayin, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 92 ∧ verseTotal .Hebrew v0_220 = 5402 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:2 (Pym 32, 1398). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 32 ∧ verseTotal .Hebrew v0_221 = 1398 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:3 (Pym 50, 2228). -/
def v0_222 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 50 ∧ verseTotal .Hebrew v0_222 = 2228 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:4 (Pym 91, 5633). -/
def v0_223 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Tav, .Yod],
    [.Nun, .He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 91 ∧ verseTotal .Hebrew v0_223 = 5633 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:5 (Pym 35, 2012). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tsadi, .Vav, .Resh],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 35 ∧ verseTotal .Hebrew v0_224 = 2012 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:6 (Pym 26, 2478). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .Tet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Qof, .Vav, .Ayin]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 26 ∧ verseTotal .Hebrew v0_225 = 2478 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:7 (Pym 23, 2405). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Dalet, .Lamed, .MemFinal]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 23 ∧ verseTotal .Hebrew v0_226 = 2405 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:8 (Pym 18, 2266). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Gimel, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Yod, .PeFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 18 ∧ verseTotal .Hebrew v0_227 = 2266 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:9 (Pym 23, 2024). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Zayin, .Qof, .He]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 23 ∧ verseTotal .Hebrew v0_228 = 2024 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:10 (Pym 47, 3658). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 47 ∧ verseTotal .Hebrew v0_229 = 3658 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:11 (Pym 44, 3169). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Nun, .Gimel, .Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Vav, .Yod, .Yod, .NunFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 44 ∧ verseTotal .Hebrew v0_230 = 3169 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:12 (Pym 52, 2187). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Tsadi, .Nun, .Vav, .Tav],
    [.Vav, .Resh, .Mem, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .MemFinal],
    [.Lamed, .He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 52 ∧ verseTotal .Hebrew v0_231 = 2187 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:13 (Pym 42, 2127). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 42 ∧ verseTotal .Hebrew v0_232 = 2127 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:14 (Pym 72, 3138). -/
def v0_233 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Zayin, .Nun, .Yod, .Het, .MemFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 72 ∧ verseTotal .Hebrew v0_233 = 3138 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:15 (Pym 38, 2500). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Vav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Shin, .Ayin, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 38 ∧ verseTotal .Hebrew v0_234 = 2500 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:16 (Pym 80, 4912). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Zayin, .Bet, .Vav, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 80 ∧ verseTotal .Hebrew v0_235 = 4912 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:17 (Pym 74, 5219). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Vav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Kaf, .Yod],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Shin, .Lamed, .Mem, .He],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 74 ∧ verseTotal .Hebrew v0_236 = 5219 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:18 (Pym 52, 3335). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Het, .Lamed, .Tav],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .He, .Yod, .Lamed],
    [.Bet, .Tav],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 52 ∧ verseTotal .Hebrew v0_237 = 3335 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:19 (Pym 30, 2786). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Vav, .Shin],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Resh, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Zayin, .He, .MemFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 30 ∧ verseTotal .Hebrew v0_238 = 2786 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:20 (Pym 56, 5086). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .He],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Bet, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Yod, .Zayin, .Alef],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .Tav]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 56 ∧ verseTotal .Hebrew v0_239 = 5086 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:21 (Pym 98, 7747). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Bet, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Vav],
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Nun, .Shin, .Alef],
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 98 ∧ verseTotal .Hebrew v0_240 = 7747 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:22 (Pym 45, 1882). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .Kaf, .Vav]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 45 ∧ verseTotal .Hebrew v0_241 = 1882 := ⟨rfl, rfl⟩

/-- 2 Chronicles 11:23 (Pym 75, 4407). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 75 ∧ verseTotal .Hebrew v0_242 = 4407 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:1 (Pym 50, 3724). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Kaf, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Het, .Zayin, .Qof, .Tav, .Vav],
    [.Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 50 ∧ verseTotal .Hebrew v0_243 = 3724 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:2 (Pym 58, 3776). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Shin, .Yod, .Shin, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 58 ∧ verseTotal .Hebrew v0_244 = 3776 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:3 (Pym 69, 4474). -/
def v0_245 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Vav, .Bet, .Yod, .MemFinal],
    [.Samekh, .Kaf, .Yod, .Yod, .MemFinal],
    [.Vav, .Kaf, .Vav, .Shin, .Yod, .MemFinal]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 69 ∧ verseTotal .Hebrew v0_245 = 4474 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:4 (Pym 37, 2732). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Tsadi, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 37 ∧ verseTotal .Hebrew v0_246 = 2732 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:5 (Pym 103, 7423). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Yod, .Shin, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Zayin, .Bet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Yod, .Shin, .Qof]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 103 ∧ verseTotal .Hebrew v0_247 = 7423 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:6 (Pym 33, 1807). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin, .Vav],
    [.Shin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 33 ∧ verseTotal .Hebrew v0_248 = 1807 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:7 (Pym 93, 6705). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Alef, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Nun, .Ayin, .Vav],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Kaf, .Nun, .Ayin, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Het, .Yod, .Tav, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Lamed, .Pe, .Lamed, .Yod, .Tet, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tav, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Yod, .Shin, .Qof]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 93 ∧ verseTotal .Hebrew v0_249 = 6705 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:8 (Pym 43, 2567). -/
def v0_250 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav, .Yod],
    [.Vav, .Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 43 ∧ verseTotal .Hebrew v0_250 = 2567 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:9 (Pym 89, 7745). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Shin, .Yod, .Shin, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Lamed, .Qof, .Het],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Mem, .Gimel, .Nun, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 89 ∧ verseTotal .Hebrew v0_251 = 7745 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:10 (Pym 61, 5289). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .He, .MemFinal],
    [.Mem, .Gimel, .Nun, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .He, .Pe, .Qof, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 61 ∧ verseTotal .Hebrew v0_252 = 5289 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:11 (Pym 50, 2520). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Bet, .Vav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Vav],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Vav, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Alef],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 50 ∧ verseTotal .Hebrew v0_253 = 2520 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:12 (Pym 54, 2003). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Kaf, .Nun, .Ayin, .Vav],
    [.Shin, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav],
    [.Lamed, .Kaf, .Lamed, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 54 ∧ verseTotal .Hebrew v0_254 = 2003 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:13 (Pym 128, 9789). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Nun, .Ayin, .Mem, .He],
    [.He, .Ayin, .Mem, .Nun, .Yod, .Tav]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 128 ∧ verseTotal .Hebrew v0_255 = 9789 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:14 (Pym 29, 1812). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 29 ∧ verseTotal .Hebrew v0_256 = 1812 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:15 (Pym 91, 4941). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Ayin, .Dalet, .Vav],
    [.He, .Het, .Zayin, .He],
    [.Lamed, .He, .Tav, .Yod, .Het, .Shin],
    [.Vav, .Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 91 ∧ verseTotal .Hebrew v0_257 = 4941 := ⟨rfl, rfl⟩

/-- 2 Chronicles 12:16 (Pym 47, 2817). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 47 ∧ verseTotal .Hebrew v0_258 = 2817 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:1 (Pym 38, 2424). -/
def v0_259 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 38 ∧ verseTotal .Hebrew v0_259 = 2424 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:2 (Pym 70, 4037). -/
def v0_260 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Vav, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Bet, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.Gimel, .Bet, .Ayin, .He],
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 70 ∧ verseTotal .Hebrew v0_260 = 4037 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:3 (Pym 93, 5180). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Resh],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Het, .Yod, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Resh, .KafFinal],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Shin, .Mem, .Vav, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 93 ∧ verseTotal .Hebrew v0_261 = 5180 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:4 (Pym 54, 3620). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .He, .Resh],
    [.Tsadi, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 54 ∧ verseTotal .Hebrew v0_262 = 3620 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:5 (Pym 65, 3609). -/
def v0_263 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Mem, .Lamed, .Het]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 65 ∧ verseTotal .Hebrew v0_263 = 3609 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:6 (Pym 39, 1549). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Ayin, .Bet, .Dalet],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Mem, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 39 ∧ verseTotal .Hebrew v0_264 = 1549 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:7 (Pym 79, 4383). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Qof, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Tav, .Alef, .Mem, .Tsadi, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.He, .Yod, .He],
    [.Nun, .Ayin, .Resh],
    [.Vav, .Resh, .KafFinal],
    [.Lamed, .Bet, .Bet],
    [.Vav, .Lamed, .Alef],
    [.He, .Tav, .Het, .Zayin, .Qof],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 79 ∧ verseTotal .Hebrew v0_265 = 4383 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:8 (Pym 83, 5048). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Tav, .Het, .Zayin, .Qof],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Mem, .Vav, .NunFinal],
    [.Resh, .Bet],
    [.Vav, .Ayin, .Mem, .Kaf, .MemFinal],
    [.Ayin, .Gimel, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 83 ∧ verseTotal .Hebrew v0_266 = 5048 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:9 (Pym 100, 5187). -/
def v0_267 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Dalet, .Het, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .He, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Mem, .Lamed, .Alef],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Vav, .Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 100 ∧ verseTotal .Hebrew v0_267 = 5187 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:10 (Pym 61, 2511). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Nun, .He, .Vav],
    [.Vav, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 61 ∧ verseTotal .Hebrew v0_268 = 2511 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:11 (Pym 132, 10385). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Bet, .Ayin, .Resh, .Bet],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Qof, .Tet, .Resh, .Tav],
    [.Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.He, .Tet, .He, .Vav, .Resh],
    [.Vav, .Mem, .Nun, .Vav, .Resh, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Nun, .Resh, .Tav, .Yod, .He],
    [.Lamed, .Bet, .Ayin, .Resh],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 132 ∧ verseTotal .Hebrew v0_269 = 10385 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:12 (Pym 88, 5272). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He, .Nun, .Yod, .Vav],
    [.Vav, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Lamed, .He, .Resh, .Yod, .Ayin],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Lamed, .Yod, .Het, .Vav]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 88 ∧ verseTotal .Hebrew v0_270 = 5272 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:13 (Pym 54, 2182). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.He, .Samekh, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Alef, .Resh, .Bet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .He, .Mem, .Alef, .Resh, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 54 ∧ verseTotal .Hebrew v0_271 = 2182 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:14 (Pym 64, 2600). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Het, .Tsadi, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 64 ∧ verseTotal .Hebrew v0_272 = 2600 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:15 (Pym 70, 3076). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Yod, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Resh, .Yod, .Ayin],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Gimel, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 70 ∧ verseTotal .Hebrew v0_273 = 3076 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:16 (Pym 37, 1599). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Vav, .Samekh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 37 ∧ verseTotal .Hebrew v0_274 = 1599 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:17 (Pym 54, 2765). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Bet, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Kaf, .He],
    [.Resh, .Bet, .He],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 54 ∧ verseTotal .Hebrew v0_275 = 2765 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:18 (Pym 59, 2645). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Tsadi, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Ayin, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 59 ∧ verseTotal .Hebrew v0_276 = 2645 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:19 (Pym 77, 6047). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 77 ∧ verseTotal .Hebrew v0_277 = 6047 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:20 (Pym 39, 1505). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tsadi, .Resh],
    [.Kaf, .Het],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Vav, .Yod, .Gimel, .Pe, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 39 ∧ verseTotal .Hebrew v0_278 = 1505 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:21 (Pym 59, 4979). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Alef],
    [.Lamed, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 59 ∧ verseTotal .Hebrew v0_279 = 4979 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:22 (Pym 43, 2496). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Resh, .Shin],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Dalet, .Vav]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 43 ∧ verseTotal .Hebrew v0_280 = 2496 := ⟨rfl, rfl⟩

/-- 2 Chronicles 13:23 (Pym 69, 4720). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Bet, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Shin, .Qof, .Tet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 69 ∧ verseTotal .Hebrew v0_281 = 4720 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:1 (Pym 30, 1211). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Samekh, .Alef],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 30 ∧ verseTotal .Hebrew v0_282 = 1211 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:2 (Pym 48, 4386). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.He, .Nun, .Kaf, .Resh],
    [.Vav, .He, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Gimel, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 48 ∧ verseTotal .Hebrew v0_283 = 4386 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:3 (Pym 50, 3374). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Vav, .He, .Mem, .Tsadi, .Vav, .He]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 50 ∧ verseTotal .Hebrew v0_284 = 3374 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:4 (Pym 47, 3221). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Qof, .Tet],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 47 ∧ verseTotal .Hebrew v0_285 = 3221 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:5 (Pym 61, 2375). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh, .He],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Tet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 61 ∧ verseTotal .Hebrew v0_286 = 2375 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:6 (Pym 116, 5106). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Nun, .Samekh, .Bet],
    [.Het, .Vav, .Mem, .He],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .MemFinal],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Dalet, .Resh, .Shin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Dalet, .Resh, .Shin, .Nun, .Vav],
    [.Vav, .Yod, .Nun, .Het],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Lamed, .Yod, .Het, .Vav]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 116 ∧ verseTotal .Hebrew v0_287 = 5106 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:7 (Pym 87, 5280). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Het, .Yod, .Lamed],
    [.Nun, .Shin, .Alef],
    [.Tsadi, .Nun, .He],
    [.Vav, .Resh, .Mem, .Het],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Dalet, .Resh, .Kaf, .Yod],
    [.Qof, .Shin, .Tav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 87 ∧ verseTotal .Hebrew v0_288 = 5280 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:8 (Pym 53, 3460). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .Resh, .Het],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Bet, .Het, .Yod, .Lamed],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Mem, .Resh, .Shin, .He]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 53 ∧ verseTotal .Hebrew v0_289 = 3460 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:9 (Pym 36, 1946). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Samekh, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Tsadi, .Pe, .Tav, .He],
    [.Lamed, .Mem, .Resh, .Shin, .He]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 36 ∧ verseTotal .Hebrew v0_290 = 1946 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:10 (Pym 121, 4827). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Zayin, .Vav, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.Resh, .Bet],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Kaf, .Het],
    [.Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Nun, .Shin, .Ayin, .Nun, .Vav],
    [.Vav, .Bet, .Shin, .Mem, .KafFinal],
    [.Bet, .Alef, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Tsadi, .Resh],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Nun, .Vav, .Shin]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 121 ∧ verseTotal .Hebrew v0_291 = 4827 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:11 (Pym 44, 1858). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Vav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.He, .Kaf, .Vav, .Shin, .Yod, .MemFinal]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 44 ∧ verseTotal .Hebrew v0_292 = 1858 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:12 (Pym 86, 4427). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .MemFinal],
    [.Alef, .Samekh, .Alef],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Gimel, .Resh, .Resh],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .Kaf, .Vav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Het, .Yod, .He],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Het, .Nun, .He, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Shin, .Lamed, .Lamed],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 86 ∧ verseTotal .Hebrew v0_293 = 4427 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:13 (Pym 68, 3549). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Gimel, .Resh, .Resh],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Pe, .Het, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Zayin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Zayin, .He],
    [.Resh, .Bet, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 68 ∧ verseTotal .Hebrew v0_294 = 3549 := ⟨rfl, rfl⟩

/-- 2 Chronicles 14:14 (Pym 42, 2057). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .He, .Lamed, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.He, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 42 ∧ verseTotal .Hebrew v0_295 = 2057 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:1 (Pym 29, 1276). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Vav, .Dalet, .Dalet],
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 29 ∧ verseTotal .Hebrew v0_296 = 1276 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:2 (Pym 92, 4489). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Bet, .He, .Yod, .Vav, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Dalet, .Resh, .Shin, .He, .Vav],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Ayin, .Zayin, .Bet, .He, .Vav],
    [.Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 92 ∧ verseTotal .Hebrew v0_297 = 4489 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:3 (Pym 44, 2548). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Mem, .Tav],
    [.Vav, .Lamed, .Lamed, .Alef],
    [.Kaf, .He, .NunFinal],
    [.Mem, .Vav, .Resh, .He],
    [.Vav, .Lamed, .Lamed, .Alef],
    [.Tav, .Vav, .Resh, .He]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 44 ∧ verseTotal .Hebrew v0_298 = 2548 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:4 (Pym 39, 2010). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 39 ∧ verseTotal .Hebrew v0_299 = 2010 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:5 (Pym 51, 3500). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .Lamed, .Bet, .Alef],
    [.Kaf, .Yod],
    [.Mem, .He, .Vav, .Mem, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 51 ∧ verseTotal .Hebrew v0_300 = 3500 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:6 (Pym 37, 2028). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Tav, .Vav],
    [.Gimel, .Vav, .Yod],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Mem, .Mem, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Tsadi, .Resh, .He]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 37 ∧ verseTotal .Hebrew v0_301 = 2028 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:7 (Pym 34, 2515). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Het, .Zayin, .Qof, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Resh, .Pe, .Vav],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Pe, .Ayin, .Lamed, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 34 ∧ verseTotal .Hebrew v0_302 = 2515 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:8 (Pym 119, 6087). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Samekh, .Alef],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .He, .Nun, .Bet, .Vav, .Alef, .He],
    [.Ayin, .Dalet, .Dalet],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .Tav, .Het, .Zayin, .Qof],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.He, .Shin, .Qof, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Kaf, .Dalet],
    [.Mem, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 119 ∧ verseTotal .Hebrew v0_303 = 6087 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:9 (Pym 86, 4542). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .He, .Gimel, .Resh, .Yod, .MemFinal],
    [.Ayin, .Mem, .He, .MemFinal],
    [.Mem, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Vav, .Mem, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Resh, .Bet],
    [.Bet, .Resh, .Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 86 ∧ verseTotal .Hebrew v0_304 = 4542 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:10 (Pym 42, 4060). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Shin, .Nun, .Tav],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Samekh, .Alef]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 42 ∧ verseTotal .Hebrew v0_305 = 4060 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:11 (Pym 53, 2850). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Lamed],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Bet, .Qof, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 53 ∧ verseTotal .Hebrew v0_306 = 2850 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:12 (Pym 47, 2770). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 47 ∧ verseTotal .Hebrew v0_307 = 2770 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:13 (Pym 54, 3370). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Resh, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Vav, .Mem, .Tav],
    [.Lamed, .Mem, .NunFinal],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 54 ∧ verseTotal .Hebrew v0_308 = 3370 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:14 (Pym 42, 3122). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 42 ∧ verseTotal .Hebrew v0_309 = 3122 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:15 (Pym 73, 2890). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.He, .Shin, .Bet, .Vav, .Ayin, .He],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Nun, .Shin, .Bet, .Ayin, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Resh, .Tsadi, .Vav, .Nun, .MemFinal],
    [.Bet, .Qof, .Shin, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Nun, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 73 ∧ verseTotal .Hebrew v0_310 = 2890 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:16 (Pym 78, 6284). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Alef, .MemFinal],
    [.Alef, .Samekh, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Samekh, .Yod, .Resh, .He],
    [.Mem, .Gimel, .Bet, .Yod, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Lamed, .Alef, .Shin, .Resh, .He],
    [.Mem, .Pe, .Lamed, .Tsadi, .Tav],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Tav],
    [.Mem, .Pe, .Lamed, .Tsadi, .Tav, .He],
    [.Vav, .Yod, .Dalet, .Qof],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Bet, .Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 78 ∧ verseTotal .Hebrew v0_311 = 6284 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:17 (Pym 37, 2239). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Qof],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Samekh, .Alef],
    [.He, .Yod, .He],
    [.Shin, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 37 ∧ verseTotal .Hebrew v0_312 = 2239 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:18 (Pym 41, 2068). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Yod, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 41 ∧ verseTotal .Hebrew v0_313 = 2068 := ⟨rfl, rfl⟩

/-- 2 Chronicles 15:19 (Pym 35, 3026). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Samekh, .Alef]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 35 ∧ verseTotal .Hebrew v0_314 = 3026 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:1 (Pym 79, 6184). -/
def v0_315 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Samekh, .Alef],
    [.Ayin, .Lamed, .He],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Mem, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Tav, .Tav],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .Bet, .Alef],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 79 ∧ verseTotal .Hebrew v0_315 = 6184 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:2 (Pym 68, 4058). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Samekh, .Alef],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Mem, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Dalet, .Resh, .Mem, .Shin, .Qof],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 68 ∧ verseTotal .Hebrew v0_316 = 4058 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:3 (Pym 78, 4635). -/
def v0_317 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Lamed, .KafFinal],
    [.He, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Yod]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 78 ∧ verseTotal .Hebrew v0_317 = 4635 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:4 (Pym 93, 6889). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Samekh, .Kaf, .Nun, .Vav, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 93 ∧ verseTotal .Hebrew v0_318 = 6889 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:5 (Pym 41, 3657). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Yod, .Het, .Dalet, .Lamed],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 41 ∧ verseTotal .Hebrew v0_319 = 3657 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:6 (Pym 72, 4550). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Samekh, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Ayin],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 72 ∧ verseTotal .Hebrew v0_320 = 4550 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:7 (Pym 94, 4077). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Alef],
    [.Het, .Nun, .Nun, .Yod],
    [.He, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .He, .Shin, .Ayin, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Ayin, .Nun, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Nun, .Mem, .Lamed, .Tet],
    [.Het, .Yod, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 94 ∧ verseTotal .Hebrew v0_321 = 4077 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:8 (Pym 66, 3207). -/
def v0_322 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Kaf, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Het, .Yod, .Lamed],
    [.Lamed, .Resh, .Bet],
    [.Lamed, .Resh, .Kaf, .Bet],
    [.Vav, .Lamed, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Bet, .He, .Shin, .Ayin, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 66 ∧ verseTotal .Hebrew v0_322 = 3207 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:9 (Pym 70, 5042). -/
def v0_323 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Mem, .Shin, .Tet, .Tet, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .He, .Tav, .Het, .Zayin, .Qof],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Nun, .Samekh, .Kaf, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Tav, .He],
    [.Yod, .Shin],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 70 ∧ verseTotal .Hebrew v0_323 = 5042 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:10 (Pym 63, 3878). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Ayin, .Samekh],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Lamed],
    [.He, .Resh, .Alef, .He],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Zayin, .Ayin, .PeFinal],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Resh, .Tsadi, .TsadiFinal],
    [.Alef, .Samekh, .Alef],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 63 ∧ verseTotal .Hebrew v0_324 = 3878 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:11 (Pym 60, 3047). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Samekh, .Alef],
    [.He, .Resh, .Alef, .Shin, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 60 ∧ verseTotal .Hebrew v0_325 = 3047 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:12 (Pym 73, 4847). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Alef],
    [.Alef, .Samekh, .Alef],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Het, .Lamed, .Yod, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Het, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 73 ∧ verseTotal .Hebrew v0_326 = 4847 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:13 (Pym 38, 3001). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Samekh, .Alef],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Shin, .Nun, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 38 ∧ verseTotal .Hebrew v0_327 = 3001 := ⟨rfl, rfl⟩

/-- 2 Chronicles 16:14 (Pym 98, 6900). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Qof, .Bet, .Resh, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .He],
    [.Lamed, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Bet, .He, .Vav],
    [.Bet, .Mem, .Shin, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .Nun, .Yod, .MemFinal],
    [.Mem, .Resh, .Qof, .Het, .Yod, .MemFinal],
    [.Bet, .Mem, .Resh, .Qof, .Het, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Pe, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Alef, .Dalet]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 98 ∧ verseTotal .Hebrew v0_328 = 6900 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:1 (Pym 32, 2570). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 32 ∧ verseTotal .Hebrew v0_329 = 2570 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:2 (Pym 66, 3825). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Het, .Yod, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Nun, .Tsadi, .Yod, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Kaf, .Dalet],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 66 ∧ verseTotal .Hebrew v0_330 = 3825 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:3 (Pym 53, 2270). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Resh, .Shin],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 53 ∧ verseTotal .Hebrew v0_331 = 2270 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:4 (Pym 38, 2257). -/
def v0_332 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Dalet, .Resh, .Shin],
    [.Vav, .Bet, .Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 38 ∧ verseTotal .Hebrew v0_332 = 2257 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:5 (Pym 60, 2677). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Lamed, .Resh, .Bet]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 60 ∧ verseTotal .Hebrew v0_333 = 2677 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:6 (Pym 47, 2574). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Bet, .He],
    [.Lamed, .Bet, .Vav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.He, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 47 ∧ verseTotal .Hebrew v0_334 = 2574 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:7 (Pym 70, 4049). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Shin, .Resh, .Yod, .Vav],
    [.Lamed, .Bet, .NunFinal],
    [.Het, .Yod, .Lamed],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Yod, .He],
    [.Vav, .Lamed, .Zayin, .Kaf, .Resh, .Yod, .He],
    [.Vav, .Lamed, .Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Vav, .Lamed, .Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Lamed, .Lamed, .Mem, .Dalet],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 70 ∧ verseTotal .Hebrew v0_335 = 4049 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:8 (Pym 103, 4516). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.Vav, .Nun, .Tav, .Nun, .Yod, .He, .Vav],
    [.Vav, .Zayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Shin, .He, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Tet, .Vav, .Bet, .Yod, .He, .Vav],
    [.Vav, .Tet, .Vav, .Bet],
    [.Alef, .Dalet, .Vav, .Nun, .Yod, .He],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Yod, .He, .Vav, .Resh, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 103 ∧ verseTotal .Hebrew v0_336 = 4516 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:9 (Pym 53, 2315). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Bet, .Ayin, .MemFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 53 ∧ verseTotal .Hebrew v0_337 = 2315 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:10 (Pym 57, 3239). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Pe, .Het, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 57 ∧ verseTotal .Hebrew v0_338 = 3239 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:11 (Pym 99, 7143). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Shin, .Alef],
    [.Gimel, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Tav, .Yod, .Shin, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 99 ∧ verseTotal .Hebrew v0_339 = 7143 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:12 (Pym 51, 2428). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Resh, .Nun, .Yod, .Vav, .Tav],
    [.Vav, .Ayin, .Resh, .Yod],
    [.Mem, .Samekh, .Kaf, .Nun, .Vav, .Tav]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 51 ∧ verseTotal .Hebrew v0_340 = 2428 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:13 (Pym 48, 2024). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Resh, .Bet, .He],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 48 ∧ verseTotal .Hebrew v0_341 = 2024 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:14 (Pym 63, 4516). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Nun, .He],
    [.He, .Shin, .Resh],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 63 ∧ verseTotal .Hebrew v0_342 = 4516 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:15 (Pym 34, 1936). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.He, .Shin, .Resh],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 34 ∧ verseTotal .Hebrew v0_343 = 1936 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:16 (Pym 47, 2140). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Mem, .Samekh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.He, .Mem, .Tav, .Nun, .Dalet, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 47 ∧ verseTotal .Hebrew v0_344 = 2140 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:17 (Pym 43, 2705). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Alef, .Lamed, .Yod, .Dalet, .Ayin],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Nun, .Shin, .Qof, .Yod],
    [.Qof, .Shin, .Tav],
    [.Vav, .Mem, .Gimel, .NunFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 43 ∧ verseTotal .Hebrew v0_345 = 2705 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:18 (Pym 37, 1128). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Yod, .He, .Vav, .Zayin, .Bet, .Dalet],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Lamed, .Vav, .Tsadi, .Yod],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 37 ∧ verseTotal .Hebrew v0_346 = 1128 := ⟨rfl, rfl⟩

/-- 2 Chronicles 17:19 (Pym 47, 3400). -/
def v0_347 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Mem, .Bet, .Tsadi, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 47 ∧ verseTotal .Hebrew v0_347 = 3400 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:1 (Pym 33, 2227). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Yod, .Tav, .Het, .Tav, .NunFinal],
    [.Lamed, .Alef, .Het, .Alef, .Bet]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 33 ∧ verseTotal .Hebrew v0_348 = 2227 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:2 (Pym 76, 4851). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Lamed, .Qof, .TsadiFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Lamed, .Vav],
    [.Alef, .Het, .Alef, .Bet],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Lamed, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Samekh, .Yod, .Tav, .He, .Vav],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Resh, .Mem, .Vav, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 76 ∧ verseTotal .Hebrew v0_349 = 4851 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:3 (Pym 81, 3825). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Tav, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Vav, .Kaf, .Ayin, .Mem, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 81 ∧ verseTotal .Hebrew v0_350 = 3825 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:4 (Pym 39, 2593). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Resh, .Shin],
    [.Nun, .Alef],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 39 ∧ verseTotal .Hebrew v0_351 = 2593 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:5 (Pym 92, 4868). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.He, .Nun, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Dalet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 92 ∧ verseTotal .Hebrew v0_352 = 4868 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:6 (Pym 39, 2029). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Alef, .Yod, .NunFinal],
    [.Pe, .He],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Nun, .Dalet, .Resh, .Shin, .He],
    [.Mem, .Alef, .Tav, .Vav]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 39 ∧ verseTotal .Hebrew v0_353 = 2029 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:7 (Pym 126, 6589). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Tav, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Shin, .Nun, .Alef, .Tav, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Mem, .Tav, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav],
    [.Lamed, .Resh, .Ayin, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .NunFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 126 ∧ verseTotal .Hebrew v0_354 = 6589 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:8 (Pym 41, 2038). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He, .Resh],
    [.Mem, .Yod, .Kaf, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Mem, .Lamed, .Alef]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 41 ∧ verseTotal .Hebrew v0_355 = 2038 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:9 (Pym 94, 5729). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Lamed, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Mem, .Tav, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 94 ∧ verseTotal .Hebrew v0_356 = 5729 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:10 (Pym 61, 3743). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Kaf, .Nun, .Ayin, .Nun, .He],
    [.Qof, .Resh, .Nun, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Lamed, .He],
    [.Tav, .Nun, .Gimel, .Het],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 61 ∧ verseTotal .Hebrew v0_357 = 3743 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:11 (Pym 50, 2242). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .He],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Tsadi, .Lamed, .Het],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 50 ∧ verseTotal .Hebrew v0_358 = 2242 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:12 (Pym 86, 3314). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Pe, .He],
    [.Alef, .Het, .Dalet],
    [.Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Alef],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 86 ∧ verseTotal .Hebrew v0_359 = 3314 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:13 (Pym 39, 2235). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .Dalet, .Bet, .Resh]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 39 ∧ verseTotal .Hebrew v0_360 = 2235 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:14 (Pym 78, 2855). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Yod, .Kaf, .He],
    [.He, .Nun, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Dalet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het, .Vav],
    [.Vav, .Yod, .Nun, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 78 ∧ verseTotal .Hebrew v0_361 = 2855 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:15 (Pym 56, 3569). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Mem, .He],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Mem, .Shin, .Bet, .Yod, .Ayin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Resh, .Qof],
    [.Alef, .Mem, .Tav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 56 ∧ verseTotal .Hebrew v0_362 = 3569 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:16 (Pym 86, 5535). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Pe, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .NunFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 86 ∧ verseTotal .Hebrew v0_363 = 5535 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:17 (Pym 53, 3069). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Resh, .Ayin]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 53 ∧ verseTotal .Hebrew v0_364 = 3069 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:18 (Pym 69, 3865). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Shin, .Mem, .Alef, .Lamed, .Vav]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 69 ∧ verseTotal .Hebrew v0_365 = 3865 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:19 (Pym 68, 3728). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod],
    [.Yod, .Pe, .Tav, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Bet, .Resh, .Mem, .Vav, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Kaf, .He],
    [.Vav, .Zayin, .He],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Kaf, .He]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 68 ∧ verseTotal .Hebrew v0_366 = 3728 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:20 (Pym 50, 1884). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Alef, .Pe, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Mem, .He]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 50 ∧ verseTotal .Hebrew v0_367 = 1884 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:21 (Pym 56, 4044). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tsadi, .Alef],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Resh, .Vav, .Het],
    [.Shin, .Qof, .Resh],
    [.Bet, .Pe, .Yod],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tav, .Pe, .Tav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Tsadi, .Alef],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 56 ∧ verseTotal .Hebrew v0_368 = 4044 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:22 (Pym 47, 2745). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Vav, .Het],
    [.Shin, .Qof, .Resh],
    [.Bet, .Pe, .Yod],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 47 ∧ verseTotal .Hebrew v0_369 = 2745 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:23 (Pym 68, 3591). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Kaf, .Nun, .Ayin, .Nun, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Bet, .Resh],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 68 ∧ verseTotal .Hebrew v0_370 = 3591 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:24 (Pym 44, 2086). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.He, .Nun, .KafFinal],
    [.Resh, .Alef, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Vav, .Alef],
    [.Het, .Dalet, .Resh],
    [.Bet, .Het, .Dalet, .Resh],
    [.Lamed, .He, .Het, .Bet, .Alef]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 44 ∧ verseTotal .Hebrew v0_371 = 2086 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:25 (Pym 56, 3242). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Vav, .He, .Shin, .Yod, .Bet, .He, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Shin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 56 ∧ verseTotal .Hebrew v0_372 = 3242 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:26 (Pym 59, 3157). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Yod, .Mem, .Vav],
    [.Zayin, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Kaf, .Lamed, .Alef],
    [.Vav, .He, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Het, .TsadiFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Bet, .Yod],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 59 ∧ verseTotal .Hebrew v0_373 = 3157 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:27 (Pym 52, 2981). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Bet],
    [.Tav, .Shin, .Vav, .Bet],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 52 ∧ verseTotal .Hebrew v0_374 = 2981 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:28 (Pym 36, 2061). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 36 ∧ verseTotal .Hebrew v0_375 = 2061 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:29 (Pym 73, 4630). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Tav, .Het, .Pe, .Shin],
    [.Vav, .Bet, .Vav, .Alef],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Bet, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Vav, .Yod, .Tav, .Het, .Pe, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 73 ∧ verseTotal .Hebrew v0_376 = 4630 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:30 (Pym 66, 5058). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Qof, .Tet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 66 ∧ verseTotal .Hebrew v0_377 = 5058 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:31 (Pym 92, 5131). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .He, .Mem, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .Vav],
    [.Vav, .Yod, .Samekh, .Yod, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 92 ∧ verseTotal .Hebrew v0_378 = 5131 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:32 (Pym 42, 2696). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 42 ∧ verseTotal .Hebrew v0_379 = 2696 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:33 (Pym 85, 5796). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Shin, .KafFinal],
    [.Bet, .Qof, .Shin, .Tav],
    [.Lamed, .Tav, .Mem, .Vav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Dalet, .Bet, .Qof, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Shin, .Resh, .Yod, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Resh, .Kaf, .Bet],
    [.He, .Pe, .KafFinal],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .Yod],
    [.He, .Het, .Lamed, .Yod, .Tav, .Yod]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 85 ∧ verseTotal .Hebrew v0_380 = 5796 := ⟨rfl, rfl⟩

/-- 2 Chronicles 18:34 (Pym 67, 4079). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .He],
    [.Mem, .Ayin, .Mem, .Yod, .Dalet],
    [.Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Nun, .Kaf, .Het],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Mem, .Tav],
    [.Lamed, .Ayin, .Tav],
    [.Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 67 ∧ verseTotal .Hebrew v0_381 = 4079 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:1 (Pym 36, 2291). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 36 ∧ verseTotal .Hebrew v0_382 = 2291 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:2 (Pym 85, 4089). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Nun, .Yod],
    [.He, .Het, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Lamed, .Resh, .Shin, .Ayin],
    [.Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Lamed, .Shin, .Nun, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Alef, .He, .Bet],
    [.Vav, .Bet, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Qof, .Tsadi, .PeFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 85 ∧ verseTotal .Hebrew v0_383 = 4089 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:3 (Pym 60, 3849). -/
def v0_384 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Resh, .Tav],
    [.He, .Alef, .Shin, .Resh, .Vav, .Tav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 60 ∧ verseTotal .Hebrew v0_384 = 3849 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:4 (Pym 67, 4013). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Ayin, .MemFinal],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 67 ∧ verseTotal .Hebrew v0_385 = 4013 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:5 (Pym 39, 2523). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 39 ∧ verseTotal .Hebrew v0_386 = 2523 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:6 (Pym 58, 3675). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Resh, .Alef, .Vav],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Tav, .Shin, .Pe, .Tet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Mem, .Kaf, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 58 ∧ verseTotal .Hebrew v0_387 = 3675 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:7 (Pym 63, 3155). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Yod],
    [.Pe, .Het, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Mem, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Het],
    [.Shin, .Het, .Dalet]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 63 ∧ verseTotal .Hebrew v0_388 = 3155 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:8 (Pym 77, 4678). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Ayin, .Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Resh, .Yod, .Bet],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 77 ∧ verseTotal .Hebrew v0_389 = 4678 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:9 (Pym 43, 2544). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Bet, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.Vav, .Bet, .Lamed, .Bet, .Bet],
    [.Shin, .Lamed, .MemFinal]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 43 ∧ verseTotal .Hebrew v0_390 = 2544 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:10 (Pym 127, 7338). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Resh, .Yod, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Dalet, .MemFinal],
    [.Lamed, .Dalet, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Tav, .Vav, .Resh, .He],
    [.Lamed, .Mem, .Tsadi, .Vav, .He],
    [.Lamed, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .He, .Zayin, .He, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Shin, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Kaf, .He],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Shin, .Mem, .Vav]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 127 ∧ verseTotal .Hebrew v0_391 = 7338 := ⟨rfl, rfl⟩

/-- 2 Chronicles 19:11 (Pym 110, 4437). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Mem, .Resh, .Yod, .He, .Vav],
    [.Kaf, .He, .NunFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Zayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.He, .Nun, .Gimel, .Yod, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Het, .Zayin, .Qof, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.He, .Tet, .Vav, .Bet]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 110 ∧ verseTotal .Hebrew v0_392 = 4437 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:1 (Pym 55, 1759). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Mem, .He, .Ayin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 55 ∧ verseTotal .Hebrew v0_393 = 1759 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:2 (Pym 67, 3034). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Mem, .Vav, .NunFinal],
    [.Resh, .Bet],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .MemFinal],
    [.Vav, .He, .Nun, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Vav, .NunFinal],
    [.Tav, .Mem, .Resh],
    [.He, .Yod, .Alef],
    [.Ayin, .Yod, .NunFinal],
    [.Gimel, .Dalet, .Yod]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 67 ∧ verseTotal .Hebrew v0_394 = 3034 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:3 (Pym 47, 2869). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Tsadi, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 47 ∧ verseTotal .Hebrew v0_395 = 2869 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:4 (Pym 46, 2053). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 46 ∧ verseTotal .Hebrew v0_396 = 2053 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:5 (Pym 48, 2534). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Dalet, .Shin, .He]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 48 ∧ verseTotal .Hebrew v0_397 = 2534 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:6 (Pym 86, 4196). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.He, .Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet, .KafFinal],
    [.Kaf, .Het],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .He, .Tav, .Yod, .Tsadi, .Bet]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 86 ∧ verseTotal .Hebrew v0_398 = 4196 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:7 (Pym 67, 5388). -/
def v0_399 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Vav, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Tav, .Nun, .He],
    [.Lamed, .Zayin, .Resh, .Ayin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .He, .Bet, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 67 ∧ verseTotal .Hebrew v0_399 = 5388 := ⟨rfl, rfl⟩
