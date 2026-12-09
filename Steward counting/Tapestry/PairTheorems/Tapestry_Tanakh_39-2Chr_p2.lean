/-!
# The Tapestry — Tanakh 39-2Chr, part 2 of 3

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


/-- 2 Chronicles 20:8 (Pym 28, 1567). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Bet, .He],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Lamed, .Shin, .Mem, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 28 ∧ verseTotal .Hebrew v1_0 = 1567 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:9 (Pym 89, 6464). -/
def v1_1 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Resh, .Ayin, .He],
    [.Het, .Resh, .Bet],
    [.Shin, .Pe, .Vav, .Tet],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Nun, .Ayin, .Mem, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Vav, .Nun, .Zayin, .Ayin, .Qof],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Tav, .Nun, .Vav],
    [.Vav, .Tav, .Shin, .Mem, .Ayin],
    [.Vav, .Tav, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 89 ∧ verseTotal .Hebrew v1_1 = 6464 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:10 (Pym 82, 5348). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .He, .MemFinal],
    [.Bet, .Bet, .Alef, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Samekh, .Resh, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Shin, .Mem, .Yod, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 82 ∧ verseTotal .Hebrew v1_2 = 5348 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:11 (Pym 42, 3466). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.He, .MemFinal],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Gimel, .Resh, .Shin, .Nun, .Vav],
    [.Mem, .Yod, .Resh, .Shin, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Shin, .Tav, .Nun, .Vav]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 42 ∧ verseTotal .Hebrew v1_3 = 3466 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:12 (Pym 77, 2922). -/
def v1_4 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Lamed, .Alef],
    [.Tav, .Shin, .Pe, .Tet],
    [.Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Resh, .Bet],
    [.He, .Zayin, .He],
    [.He, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Dalet, .Ayin],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 77 ∧ verseTotal .Hebrew v1_4 = 2922 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:13 (Pym 37, 1136). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Tet, .Pe, .MemFinal],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 37 ∧ verseTotal .Hebrew v1_5 = 1136 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:14 (Pym 70, 2909). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.He, .Lamed, .Vav, .Yod],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Qof, .He, .Lamed]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 70 ∧ verseTotal .Hebrew v1_6 = 2909 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:15 (Pym 105, 5442). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Resh, .Bet],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 105 ∧ verseTotal .Hebrew v1_7 = 5442 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:16 (Pym 56, 3092). -/
def v1_8 : VerseOf .Hebrew := [
    [.Mem, .Het, .Resh],
    [.Resh, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Nun, .MemFinal],
    [.Ayin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Lamed, .He],
    [.He, .Tsadi, .Yod, .TsadiFinal],
    [.Vav, .Mem, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Samekh, .Vav, .PeFinal],
    [.He, .Nun, .Het, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Yod, .Resh, .Vav, .Alef, .Lamed]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 56 ∧ verseTotal .Hebrew v1_8 = 3092 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:17 (Pym 90, 5756). -/
def v1_9 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav, .Vav],
    [.Mem, .Het, .Resh],
    [.Tsadi, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 90 ∧ verseTotal .Hebrew v1_9 = 5756 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:18 (Pym 61, 3524). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 61 ∧ verseTotal .Hebrew v1_10 = 3524 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:19 (Pym 64, 2580). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .He, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .Resh, .Het, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 64 ∧ verseTotal .Hebrew v1_11 = 2580 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:20 (Pym 110, 5498). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Mem, .Dalet, .Bet, .Resh],
    [.Tav, .Qof, .Vav, .Ayin],
    [.Vav, .Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Ayin, .Mem, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Nun, .Vav],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Nun, .Bet, .Yod, .Alef, .Yod, .Vav],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het, .Vav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 110 ∧ verseTotal .Hebrew v1_12 = 5498 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:21 (Pym 80, 3968). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .He, .Dalet, .Resh, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Tsadi, .Alef, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Het, .Lamed, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 80 ∧ verseTotal .Hebrew v1_13 = 3968 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:22 (Pym 67, 3490). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .Het, .Lamed, .Vav],
    [.Bet, .Resh, .Nun, .He],
    [.Vav, .Tav, .He, .Lamed, .He],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Gimel, .Pe, .Vav]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 67 ∧ verseTotal .Hebrew v1_14 = 3490 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:23 (Pym 78, 5411). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Lamed, .He, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Vav, .Kaf, .Kaf, .Lamed, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Lamed, .Mem, .Shin, .Het, .Yod, .Tav]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 78 ∧ verseTotal .Hebrew v1_15 = 5411 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:24 (Pym 59, 2065). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Alef],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Lamed, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.Vav, .He, .Nun, .MemFinal],
    [.Pe, .Gimel, .Resh, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Pe, .Lamed, .Yod, .Tet, .He]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 59 ∧ verseTotal .Hebrew v1_16 = 2065 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:25 (Pym 103, 5771). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Lamed, .Bet, .Zayin],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Lamed, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .He, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Resh, .Kaf, .Vav, .Shin],
    [.Vav, .Pe, .Gimel, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Dalet, .Vav, .Tav],
    [.Vav, .Yod, .Nun, .Tsadi, .Lamed, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Alef],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Bet, .Zayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Lamed],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.He, .Vav, .Alef]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 103 ∧ verseTotal .Hebrew v1_17 = 5771 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:26 (Pym 71, 4032). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Bet, .Ayin, .Yod],
    [.Nun, .Qof, .He, .Lamed, .Vav],
    [.Lamed, .Ayin, .Mem, .Qof],
    [.Bet, .Resh, .Kaf, .He],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Mem, .Qof],
    [.Bet, .Resh, .Kaf, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 71 ∧ verseTotal .Hebrew v1_18 = 4032 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:27 (Pym 69, 4134). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Vav, .Yod, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 69 ∧ verseTotal .Hebrew v1_19 = 4134 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:28 (Pym 41, 2700). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 41 ∧ verseTotal .Hebrew v1_20 = 2700 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:29 (Pym 55, 2913). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Pe, .Het, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Bet, .Shin, .Mem, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 55 ∧ verseTotal .Hebrew v1_21 = 2913 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:30 (Pym 32, 1997). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Qof, .Tet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .Nun, .Het],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 32 ∧ verseTotal .Hebrew v1_22 = 1997 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:31 (Pym 77, 5431). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Bet, .Tav],
    [.Shin, .Lamed, .Het, .Yod]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 77 ∧ verseTotal .Hebrew v1_23 = 5431 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:32 (Pym 42, 2294). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Mem, .Nun, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 42 ∧ verseTotal .Hebrew v1_24 = 2294 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:33 (Pym 41, 1702). -/
def v1_25 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 41 ∧ verseTotal .Hebrew v1_25 = 1702 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:34 (Pym 74, 4843). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 74 ∧ verseTotal .Hebrew v1_26 = 4843 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:35 (Pym 54, 3611). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Tav, .Het, .Bet, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Zayin, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .Resh, .Shin, .Yod, .Ayin],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 54 ∧ verseTotal .Hebrew v1_27 = 3611 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:36 (Pym 48, 4608). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Bet, .Resh, .He, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Bet, .Ayin, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Bet, .Resh]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 48 ∧ verseTotal .Hebrew v1_28 = 4608 := ⟨rfl, rfl⟩

/-- 2 Chronicles 20:37 (Pym 94, 7384). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Dalet, .Dalet, .Vav, .He, .Vav],
    [.Mem, .Mem, .Resh, .Shin, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He, .Tav, .Het, .Bet, .Resh, .KafFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Pe, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet, .Resh, .Vav],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tsadi, .Resh, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Shin, .Yod, .Shin]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 94 ∧ verseTotal .Hebrew v1_29 = 7384 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:1 (Pym 56, 3679). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 56 ∧ verseTotal .Hebrew v1_30 = 3679 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:2 (Pym 76, 3200). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Vav],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Vav, .Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .He, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 76 ∧ verseTotal .Hebrew v1_31 = 3200 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:3 (Pym 82, 5653). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Mem, .Tav, .Nun, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Zayin, .He, .Bet],
    [.Vav, .Lamed, .Mem, .Gimel, .Dalet, .Nun, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .Resh, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.He, .Bet, .Kaf, .Vav, .Resh]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 82 ∧ verseTotal .Hebrew v1_32 = 5653 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:4 (Pym 55, 3649). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Shin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 55 ∧ verseTotal .Hebrew v1_33 = 3649 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:5 (Pym 45, 3687). -/
def v1_34 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 45 ∧ verseTotal .Hebrew v1_34 = 3687 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:6 (Pym 64, 4289). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Alef, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 64 ∧ verseTotal .Hebrew v1_35 = 4289 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:7 (Pym 74, 5796). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Vav],
    [.Nun, .Yod, .Resh],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 74 ∧ verseTotal .Hebrew v1_36 = 5796 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:8 (Pym 38, 1828). -/
def v1_37 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Pe, .Shin, .Ayin],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 38 ∧ verseTotal .Hebrew v1_37 = 1828 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:9 (Pym 64, 3574). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.He, .Samekh, .Vav, .Bet, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 64 ∧ verseTotal .Hebrew v1_38 = 3574 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:10 (Pym 73, 4868). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Ayin],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Zayin],
    [.Tav, .Pe, .Shin, .Ayin],
    [.Lamed, .Bet, .Nun, .He],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 73 ∧ verseTotal .Hebrew v1_39 = 4868 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:11 (Pym 48, 2966). -/
def v1_40 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Bet, .Mem, .Vav, .Tav],
    [.Bet, .He, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Zayin, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Dalet, .Het],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 48 ∧ verseTotal .Hebrew v1_40 = 2966 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:12 (Pym 92, 4252). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Kaf, .Tav, .Bet],
    [.Mem, .Alef, .Lamed, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 92 ∧ verseTotal .Hebrew v1_41 = 4252 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:13 (Pym 84, 6163). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Zayin, .Nun, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .He, .Zayin, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.He, .Resh, .Gimel, .Tav]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 84 ∧ verseTotal .Hebrew v1_42 = 6163 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:14 (Pym 44, 1609). -/
def v1_43 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Gimel, .PeFinal],
    [.Mem, .Gimel, .Pe, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Bet, .Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Shin, .Yod, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Resh, .Kaf, .Vav, .Shin, .KafFinal]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 44 ∧ verseTotal .Hebrew v1_43 = 1609 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:15 (Pym 49, 1753). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .Het, .Lamed, .Yod, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Het, .Lamed, .He],
    [.Mem, .Ayin, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Ayin, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Het, .Lamed, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 49 ∧ verseTotal .Hebrew v1_44 = 1753 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:16 (Pym 46, 3477). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Kaf, .Vav, .Shin, .Yod, .MemFinal]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 46 ∧ verseTotal .Hebrew v1_45 = 3477 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:17 (Pym 85, 3882). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Bet, .Qof, .Ayin, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Vav, .Shin],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Nun, .Shin, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Lamed, .Vav],
    [.Bet, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Qof, .Tet, .NunFinal],
    [.Bet, .Nun, .Yod, .Vav]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 85 ∧ verseTotal .Hebrew v1_46 = 3882 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:18 (Pym 35, 1466). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Nun, .Gimel, .Pe, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Ayin, .Yod, .Vav],
    [.Lamed, .Het, .Lamed, .Yod],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Pe, .Alef]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 35 ∧ verseTotal .Hebrew v1_47 = 1466 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:19 (Pym 87, 6246). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Tav],
    [.Tsadi, .Alef, .Tav],
    [.He, .Qof, .TsadiFinal],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Ayin, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Het, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Tav, .Het, .Lamed, .Alef, .Yod, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Shin, .Resh, .Pe, .He],
    [.Kaf, .Shin, .Resh, .Pe, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 87 ∧ verseTotal .Hebrew v1_48 = 6246 := ⟨rfl, rfl⟩

/-- 2 Chronicles 21:20 (Pym 81, 4774). -/
def v1_49 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Yod, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Alef],
    [.Het, .Mem, .Dalet, .He],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Qof, .Bet, .Resh, .Vav, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 81 ∧ verseTotal .Hebrew v1_49 = 4774 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:1 (Pym 97, 4477). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.He, .Qof, .Tet, .NunFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Resh, .Gimel],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.He, .Bet, .Alef],
    [.Bet, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 97 ∧ verseTotal .Hebrew v1_50 = 4477 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:2 (Pym 62, 4705). -/
def v1_51 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Nun, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Resh, .Yod]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 62 ∧ verseTotal .Hebrew v1_51 = 4705 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:3 (Pym 41, 2464). -/
def v1_52 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Vav],
    [.He, .Yod, .Tav, .He],
    [.Yod, .Vav, .Ayin, .Tsadi, .Tav, .Vav],
    [.Lamed, .He, .Resh, .Shin, .Yod, .Ayin]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 41 ∧ verseTotal .Hebrew v1_52 = 2464 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:4 (Pym 59, 3144). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Kaf, .Yod],
    [.He, .Mem, .He],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Yod, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Lamed, .Vav]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 59 ∧ verseTotal .Hebrew v1_53 = 3144 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:5 (Pym 77, 4502). -/
def v1_54 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Ayin, .Tsadi, .Tav, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Resh, .Mem, .Vav, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Kaf, .Vav],
    [.He, .Resh, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .MemFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 77 ∧ verseTotal .Hebrew v1_54 = 4502 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:6 (Pym 112, 5876). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .He, .Tav, .Resh, .Pe, .Alef],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He, .Vav],
    [.Bet, .Resh, .Mem, .He],
    [.Bet, .He, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.Het, .Zayin, .He, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Resh, .Dalet],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Het, .Lamed, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 112 ∧ verseTotal .Hebrew v1_55 = 5876 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:7 (Pym 85, 5148). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Tav, .Bet, .Vav, .Samekh, .Tav],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Vav, .Bet, .Bet, .Alef, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Nun, .Mem, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Shin, .Het, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 85 ∧ verseTotal .Hebrew v1_56 = 5148 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:8 (Pym 69, 3534). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Shin, .Pe, .Tet],
    [.Yod, .He, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Het, .Yod],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Yod, .He, .Resh, .Gimel, .MemFinal]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 69 ∧ verseTotal .Hebrew v1_57 = 3534 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:9 (Pym 122, 6287). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Tav, .Het, .Bet, .Alef],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Mem, .Tav, .He, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Lamed, .Ayin, .Tsadi, .Resh],
    [.Kaf, .Het],
    [.Lamed, .Mem, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 122 ∧ verseTotal .Hebrew v1_58 = 6287 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:10 (Pym 57, 4236). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Resh, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Bet, .Nun, .He],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 57 ∧ verseTotal .Hebrew v1_59 = 4236 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:11 (Pym 160, 13639). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Yod, .He, .Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Bet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Tav, .Gimel, .Nun, .Bet],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Mem, .Vav, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Nun, .Qof, .Tav, .Vav],
    [.Bet, .Het, .Dalet, .Resh],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Vav, .Tav, .Samekh, .Tav, .Yod, .Resh, .He, .Vav],
    [.Yod, .He, .Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Bet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Mem, .Yod, .Tav, .Tav, .He, .Vav]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 160 ∧ verseTotal .Hebrew v1_60 = 13639 := ⟨rfl, rfl⟩

/-- 2 Chronicles 22:12 (Pym 44, 3835). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Bet, .Alef],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .Lamed, .Yod, .He],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 44 ∧ verseTotal .Hebrew v1_61 = 3835 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:1 (Pym 118, 7877). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Ayin, .Yod, .Tav],
    [.He, .Tav, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Lamed, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Vav, .Lamed, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.Vav, .Lamed, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Vav, .Bet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Yod, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Bet, .Resh, .Yod, .Tav]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 118 ∧ verseTotal .Hebrew v1_62 = 7877 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:2 (Pym 64, 3366). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 64 ∧ verseTotal .Hebrew v1_63 = 3366 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:3 (Pym 72, 3726). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Nun, .He],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 72 ∧ verseTotal .Hebrew v1_64 = 3726 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:4 (Pym 51, 4447). -/
def v1_65 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Mem, .Kaf, .MemFinal],
    [.Bet, .Alef, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Shin, .Ayin, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Yod, .MemFinal]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 51 ∧ verseTotal .Hebrew v1_65 = 4447 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:5 (Pym 50, 4583). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Yod, .Samekh, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 50 ∧ verseTotal .Hebrew v1_66 = 4583 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:6 (Pym 72, 4098). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 72 ∧ verseTotal .Hebrew v1_67 = 4098 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:7 (Pym 67, 3230). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Yod, .Pe, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .He, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Alef, .Vav],
    [.Vav, .Bet, .Tsadi, .Alef, .Tav, .Vav]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 67 ∧ verseTotal .Hebrew v1_68 = 3230 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:8 (Pym 96, 5814). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.Bet, .Alef, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Alef, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Pe, .Tet, .Resh],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 96 ∧ verseTotal .Hebrew v1_69 = 5814 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:9 (Pym 73, 5928). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Gimel, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 73 ∧ verseTotal .Hebrew v1_70 = 5928 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:10 (Pym 74, 5432). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Shin, .Lamed, .Het, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod, .Tav],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 74 ∧ verseTotal .Hebrew v1_71 = 5432 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:11 (Pym 79, 4289). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Shin, .Het, .He, .Vav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 79 ∧ verseTotal .Hebrew v1_72 = 4289 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:12 (Pym 55, 3995). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Mem, .Ayin],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 55 ∧ verseTotal .Hebrew v1_73 = 3995 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:13 (Pym 130, 10148). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Vav, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Vav, .Dalet, .Vav],
    [.Bet, .Mem, .Bet, .Vav, .Alef],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Het],
    [.Vav, .Tav, .Vav, .Qof, .Ayin],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .He, .Mem, .Shin, .Vav, .Resh, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.He, .Shin, .Yod, .Resh],
    [.Vav, .Mem, .Vav, .Dalet, .Yod, .Ayin, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Vav, .Tav, .Qof, .Resh, .Ayin],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Qof, .Shin, .Resh],
    [.Qof, .Shin, .Resh]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 130 ∧ verseTotal .Hebrew v1_74 = 10148 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:14 (Pym 103, 6355). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Shin, .Dalet, .Resh, .Vav, .Tav],
    [.Vav, .He, .Bet, .Alef],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Yod, .Vav, .Mem, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Yod, .Tav, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 103 ∧ verseTotal .Hebrew v1_75 = 6355 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:15 (Pym 48, 3041). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .He],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Bet, .Vav, .Alef],
    [.Shin, .Ayin, .Resh],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .Vav, .He],
    [.Shin, .MemFinal]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 48 ∧ verseTotal .Hebrew v1_76 = 3041 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:16 (Pym 49, 2464). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 49 ∧ verseTotal .Hebrew v1_77 = 2464 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:17 (Pym 73, 5128). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Tav, .Tsadi, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Lamed, .Mem, .Yod, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tav, .NunFinal],
    [.Kaf, .He, .NunFinal],
    [.He, .Bet, .Ayin, .Lamed],
    [.He, .Resh, .Gimel, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 73 ∧ verseTotal .Hebrew v1_78 = 5128 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:18 (Pym 100, 6816). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Pe, .Qof, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Qof],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Vav, .Bet, .Shin, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 100 ∧ verseTotal .Hebrew v1_79 = 6816 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:19 (Pym 40, 2265). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Tet, .Mem, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 40 ∧ verseTotal .Hebrew v1_80 = 2265 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:20 (Pym 116, 8035). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Dalet, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Vav, .Shin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Vav, .Resh, .Dalet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 116 ∧ verseTotal .Hebrew v1_81 = 8035 := ⟨rfl, rfl⟩

/-- 2 Chronicles 23:21 (Pym 41, 3132). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Shin, .Qof, .Tet, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.He, .Mem, .Yod, .Tav, .Vav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 41 ∧ verseTotal .Hebrew v1_82 = 3132 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:1 (Pym 54, 3710). -/
def v1_83 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Alef, .Shin],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Tsadi, .Bet, .Yod, .He],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 54 ∧ verseTotal .Hebrew v1_83 = 3710 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:2 (Pym 36, 1681). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .Vav, .Alef, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 36 ∧ verseTotal .Hebrew v1_84 = 1681 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:3 (Pym 34, 2230). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 34 ∧ verseTotal .Hebrew v1_85 = 2230 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:4 (Pym 34, 1980). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet],
    [.Yod, .Vav, .Alef, .Shin],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 34 ∧ verseTotal .Hebrew v1_86 = 1980 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:5 (Pym 105, 6143). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Tsadi, .Alef, .Vav],
    [.Lamed, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Qof, .Bet, .Tsadi, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Dalet, .Yod],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Mem, .He, .Resh, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Mem, .He, .Resh, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 105 ∧ verseTotal .Hebrew v1_87 = 6143 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:6 (Pym 99, 6199). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .He, .Lamed],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .He, .Lamed],
    [.He, .Ayin, .Dalet, .Vav, .Tav]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 99 ∧ verseTotal .Hebrew v1_88 = 6199 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:7 (Pym 58, 4422). -/
def v1_89 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.He, .Mem, .Resh, .Shin, .Ayin, .Tav],
    [.Bet, .Nun, .Yod, .He],
    [.Pe, .Resh, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 58 ∧ verseTotal .Hebrew v1_89 = 4422 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:8 (Pym 42, 2610). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Het, .Vav, .Tsadi, .He]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 42 ∧ verseTotal .Hebrew v1_90 = 2610 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:9 (Pym 60, 3480). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 60 ∧ verseTotal .Hebrew v1_91 = 3480 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:10 (Pym 43, 2009). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Kaf, .Lamed, .He]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 43 ∧ verseTotal .Hebrew v1_92 = 2009 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:11 (Pym 130, 7246). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tav],
    [.Yod, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Qof, .Dalet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Resh, .Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Alef],
    [.Samekh, .Vav, .Pe, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Pe, .Qof, .Yod, .Dalet],
    [.Kaf, .He, .NunFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Yod, .Ayin, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Alef, .He, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .He, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Mem, .Vav],
    [.Kaf, .He],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Resh, .Bet]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 130 ∧ verseTotal .Hebrew v1_93 = 7246 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:12 (Pym 102, 7191). -/
def v1_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Lamed],
    [.Ayin, .Vav, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Het, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Het, .Resh, .Shin, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Nun, .Het, .Shin, .Tav],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 102 ∧ verseTotal .Hebrew v1_94 = 7191 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:13 (Pym 66, 4017). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Alef, .Resh, .Vav, .Kaf, .He],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tav, .Kaf, .Nun, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Tsadi, .He, .Vav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 66 ∧ verseTotal .Hebrew v1_95 = 4017 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:14 (Pym 119, 7031). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .Lamed, .Vav, .Tav, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Yod, .Ayin, .Shin, .He, .Vav],
    [.Kaf, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed, .Yod],
    [.Shin, .Resh, .Tav],
    [.Vav, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Kaf, .Pe, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 119 ∧ verseTotal .Hebrew v1_96 = 7031 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:15 (Pym 43, 2815). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Qof, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Vav, .Tav, .Vav]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 43 ∧ verseTotal .Hebrew v1_97 = 2815 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:16 (Pym 52, 2491). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 52 ∧ verseTotal .Hebrew v1_98 = 2491 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:17 (Pym 50, 2780). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .Alef, .Vav],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Zayin],
    [.Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 50 ∧ verseTotal .Hebrew v1_99 = 2780 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:18 (Pym 79, 5343). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Alef, .Shin, .Mem, .Tav, .MemFinal],
    [.Zayin, .Alef, .Tav]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 79 ∧ verseTotal .Hebrew v1_100 = 5343 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:19 (Pym 42, 1212). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .He, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Yod, .Dalet, .Vav],
    [.Bet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 42 ∧ verseTotal .Hebrew v1_101 = 1212 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:20 (Pym 114, 6536). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Shin, .He],
    [.Alef, .Tav],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Lamed, .Yod, .Het, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 114 ∧ verseTotal .Hebrew v1_102 = 6536 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:21 (Pym 40, 2432). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Gimel, .Mem, .He, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 40 ∧ verseTotal .Hebrew v1_103 = 2432 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:22 (Pym 68, 4028). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Kaf, .Resh],
    [.Yod, .Vav, .Alef, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Het, .Samekh, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Kaf, .Mem, .Vav, .Tav, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Dalet, .Resh, .Shin]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 68 ∧ verseTotal .Hebrew v1_104 = 4028 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:23 (Pym 86, 6125). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Tav, .Qof, .Vav, .Pe, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Yod, .Lamed],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Lamed, .Lamed, .MemFinal],
    [.Shin, .Lamed, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Resh, .Mem, .Shin, .Qof]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 86 ∧ verseTotal .Hebrew v1_105 = 6125 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:24 (Pym 80, 4635). -/
def v1_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Mem, .Tsadi, .Ayin, .Resh],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Het, .Yod, .Lamed],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Ayin, .Shin, .Vav],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 80 ∧ verseTotal .Hebrew v1_106 = 4635 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:25 (Pym 114, 6156). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Het, .Lamed, .Yod, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.He, .Tav, .Qof, .Shin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Bet, .Dalet, .Mem, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .He, .Resh, .Gimel, .He, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Qof, .Bet, .Resh, .Vav, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 114 ∧ verseTotal .Hebrew v1_107 = 6156 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:26 (Pym 53, 4215). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Mem, .Tav, .Qof, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Zayin, .Bet, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .He, .Vav, .Zayin, .Bet, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Resh, .Yod, .Tav],
    [.He, .Mem, .Vav, .Alef, .Bet, .Yod, .Tav]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 53 ∧ verseTotal .Hebrew v1_108 = 4215 := ⟨rfl, rfl⟩

/-- 2 Chronicles 24:27 (Pym 73, 4175). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Resh, .Bet],
    [.He, .Mem, .Shin, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Samekh, .Vav, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Dalet, .Resh, .Shin],
    [.Samekh, .Pe, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 73 ∧ verseTotal .Hebrew v1_109 = 4175 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:1 (Pym 66, 5232). -/
def v1_110 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Yod, .He, .Vav, .Ayin, .Dalet, .NunFinal],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 66 ∧ verseTotal .Hebrew v1_110 = 5232 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:2 (Pym 28, 1806). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Qof],
    [.Lamed, .Alef],
    [.Bet, .Lamed, .Bet, .Bet],
    [.Shin, .Lamed, .MemFinal]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 28 ∧ verseTotal .Hebrew v1_111 = 1806 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:3 (Pym 49, 2275). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Het, .Zayin, .Qof, .He],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 49 ∧ verseTotal .Hebrew v1_112 = 2275 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:4 (Pym 97, 6720). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Mem, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .He],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Tet, .Alef, .Vav],
    [.Yod, .Mem, .Vav, .Tav, .Vav]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 97 ∧ verseTotal .Hebrew v1_113 = 6720 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:5 (Pym 127, 7488). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Tsadi, .Bet, .Alef],
    [.Alef, .Het, .Zayin],
    [.Resh, .Mem, .Het],
    [.Vav, .Tsadi, .Nun, .He]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 127 ∧ verseTotal .Hebrew v1_114 = 7488 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:6 (Pym 34, 1981). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Resh],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Bet, .Mem, .Alef, .He],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 34 ∧ verseTotal .Hebrew v1_115 = 1981 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:7 (Pym 66, 2843). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Bet, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Tsadi, .Bet, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 66 ∧ verseTotal .Hebrew v1_116 = 2843 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:8 (Pym 65, 2963). -/
def v1_117 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Alef],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He],
    [.Het, .Zayin, .Qof],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Kaf, .Shin, .Yod, .Lamed, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Kaf, .Het],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Zayin, .Vav, .Resh],
    [.Vav, .Lamed, .He, .Kaf, .Shin, .Yod, .Lamed]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 65 ∧ verseTotal .Hebrew v1_117 = 2963 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:9 (Pym 87, 6532). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Mem, .Alef, .Tav],
    [.He, .Kaf, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Gimel, .Dalet, .Vav, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Zayin, .He]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 87 ∧ verseTotal .Hebrew v1_118 = 6532 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:10 (Pym 78, 3273). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Dalet, .Yod, .Lamed, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Lamed, .He, .Gimel, .Dalet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .MemFinal],
    [.Bet, .Het, .Resh, .Yod],
    [.Alef, .PeFinal]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 78 ∧ verseTotal .Hebrew v1_119 = 3273 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:11 (Pym 54, 3642). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.He, .Tav, .Het, .Zayin, .Qof],
    [.Vav, .Yod, .Nun, .He, .Gimel],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Gimel, .Yod, .Alef],
    [.He, .Mem, .Lamed, .Het],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 54 ∧ verseTotal .Hebrew v1_120 = 3642 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:12 (Pym 65, 3828). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Vav, .Kaf, .Lamed, .MemFinal],
    [.Nun, .Bet, .Qof, .Ayin, .Vav]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 65 ∧ verseTotal .Hebrew v1_121 = 3828 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:13 (Pym 94, 5510). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Pe, .Shin, .Tet, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Mem, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Zayin, .Vav],
    [.Bet, .Zayin, .He],
    [.Resh, .Bet, .He]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 94 ∧ verseTotal .Hebrew v1_122 = 5510 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:14 (Pym 83, 4174). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Vav, .Alef],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .Nun, .Yod],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Tav, .Het, .Vav, .He],
    [.Vav, .Lamed, .He, .MemFinal],
    [.Yod, .Qof, .Tet, .Resh]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 83 ∧ verseTotal .Hebrew v1_123 = 4174 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:15 (Pym 72, 4081). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Mem, .He],
    [.Dalet, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .MemFinal],
    [.Mem, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 72 ∧ verseTotal .Hebrew v1_124 = 4081 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:16 (Pym 105, 6266). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Lamed, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Nun, .Tav, .Nun, .Vav, .KafFinal],
    [.Het, .Dalet, .Lamed],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Yod, .Kaf, .Vav, .KafFinal],
    [.Vav, .Yod, .Het, .Dalet, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .TsadiFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Lamed, .Ayin, .Tsadi, .Tav, .Yod]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 105 ∧ verseTotal .Hebrew v1_125 = 6266 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:17 (Pym 67, 3107). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Nun, .Tav, .Resh, .Alef, .He],
    [.Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 67 ∧ verseTotal .Hebrew v1_126 = 3107 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:18 (Pym 120, 8929). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Het, .Vav, .Het],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .He],
    [.Alef, .Tav],
    [.Bet, .Tav, .KafFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Ayin, .Bet, .Resh],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Tav, .Resh, .Mem, .Samekh],
    [.Alef, .Tav],
    [.He, .Het, .Vav, .Het]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 120 ∧ verseTotal .Hebrew v1_127 = 8929 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:19 (Pym 71, 5802). -/
def v1_128 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav],
    [.He, .Nun, .He],
    [.He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .KafFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .He, .Kaf, .Bet, .Yod, .Dalet],
    [.Ayin, .Tav, .He],
    [.Shin, .Bet, .He],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Tav, .Tav, .Gimel, .Resh, .He],
    [.Bet, .Resh, .Ayin, .He],
    [.Vav, .Nun, .Pe, .Lamed, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 71 ∧ verseTotal .Hebrew v1_128 = 5802 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:20 (Pym 50, 2860). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Mem, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 50 ∧ verseTotal .Hebrew v1_129 = 2860 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:21 (Pym 60, 3772). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .Resh, .Alef, .Vav],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 60 ∧ verseTotal .Hebrew v1_130 = 3772 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:22 (Pym 33, 1415). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 33 ∧ verseTotal .Hebrew v1_131 = 1415 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:23 (Pym 112, 8470). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Tav, .Pe, .Shin],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Shin, .Ayin, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Pe, .Vav, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Mem, .He]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 112 ∧ verseTotal .Hebrew v1_132 = 8470 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:24 (Pym 85, 5863). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Tav, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 85 ∧ verseTotal .Hebrew v1_133 = 5863 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:25 (Pym 61, 3655). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 61 ∧ verseTotal .Hebrew v1_134 = 3655 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:26 (Pym 62, 3642). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 62 ∧ verseTotal .Hebrew v1_135 = 3642 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:27 (Pym 78, 5898). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Resh],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Shin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Qof, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Lamed, .Kaf, .Yod, .Shin, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Kaf, .Yod, .Shin, .He],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 78 ∧ verseTotal .Hebrew v1_136 = 5898 := ⟨rfl, rfl⟩

/-- 2 Chronicles 25:28 (Pym 39, 2181). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 39 ∧ verseTotal .Hebrew v1_137 = 2181 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:1 (Pym 59, 3927). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 59 ∧ verseTotal .Hebrew v1_138 = 3927 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:2 (Pym 43, 2475). -/
def v1_139 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Kaf, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 43 ∧ verseTotal .Hebrew v1_139 = 2475 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:3 (Pym 65, 5125). -/
def v1_140 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Yod, .Kaf, .Yod, .Lamed, .Yod, .He],
    [.Mem, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 65 ∧ verseTotal .Hebrew v1_140 = 5125 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:4 (Pym 36, 2186). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 36 ∧ verseTotal .Hebrew v1_141 = 2186 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:5 (Pym 65, 3007). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.He, .Mem, .Bet, .Yod, .NunFinal],
    [.Bet, .Resh, .Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Tsadi, .Lamed, .Yod, .Het, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 65 ∧ verseTotal .Hebrew v1_142 = 3007 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:6 (Pym 75, 6389). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Gimel, .Tav],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Yod, .Bet, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Bet, .Nun, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 75 ∧ verseTotal .Hebrew v1_143 = 6389 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:7 (Pym 52, 2705). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .He, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .Yod, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Resh],
    [.Bet, .Ayin, .Lamed],
    [.Vav, .He, .Mem, .Ayin, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 52 ∧ verseTotal .Hebrew v1_144 = 2705 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:8 (Pym 54, 2238). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.He, .Ayin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Ayin, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 54 ∧ verseTotal .Hebrew v1_145 = 2238 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:9 (Pym 56, 2974). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .He],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Gimel, .Yod, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Qof, .Tsadi, .Vav, .Ayin],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .MemFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 56 ∧ verseTotal .Hebrew v1_146 = 2974 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:10 (Pym 88, 4139). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Het, .Tsadi, .Bet],
    [.Bet, .Resh, .Vav, .Tav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.Resh, .Bet],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Vav, .Bet, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.Alef, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Bet, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Resh, .Mem, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .He, .Bet],
    [.Alef, .Dalet, .Mem, .He],
    [.He, .Yod, .He]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 88 ∧ verseTotal .Hebrew v1_147 = 4139 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:11 (Pym 87, 4297). -/
def v1_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Ayin, .Zayin, .Yod, .He, .Vav],
    [.Het, .Yod, .Lamed],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Vav, .Tsadi, .Alef, .Yod],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Gimel, .Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Ayin, .Vav, .Alef, .Lamed],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He, .Vav],
    [.He, .Shin, .Vav, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Het, .Nun, .Nun, .Yod, .He, .Vav],
    [.Mem, .Shin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 87 ∧ verseTotal .Hebrew v1_148 = 4297 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:12 (Pym 36, 2868). -/
def v1_149 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 36 ∧ verseTotal .Hebrew v1_149 = 2868 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:13 (Pym 70, 4367). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.Het, .Yod, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Vav, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Kaf, .Het],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Ayin, .Zayin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Vav, .Yod, .Bet]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 70 ∧ verseTotal .Hebrew v1_150 = 4367 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:14 (Pym 61, 3571). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Mem, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Resh, .Mem, .Het, .Yod, .MemFinal],
    [.Vav, .Kaf, .Vav, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .Qof, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Alef, .Bet, .Nun, .Yod],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 61 ∧ verseTotal .Hebrew v1_151 = 3571 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:15 (Pym 104, 6685). -/
def v1_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Het, .Shin, .Bet, .Nun, .Vav, .Tav],
    [.Mem, .Het, .Shin, .Bet, .Tav],
    [.Het, .Vav, .Shin, .Bet],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Pe, .Nun, .Vav, .Tav],
    [.Lamed, .Yod, .Resh, .Vav, .Alef],
    [.Bet, .Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Kaf, .Yod],
    [.He, .Pe, .Lamed, .Yod, .Alef],
    [.Lamed, .He, .Ayin, .Zayin, .Resh],
    [.Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 104 ∧ verseTotal .Hebrew v1_152 = 6685 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:16 (Pym 67, 3024). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Het, .Zayin, .Qof, .Tav, .Vav],
    [.Gimel, .Bet, .He],
    [.Lamed, .Bet, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav],
    [.Vav, .Yod, .Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 67 ∧ verseTotal .Hebrew v1_153 = 3024 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:17 (Pym 45, 1481). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 45 ∧ verseTotal .Hebrew v1_154 = 1481 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:18 (Pym 108, 4174). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Lamed, .KafFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .KafFinal],
    [.Lamed, .Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 108 ∧ verseTotal .Hebrew v1_155 = 4174 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:19 (Pym 86, 4631). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .PeFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Qof, .Tet, .Resh, .Tav],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Vav, .Bet, .Zayin, .Ayin, .Pe, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Zayin, .Resh, .Het, .He],
    [.Bet, .Mem, .Tsadi, .Het, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 86 ∧ verseTotal .Hebrew v1_156 = 4631 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:20 (Pym 81, 3241). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Kaf, .He, .NunFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Tsadi, .Resh, .Ayin],
    [.Bet, .Mem, .Tsadi, .Het, .Vav],
    [.Vav, .Yod, .Bet, .He, .Lamed, .Vav, .He, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Nun, .Dalet, .Het, .PeFinal],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Ayin, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 81 ∧ verseTotal .Hebrew v1_157 = 3241 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:21 (Pym 86, 6232). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Ayin],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Yod, .Tav],
    [.He, .Het, .Pe, .Shin, .Vav, .Tav],
    [.Mem, .Tsadi, .Resh, .Ayin],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Zayin, .Resh],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Vav, .Pe, .Tet],
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 86 ∧ verseTotal .Hebrew v1_158 = 6232 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:22 (Pym 48, 2936). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Kaf, .Tav, .Bet],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 48 ∧ verseTotal .Hebrew v1_159 = 2936 := ⟨rfl, rfl⟩

/-- 2 Chronicles 26:23 (Pym 83, 5664). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Shin, .Dalet, .He],
    [.He, .Qof, .Bet, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Mem, .Tsadi, .Vav, .Resh, .Ayin],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 83 ∧ verseTotal .Hebrew v1_160 = 5664 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:1 (Pym 60, 5665). -/
def v1_161 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .He],
    [.Bet, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 60 ∧ verseTotal .Hebrew v1_161 = 5665 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:2 (Pym 65, 3597). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Resh, .Qof],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Shin, .Het, .Yod, .Tav, .Yod, .MemFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 65 ∧ verseTotal .Hebrew v1_162 = 3597 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:3 (Pym 40, 2585). -/
def v1_163 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Vav, .Bet, .Het, .Vav, .Mem, .Tav],
    [.He, .Ayin, .Pe, .Lamed],
    [.Bet, .Nun, .He],
    [.Lamed, .Resh, .Bet]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 40 ∧ verseTotal .Hebrew v1_163 = 2585 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:4 (Pym 40, 2054). -/
def v1_164 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .He],
    [.Bet, .He, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .He],
    [.Bet, .Yod, .Resh, .Nun, .Yod, .Vav, .Tav],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 40 ∧ verseTotal .Hebrew v1_164 = 2054 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:5 (Pym 129, 8831). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Yod, .Alef],
    [.Mem, .Alef, .He],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 129 ∧ verseTotal .Hebrew v1_165 = 8831 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:6 (Pym 34, 1590). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 34 ∧ verseTotal .Hebrew v1_166 = 1590 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:7 (Pym 57, 3814). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 57 ∧ verseTotal .Hebrew v1_167 = 3814 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:8 (Pym 42, 3713). -/
def v1_168 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.He, .Yod, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 42 ∧ verseTotal .Hebrew v1_168 = 3713 := ⟨rfl, rfl⟩

/-- 2 Chronicles 27:9 (Pym 49, 3364). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 49 ∧ verseTotal .Hebrew v1_169 = 3364 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:1 (Pym 66, 4513). -/
def v1_170 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Het, .Zayin],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 66 ∧ verseTotal .Hebrew v1_170 = 4513 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:2 (Pym 35, 2075). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Samekh, .Kaf, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 35 ∧ verseTotal .Hebrew v1_171 = 2075 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:3 (Pym 66, 4352). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.He, .Qof, .Tet, .Yod, .Resh],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Vav, .Yod, .Bet, .Ayin, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Bet, .Alef, .Shin],
    [.Kaf, .Tav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 66 ∧ verseTotal .Hebrew v1_172 = 4352 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:4 (Pym 36, 2794). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Bet, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 36 ∧ verseTotal .Hebrew v1_173 = 2794 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:5 (Pym 89, 3809). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Bet, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Shin, .Bet, .Yod, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Dalet, .Resh, .Mem, .Shin, .Qof],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .Vav],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 89 ∧ verseTotal .Hebrew v1_174 = 3809 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:6 (Pym 70, 2849). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.He, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Bet, .Ayin, .Zayin, .Bet, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 70 ∧ verseTotal .Hebrew v1_175 = 2849 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:7 (Pym 65, 4383). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .Qof, .MemFinal],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Mem, .Shin, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 65 ∧ verseTotal .Hebrew v1_176 = 4383 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:8 (Pym 73, 4744). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Lamed, .Lamed],
    [.Resh, .Bet],
    [.Bet, .Zayin, .Zayin, .Vav],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Lamed],
    [.Lamed, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 73 ∧ verseTotal .Hebrew v1_177 = 4744 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:9 (Pym 111, 5460). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.He, .Yod, .He],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Dalet, .Dalet],
    [.Shin, .Mem, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.He, .Bet, .Alef],
    [.Lamed, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Nun, .He],
    [.Bet, .Het, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Tav, .He, .Resh, .Gimel, .Vav],
    [.Bet, .MemFinal],
    [.Bet, .Zayin, .Ayin, .PeFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Gimel, .Yod, .Ayin]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 111 ∧ verseTotal .Hebrew v1_178 = 5460 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:10 (Pym 75, 5181). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Resh, .Qof],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Alef, .Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 75 ∧ verseTotal .Hebrew v1_179 = 5181 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:11 (Pym 52, 3551). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.He, .Shin, .Bet, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .Yod, .Tav, .MemFinal],
    [.Mem, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 52 ∧ verseTotal .Hebrew v1_180 = 3551 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:12 (Pym 88, 4538). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Mem, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Het, .Dalet, .Lamed, .Yod],
    [.Ayin, .Lamed],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Bet, .Alef]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 88 ∧ verseTotal .Hebrew v1_181 = 4538 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:13 (Pym 100, 6639). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Yod, .He],
    [.He, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef, .Shin, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Shin, .Mem, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Bet, .He],
    [.Alef, .Shin, .Mem, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 100 ∧ verseTotal .Hebrew v1_182 = 6639 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:14 (Pym 40, 2304). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.He, .Het, .Lamed, .Vav, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Zayin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 40 ∧ verseTotal .Hebrew v1_183 = 2304 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:15 (Pym 149, 8301). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Bet, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Bet, .Shin, .Bet, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Resh, .Mem, .Yod, .He, .MemFinal],
    [.He, .Lamed, .Bet, .Yod, .Shin, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Lamed],
    [.Vav, .Yod, .Lamed, .Bet, .Shin, .Vav, .MemFinal],
    [.Vav, .Yod, .Nun, .Ayin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Samekh, .Kaf, .Vav, .MemFinal],
    [.Vav, .Yod, .Nun, .He, .Lamed, .Vav, .MemFinal],
    [.Bet, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Kaf, .Vav, .Shin, .Lamed],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Yod, .Resh, .Het, .Vav],
    [.Ayin, .Yod, .Resh],
    [.He, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 149 ∧ verseTotal .Hebrew v1_184 = 8301 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:16 (Pym 33, 1992). -/
def v1_185 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Ayin, .Zayin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 33 ∧ verseTotal .Hebrew v1_185 = 1992 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:17 (Pym 31, 906). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Alef, .Dalet, .Vav, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .Bet, .Yod]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 31 ∧ verseTotal .Hebrew v1_186 = 906 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:18 (Pym 112, 9747). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Pe, .Shin, .Tet, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Shin, .Pe, .Lamed, .He],
    [.Vav, .He, .Nun, .Gimel, .Bet],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Dalet, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Kaf, .Vav],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Tav, .Mem, .Nun, .He],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Mem, .Zayin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 112 ∧ verseTotal .Hebrew v1_187 = 9747 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:19 (Pym 60, 2316). -/
def v1_188 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Kaf, .Nun, .Yod, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Alef, .Het, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.He, .Pe, .Resh, .Yod, .Ayin],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Ayin, .Vav, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 60 ∧ verseTotal .Hebrew v1_188 = 2316 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:20 (Pym 38, 2486). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Lamed, .Gimel, .Tav],
    [.Pe, .Lamed, .Nun, .Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Het, .Zayin, .Qof, .Vav]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 38 ∧ verseTotal .Hebrew v1_189 = 2486 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:21 (Pym 55, 3976). -/
def v1_190 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Lamed, .Qof],
    [.Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Ayin, .Zayin, .Resh, .He],
    [.Lamed, .Vav]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 55 ∧ verseTotal .Hebrew v1_190 = 3976 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:22 (Pym 34, 1298). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Mem, .Ayin, .Vav, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 34 ∧ verseTotal .Hebrew v1_191 = 1298 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:23 (Pym 91, 3997). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Dalet, .Resh, .Mem, .Shin, .Qof],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.He, .MemFinal],
    [.Mem, .Ayin, .Zayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .Vav, .Nun, .Yod],
    [.Vav, .He, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .He, .Kaf, .Shin, .Yod, .Lamed, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 91 ∧ verseTotal .Hebrew v1_192 = 3997 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:24 (Pym 85, 6015). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Pe, .Nun, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 85 ∧ verseTotal .Hebrew v1_193 = 6015 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:25 (Pym 59, 3279). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Shin, .He],
    [.Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Ayin, .Samekh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 59 ∧ verseTotal .Hebrew v1_194 = 3279 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:26 (Pym 62, 3756). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 62 ∧ verseTotal .Hebrew v1_195 = 3756 := ⟨rfl, rfl⟩

/-- 2 Chronicles 28:27 (Pym 77, 4289). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Het, .Zayin],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .Alef, .He, .Vav],
    [.Lamed, .Qof, .Bet, .Resh, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 77 ∧ verseTotal .Hebrew v1_196 = 4289 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:1 (Pym 65, 5113). -/
def v1_197 : VerseOf .Hebrew := [
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Alef, .Bet, .Yod, .He],
    [.Bet, .Tav],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 65 ∧ verseTotal .Hebrew v1_197 = 5113 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:2 (Pym 34, 2058). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 34 ∧ verseTotal .Hebrew v1_198 = 2058 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:3 (Pym 52, 4276). -/
def v1_199 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .MemFinal]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 52 ∧ verseTotal .Hebrew v1_199 = 4276 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:4 (Pym 36, 1751). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .MemFinal],
    [.Lamed, .Resh, .Het, .Vav, .Bet],
    [.He, .Mem, .Zayin, .Resh, .Het]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 36 ∧ verseTotal .Hebrew v1_200 = 1751 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:5 (Pym 71, 5051). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Tav, .He],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Dalet, .He],
    [.Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 71 ∧ verseTotal .Hebrew v1_201 = 5051 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:6 (Pym 68, 3245). -/
def v1_202 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .He, .Vav],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Resh, .PeFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 68 ∧ verseTotal .Hebrew v1_202 = 3245 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:7 (Pym 65, 4692). -/
def v1_203 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Samekh, .Gimel, .Resh, .Vav],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Kaf, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Qof, .Tet, .Resh, .Tav],
    [.Lamed, .Alef],
    [.He, .Qof, .Tet, .Yod, .Resh, .Vav],
    [.Vav, .Ayin, .Lamed, .He],
    [.Lamed, .Alef],
    [.He, .Ayin, .Lamed, .Vav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 65 ∧ verseTotal .Hebrew v1_203 = 4692 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:8 (Pym 63, 4104). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Tsadi, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Lamed, .Zayin, .Vav, .Ayin, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Shin, .Resh, .Qof, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 63 ∧ verseTotal .Hebrew v1_204 = 4104 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:9 (Pym 48, 2817). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Shin, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 48 ∧ verseTotal .Hebrew v1_205 = 2817 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:10 (Pym 47, 3345). -/
def v1_206 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Lamed, .Kaf, .Resh, .Vav, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 47 ∧ verseTotal .Hebrew v1_206 = 3345 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:11 (Pym 59, 4776). -/
def v1_207 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 59 ∧ verseTotal .Hebrew v1_207 = 4776 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:12 (Pym 104, 4866). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Het, .Tav],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Shin, .Yod],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Qof, .Yod, .Shin],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Yod, .Vav, .Alef, .Het],
    [.Bet, .NunFinal],
    [.Zayin, .Mem, .He],
    [.Vav, .Ayin, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Het]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 104 ∧ verseTotal .Hebrew v1_208 = 4866 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:13 (Pym 44, 2156). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Tsadi, .Pe, .NunFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Vav, .Yod, .Ayin, .Vav, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Vav, .Mem, .Tav, .Nun, .Yod, .He, .Vav]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 44 ∧ verseTotal .Hebrew v1_209 = 2156 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:14 (Pym 43, 1927). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Yod, .Mem, .NunFinal],
    [.Yod, .Het, .Vav, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 43 ∧ verseTotal .Hebrew v1_210 = 1927 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:15 (Pym 54, 3056). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tet, .He, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 54 ∧ verseTotal .Hebrew v1_211 = 3056 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:16 (Pym 101, 4163). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Mem, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tet, .He, .Resh],
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tet, .Mem, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Bet, .Lamed, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal],
    [.Het, .Vav, .Tsadi, .He]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 101 ∧ verseTotal .Hebrew v1_212 = 4163 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:17 (Pym 98, 6357). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Vav],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Alef, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Kaf, .Lamed, .Vav]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 98 ∧ verseTotal .Hebrew v1_213 = 6357 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:18 (Pym 87, 5050). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef, .Vav],
    [.Pe, .Nun, .Yod, .Mem, .He],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tet, .He, .Resh, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 87 ∧ verseTotal .Hebrew v1_214 = 5050 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:19 (Pym 64, 2812). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Zayin, .Nun, .Yod, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav],
    [.He, .Kaf, .Nun, .Vav],
    [.Vav, .He, .Qof, .Dalet, .Shin, .Nun, .Vav],
    [.Vav, .He, .Nun, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 64 ∧ verseTotal .Hebrew v1_215 = 2812 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:20 (Pym 41, 2524). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 41 ∧ verseTotal .Hebrew v1_216 = 2524 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:21 (Pym 112, 5709). -/
def v1_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Tsadi, .Pe, .Yod, .Resh, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 112 ∧ verseTotal .Hebrew v1_217 = 5709 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:22 (Pym 92, 3807). -/
def v1_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Qof, .Bet, .Lamed, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Yod, .Zayin, .Resh, .Qof, .Vav],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.He, .Alef, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Resh, .Qof, .Vav],
    [.He, .Dalet, .MemFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.He, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Resh, .Qof, .Vav],
    [.He, .Dalet, .MemFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 92 ∧ verseTotal .Hebrew v1_218 = 3807 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:23 (Pym 47, 2526). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Yod, .Shin, .Vav],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Yod, .Resh, .Yod],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Qof, .He, .Lamed],
    [.Vav, .Yod, .Samekh, .Mem, .Kaf, .Vav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 47 ∧ verseTotal .Hebrew v1_219 = 2526 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:24 (Pym 71, 3654). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Tet, .Alef, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Mem, .MemFinal],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .He, .Het, .Tet, .Alef, .Tav]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 71 ∧ verseTotal .Hebrew v1_220 = 3654 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:25 (Pym 90, 4067). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Bet, .Mem, .Tsadi, .Vav, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Gimel, .Dalet],
    [.Het, .Zayin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Vav]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 90 ∧ verseTotal .Hebrew v1_221 = 4067 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:26 (Pym 33, 1245). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 33 ∧ verseTotal .Hebrew v1_222 = 1245 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:27 (Pym 78, 4002). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Lamed, .He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .Het, .Lamed],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.He, .Het, .Lamed],
    [.Shin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Lamed, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 78 ∧ verseTotal .Hebrew v1_223 = 4002 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:28 (Pym 53, 4275). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Mem, .Shin, .Tav, .Het, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Resh],
    [.Mem, .Shin, .Vav, .Resh, .Resh],
    [.Vav, .He, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Mem, .Het, .Tsadi, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.Ayin, .Dalet],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 53 ∧ verseTotal .Hebrew v1_224 = 4275 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:29 (Pym 40, 2849). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Kaf, .Resh, .Ayin, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 40 ∧ verseTotal .Hebrew v1_225 = 2849 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:30 (Pym 78, 3146). -/
def v1_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.He, .Het, .Zayin, .He],
    [.Vav, .Yod, .He, .Lamed, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Shin, .Mem, .Het, .He],
    [.Vav, .Yod, .Qof, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 78 ∧ verseTotal .Hebrew v1_226 = 3146 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:31 (Pym 95, 5075). -/
def v1_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Tav, .He],
    [.Mem, .Lamed, .Alef, .Tav, .MemFinal],
    [.Yod, .Dalet, .Kaf, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Gimel, .Shin, .Vav],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Dalet, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.He, .Qof, .He, .Lamed],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Dalet, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Lamed, .Bet],
    [.Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 95 ∧ verseTotal .Hebrew v1_227 = 5075 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:32 (Pym 64, 3187). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.He, .Qof, .He, .Lamed],
    [.Bet, .Qof, .Resh],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 64 ∧ verseTotal .Hebrew v1_228 = 3187 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:33 (Pym 29, 3152). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 29 ∧ verseTotal .Hebrew v1_229 = 3152 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:34 (Pym 108, 5776). -/
def v1_230 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .Tet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Pe, .Shin, .Yod, .Tet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet, .Bet],
    [.Lamed, .He, .Tav, .Qof, .Dalet, .Shin],
    [.Mem, .He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 108 ∧ verseTotal .Hebrew v1_230 = 5776 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:35 (Pym 48, 2588). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Resh, .Bet],
    [.Bet, .Het, .Lamed, .Bet, .Yod],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Vav, .Tav, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 48 ∧ verseTotal .Hebrew v1_231 = 2588 := ⟨rfl, rfl⟩

/-- 2 Chronicles 29:36 (Pym 48, 1886). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Kaf, .Yod, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Pe, .Tav, .Alef, .MemFinal],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 48 ∧ verseTotal .Hebrew v1_232 = 1886 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:1 (Pym 91, 5832). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Gimel, .Resh, .Vav, .Tav],
    [.Kaf, .Tav, .Bet],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 91 ∧ verseTotal .Hebrew v1_233 = 5832 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:2 (Pym 45, 3221). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 45 ∧ verseTotal .Hebrew v1_234 = 3221 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:3 (Pym 58, 3481). -/
def v1_235 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Ayin, .Shin, .Tav, .Vav],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Kaf, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Mem],
    [.Dalet, .Yod],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 58 ∧ verseTotal .Hebrew v1_235 = 3481 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:4 (Pym 30, 1312). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Shin, .Resh],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 30 ∧ verseTotal .Hebrew v1_236 = 1312 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:5 (Pym 87, 5488). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Ayin, .Dalet],
    [.Dalet, .NunFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Resh, .Bet],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 87 ∧ verseTotal .Hebrew v1_237 = 5488 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:6 (Pym 125, 7561). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Alef, .Gimel, .Resh, .Vav, .Tav],
    [.Mem, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.He, .Pe, .Lamed, .Yod, .Tet, .He],
    [.He, .Nun, .Shin, .Alef, .Resh, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Kaf, .PeFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 125 ∧ verseTotal .Hebrew v1_238 = 7561 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:7 (Pym 65, 4341). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .MemFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 65 ∧ verseTotal .Hebrew v1_239 = 4341 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:8 (Pym 86, 5728). -/
def v1_240 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Shin, .Vav],
    [.Ayin, .Resh, .Pe, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Nun, .Vav],
    [.Yod, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.Lamed, .Mem, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Dalet, .Yod, .Shin],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Kaf, .MemFinal],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 86 ∧ verseTotal .Hebrew v1_240 = 5728 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:9 (Pym 100, 4607). -/
def v1_241 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Shin, .Vav, .Bet, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Vav, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Shin, .Vav, .Bet],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 100 ∧ verseTotal .Hebrew v1_241 = 4607 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:10 (Pym 71, 3475). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Vav, .Ayin, .Dalet],
    [.Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Shin, .Het, .Yod, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Lamed, .Ayin, .Gimel, .Yod, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 71 ∧ verseTotal .Hebrew v1_242 = 3475 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:11 (Pym 40, 2342). -/
def v1_243 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Alef, .Shin, .Resh],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Vav, .Mem, .Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Nun, .Kaf, .Nun, .Ayin, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 40 ∧ verseTotal .Hebrew v1_243 = 2342 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:12 (Pym 58, 3782). -/
def v1_244 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Tav, .He],
    [.Yod, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 58 ∧ verseTotal .Hebrew v1_244 = 3782 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:13 (Pym 47, 3911). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Qof, .He, .Lamed],
    [.Lamed, .Resh, .Bet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 47 ∧ verseTotal .Hebrew v1_245 = 3911 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:14 (Pym 63, 4770). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Qof, .Tet, .Resh, .Vav, .Tav],
    [.He, .Samekh, .Yod, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 63 ∧ verseTotal .Hebrew v1_246 = 4770 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:15 (Pym 69, 4233). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Kaf, .Lamed, .Mem, .Vav],
    [.Vav, .Yod, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 69 ∧ verseTotal .Hebrew v1_247 = 4233 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:16 (Pym 59, 3734). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Kaf, .Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Zayin, .Resh, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 59 ∧ verseTotal .Hebrew v1_248 = 3734 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:17 (Pym 59, 4079). -/
def v1_249 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Bet, .Tav],
    [.Bet, .Qof, .He, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Het, .Yod, .Tet, .Tav],
    [.He, .Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Tet, .He, .Vav, .Resh],
    [.Lamed, .He, .Qof, .Dalet, .Yod, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 59 ∧ verseTotal .Hebrew v1_249 = 4079 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:18 (Pym 100, 6061). -/
def v1_250 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Resh, .Bet, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Resh, .Bet, .Tav],
    [.Mem, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Tet, .He, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Lamed, .Alef],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Kaf, .Yod],
    [.He, .Tav, .Pe, .Lamed, .Lamed],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 100 ∧ verseTotal .Hebrew v1_250 = 6061 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:19 (Pym 47, 2383). -/
def v1_251 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Tet, .He, .Resh, .Tav],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 47 ∧ verseTotal .Hebrew v1_251 = 2383 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:20 (Pym 28, 1442). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Resh, .Pe, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 28 ∧ verseTotal .Hebrew v1_252 = 1442 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:21 (Pym 96, 4800). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Mem, .He, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Ayin, .Zayin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 96 ∧ verseTotal .Hebrew v1_253 = 4800 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:22 (Pym 102, 4621). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Kaf, .Yod, .Lamed, .Yod, .MemFinal],
    [.Shin, .Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Vav, .Ayin, .Dalet],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 102 ∧ verseTotal .Hebrew v1_254 = 4621 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:23 (Pym 47, 3932). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Mem, .Het, .He]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 47 ∧ verseTotal .Hebrew v1_255 = 3932 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:24 (Pym 94, 6116). -/
def v1_256 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Qof, .He, .Lamed],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Qof, .He, .Lamed],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 94 ∧ verseTotal .Hebrew v1_256 = 6116 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:25 (Pym 81, 3258). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Gimel, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 81 ∧ verseTotal .Hebrew v1_257 = 3258 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:26 (Pym 57, 3669). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Yod, .Mem, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 57 ∧ verseTotal .Hebrew v1_258 = 3669 := ⟨rfl, rfl⟩

/-- 2 Chronicles 30:27 (Pym 61, 4138). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Tav, .Pe, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Vav, .NunFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 61 ∧ verseTotal .Hebrew v1_259 = 4138 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:1 (Pym 147, 9499). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Resh, .Vav],
    [.He, .Mem, .Tsadi, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Gimel, .Dalet, .Ayin, .Vav],
    [.He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Tav, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Bet, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Ayin, .Dalet],
    [.Lamed, .Kaf, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Het, .Zayin, .Tav, .Vav],
    [.Lamed, .Ayin, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 147 ∧ verseTotal .Hebrew v1_260 = 9499 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:2 (Pym 104, 6577). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Vav, .Lamed, .He, .Dalet, .Vav, .Tav],
    [.Vav, .Lamed, .He, .Lamed, .Lamed],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.Mem, .Het, .Nun, .Vav, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 104 ∧ verseTotal .Hebrew v1_261 = 6577 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:3 (Pym 74, 6610). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .NunFinal],
    [.Resh, .Kaf, .Vav, .Shin, .Vav],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .He, .Ayin, .Resh, .Bet],
    [.Vav, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Shin, .Bet, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 74 ∧ verseTotal .Hebrew v1_262 = 6610 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:4 (Pym 56, 4243). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Mem, .Nun, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 56 ∧ verseTotal .Hebrew v1_263 = 4243 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:5 (Pym 70, 6031). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh, .TsadiFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Dalet, .Gimel, .NunFinal],
    [.Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.Shin, .Dalet, .He],
    [.Vav, .Mem, .Ayin, .Shin, .Resh],
    [.He, .Kaf, .Lamed],
    [.Lamed, .Resh, .Bet],
    [.He, .Bet, .Yod, .Alef, .Vav]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 70 ∧ verseTotal .Hebrew v1_264 = 6031 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:6 (Pym 94, 6121). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Bet, .Qof, .Resh],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Mem, .Ayin, .Shin, .Resh],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Resh, .Mem, .Vav, .Tav],
    [.Ayin, .Resh, .Mem, .Vav, .Tav]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 94 ∧ verseTotal .Hebrew v1_265 = 6121 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:7 (Pym 38, 2612). -/
def v1_266 : VerseOf .Hebrew := [
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.He, .Het, .Lamed, .Vav],
    [.He, .Ayin, .Resh, .Mem, .Vav, .Tav],
    [.Lamed, .Yod, .Samekh, .Vav, .Dalet],
    [.Vav, .Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Kaf, .Lamed, .Vav]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 38 ∧ verseTotal .Hebrew v1_266 = 2612 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:8 (Pym 54, 3812). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 54 ∧ verseTotal .Hebrew v1_267 = 3812 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:9 (Pym 34, 1814). -/
def v1_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Resh, .Shin],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Resh, .Mem, .Vav, .Tav]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 34 ∧ verseTotal .Hebrew v1_268 = 1814 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:10 (Pym 107, 6663). -/
def v1_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He, .Het, .Lamed],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Shin, .Bet, .Vav, .Ayin],
    [.Vav, .He, .Vav, .Tav, .Resh],
    [.Ayin, .Dalet],
    [.Lamed, .Resh, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Alef, .Tav],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 107 ∧ verseTotal .Hebrew v1_269 = 6663 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:11 (Pym 36, 1816). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Kaf, .Yod, .Nun, .Vav]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 36 ∧ verseTotal .Hebrew v1_270 = 1816 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:12 (Pym 68, 3559). -/
def v1_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Vav, .He, .Mem, .Ayin, .Shin, .Resh],
    [.Vav, .He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Kaf, .Vav, .Nun, .Nun, .Yod, .He, .Vav],
    [.He, .Lamed, .Vav, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Het, .Yod, .He, .Vav],
    [.Mem, .Shin, .Nun, .He]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 68 ∧ verseTotal .Hebrew v1_271 = 3559 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:13 (Pym 121, 4764). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Nun, .Het, .Tav],
    [.Vav, .Ayin, .Shin, .He, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Vav, .Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Mem, .Kaf, .Yod, .He, .Vav],
    [.Vav, .Mem, .Het, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Pe, .Qof, .Yod, .Dalet, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Kaf, .Vav, .Nun, .Nun, .Yod, .He, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Mem, .Pe, .Qof, .Dalet],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 121 ∧ verseTotal .Hebrew v1_272 = 4764 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:14 (Pym 62, 4826). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Vav, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .Mem, .Nun, .He],
    [.He, .Lamed, .Vav, .Yod],
    [.He, .Shin, .Vav, .Ayin, .Resh],
    [.Lamed, .Mem, .Zayin, .Resh, .Het, .He],
    [.Ayin, .Lamed],
    [.Nun, .Dalet, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Qof, .Dalet, .Shin, .Yod],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 62 ∧ verseTotal .Hebrew v1_273 = 4826 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:15 (Pym 81, 4202). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Dalet, .NunFinal],
    [.Vav, .Mem, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.Alef, .Mem, .Resh, .Yod, .He, .Vav],
    [.Vav, .Shin, .Kaf, .Nun, .Yod, .He, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.Kaf, .Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Qof, .Tet, .NunFinal]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 81 ∧ verseTotal .Hebrew v1_274 = 4202 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:16 (Pym 84, 5606). -/
def v1_275 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Bet, .Dalet],
    [.He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.Lamed, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Lamed, .Ayin, .Bet, .Vav, .Dalet, .Tav, .MemFinal],
    [.Bet, .Mem, .Shin, .Mem, .Resh, .Vav, .Tav, .MemFinal],
    [.Kaf, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 84 ∧ verseTotal .Hebrew v1_275 = 5606 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:17 (Pym 68, 5195). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Yod, .Het, .Shin],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Bet, .Mem, .Shin, .Mem, .Resh, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 68 ∧ verseTotal .Hebrew v1_276 = 5195 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:18 (Pym 56, 3985). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Tav, .Yod, .Het, .Shin],
    [.Bet, .Kaf, .Lamed],
    [.Tet, .Pe, .MemFinal],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .Tav, .MemFinal],
    [.Yod, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Qof, .Dalet, .Shin]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 56 ∧ verseTotal .Hebrew v1_277 = 3985 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:19 (Pym 88, 6751). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Shin, .Dalet, .Yod],
    [.Mem, .Gimel, .Resh, .Shin],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Bet, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Tav, .Tav],
    [.Mem, .Nun, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Tav, .Yod, .Het, .Shin],
    [.Bet, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 88 ∧ verseTotal .Hebrew v1_278 = 6751 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:20 (Pym 54, 2671). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .He, .Yod, .Shin, .Resh],
    [.Vav, .He, .Alef, .Mem, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 54 ∧ verseTotal .Hebrew v1_279 = 2671 := ⟨rfl, rfl⟩

/-- 2 Chronicles 31:21 (Pym 67, 4004). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Lamed],
    [.Bet, .Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Vav, .Resh, .He],
    [.Vav, .Bet, .Mem, .Tsadi, .Vav, .He],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Ayin, .Shin, .He],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 67 ∧ verseTotal .Hebrew v1_280 = 4004 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:1 (Pym 75, 3702). -/
def v1_281 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Mem, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Alef],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Qof, .Ayin, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 75 ∧ verseTotal .Hebrew v1_281 = 3702 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:2 (Pym 40, 1717). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Vav, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 40 ∧ verseTotal .Hebrew v1_282 = 1717 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:3 (Pym 53, 3878). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Gimel, .Bet, .Resh, .Yod, .Vav],
    [.Lamed, .Samekh, .Tav, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Yod, .Mem, .Yod],
    [.He, .Ayin, .Yod, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .Vav, .He, .Vav]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 53 ∧ verseTotal .Hebrew v1_283 = 3878 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:4 (Pym 79, 5167). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Vav, .Yod, .Samekh, .Tav, .Mem, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Het, .Lamed],
    [.He, .Shin, .Vav, .Tet, .PeFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Yod, .Bet, .Vav, .Alef, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 79 ∧ verseTotal .Hebrew v1_284 = 5167 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:5 (Pym 88, 5045). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.He, .Pe, .Resh, .Vav, .Tsadi, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Lamed, .Het, .Vav, .Tsadi, .He],
    [.He, .Het, .Vav, .Mem, .He],
    [.Alef, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Alef],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Mem, .Gimel, .Nun, .Yod, .MemFinal]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 88 ∧ verseTotal .Hebrew v1_285 = 5045 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:6 (Pym 56, 3779). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Shin, .Resh, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Resh, .Het, .Vav, .Bet],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 56 ∧ verseTotal .Hebrew v1_286 = 3779 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:7 (Pym 65, 4083). -/
def v1_287 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof, .Vav],
    [.Vav, .Alef, .Mem, .Tsadi, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Resh, .Bet],
    [.Mem, .Ayin, .Mem, .Vav]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 65 ∧ verseTotal .Hebrew v1_287 = 4083 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:8 (Pym 74, 3096). -/
def v1_288 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Bet, .Shin, .Resh],
    [.Vav, .Ayin, .Mem, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Vav, .Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Samekh, .Mem, .Kaf, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 74 ∧ verseTotal .Hebrew v1_288 = 3096 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:9 (Pym 97, 5557). -/
def v1_289 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh],
    [.Zayin, .He],
    [.Shin, .Lamed, .Het],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .Yod, .Mem, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Mem, .Shin, .Lamed, .Tav, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 97 ∧ verseTotal .Hebrew v1_289 = 5557 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:10 (Pym 48, 3142). -/
def v1_290 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 48 ∧ verseTotal .Hebrew v1_290 = 3142 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:11 (Pym 68, 4665). -/
def v1_291 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Samekh, .Yod, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Tsadi, .Mem, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 68 ∧ verseTotal .Hebrew v1_291 = 4665 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:12 (Pym 85, 5625). -/
def v1_292 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Vav, .Alef],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.He, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.Bet, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Het, .Dalet],
    [.Tav, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Qof, .Tet, .Yod, .Resh, .Vav]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 85 ∧ verseTotal .Hebrew v1_292 = 5625 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:13 (Pym 72, 4604). -/
def v1_293 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.He, .Yod, .Kaf, .Vav, .Lamed],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Gimel, .Vav, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 72 ∧ verseTotal .Hebrew v1_293 = 4604 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:14 (Pym 78, 3647). -/
def v1_294 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Resh, .Yod, .Mem, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .Vav, .Lamed],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 78 ∧ verseTotal .Hebrew v1_294 = 3647 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:15 (Pym 117, 5588). -/
def v1_295 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Samekh, .Yod, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Alef, .Bet, .Vav, .Tav, .Yod],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 117 ∧ verseTotal .Hebrew v1_295 = 5588 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:16 (Pym 39, 941). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 39 ∧ verseTotal .Hebrew v1_296 = 941 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:17 (Pym 97, 4730). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Tav, .Bet],
    [.Lamed, .Het, .Resh, .PeFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Alef, .Lamed, .He, .Yod],
    [.Gimel, .Vav, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Ayin, .Mem, .MemFinal],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 97 ∧ verseTotal .Hebrew v1_297 = 4730 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:18 (Pym 66, 3740). -/
def v1_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Lamed, .Yod, .Resh, .Alef, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 66 ∧ verseTotal .Hebrew v1_298 = 3740 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:19 (Pym 43, 1962). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 43 ∧ verseTotal .Hebrew v1_299 = 1962 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:20 (Pym 51, 2563). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 51 ∧ verseTotal .Hebrew v1_300 = 2563 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:21 (Pym 99, 5098). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Yod, .Kaf, .Het, .Dalet],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Vav, .Nun, .Gimel, .Yod, .Dalet],
    [.Vav, .Shin, .Resh],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Bet, .Shin, .Tav],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Mem, .Yod, .Tsadi, .Yod, .Alef, .Vav],
    [.Mem, .Ayin, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.He, .Pe, .Yod, .Lamed, .He, .Vav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 99 ∧ verseTotal .Hebrew v1_301 = 5098 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:22 (Pym 64, 3626). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Vav, .Yod, .Nun, .He, .Lamed, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 64 ∧ verseTotal .Hebrew v1_302 = 3626 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:23 (Pym 74, 2921). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Mem, .Gimel, .Dalet, .Nun, .Vav, .Tav],
    [.Lamed, .Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Shin, .Alef],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 74 ∧ verseTotal .Hebrew v1_303 = 2921 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:24 (Pym 53, 2865). -/
def v1_304 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Het, .Lamed, .He],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Mem, .Vav, .Pe, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 53 ∧ verseTotal .Hebrew v1_304 = 2865 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:25 (Pym 56, 1932). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Shin, .Yod, .Bet],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .He],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Qof, .Tsadi, .PeFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 56 ∧ verseTotal .Hebrew v1_305 = 1932 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:26 (Pym 61, 1977). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Gimel, .Bet, .He],
    [.Lamed, .Bet, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .Tsadi, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 61 ∧ verseTotal .Hebrew v1_306 = 1977 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:27 (Pym 81, 3640). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Zayin, .He, .Bet],
    [.Vav, .Lamed, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Lamed, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Dalet, .He]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 81 ∧ verseTotal .Hebrew v1_307 = 3640 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:28 (Pym 56, 4487). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Samekh, .Kaf, .Nun, .Vav, .Tav],
    [.Lamed, .Tav, .Bet, .Vav, .Alef, .Tav],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Alef, .Resh, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Vav, .Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh, .Vav, .Tav]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 56 ∧ verseTotal .Hebrew v1_308 = 4487 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:29 (Pym 46, 3044). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Vav, .Mem, .Qof, .Nun, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Lamed, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Kaf, .Vav, .Shin],
    [.Resh, .Bet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 46 ∧ verseTotal .Hebrew v1_309 = 3044 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:30 (Pym 78, 3614). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Samekh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Mem, .Yod, .Mem, .Yod],
    [.Gimel, .Yod, .Het, .Vav, .NunFinal],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .Yod, .Shin, .Resh, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Mem, .Ayin, .Resh, .Bet, .He],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Tsadi, .Lamed, .Het],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He, .Vav]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 78 ∧ verseTotal .Hebrew v1_310 = 3614 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:31 (Pym 72, 4554). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Bet, .Mem, .Lamed, .Yod, .Tsadi, .Yod],
    [.Shin, .Resh, .Yod],
    [.Bet, .Bet, .Lamed],
    [.He, .Mem, .Shin, .Lamed, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.He, .Mem, .Vav, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Samekh, .Vav, .Tav, .Vav],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Lamed, .Bet, .Bet, .Vav]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 72 ∧ verseTotal .Hebrew v1_311 = 4554 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:32 (Pym 72, 3493). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Het, .Samekh, .Dalet, .Yod, .Vav],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Bet, .Het, .Zayin, .Vav, .NunFinal],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 72 ∧ verseTotal .Hebrew v1_312 = 3493 := ⟨rfl, rfl⟩

/-- 2 Chronicles 32:33 (Pym 92, 5168). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Mem, .Ayin, .Lamed, .He],
    [.Qof, .Bet, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Mem, .Vav, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 92 ∧ verseTotal .Hebrew v1_313 = 5168 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:1 (Pym 45, 4016). -/
def v1_314 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 45 ∧ verseTotal .Hebrew v1_314 = 4016 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:2 (Pym 52, 3628). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 52 ∧ verseTotal .Hebrew v1_315 = 3628 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:3 (Pym 82, 6371). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .TsadiFinal],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Shin, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 82 ∧ verseTotal .Hebrew v1_316 = 6371 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:4 (Pym 47, 2878). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .He],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 47 ∧ verseTotal .Hebrew v1_317 = 2878 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:5 (Pym 37, 2953). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Tav, .Yod],
    [.Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 37 ∧ verseTotal .Hebrew v1_318 = 2953 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:6 (Pym 81, 4399). -/
def v1_319 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Bet, .Alef, .Shin],
    [.Bet, .Gimel, .Yod],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Vav, .Ayin, .Vav, .Nun, .NunFinal],
    [.Vav, .Nun, .Het, .Shin],
    [.Vav, .Kaf, .Shin, .PeFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Bet],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav, .Nun, .Yod],
    [.He, .Resh, .Bet, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Vav]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 81 ∧ verseTotal .Hebrew v1_319 = 4399 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:7 (Pym 106, 8182). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Samekh, .Lamed],
    [.He, .Samekh, .Mem, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Ayin, .Yod, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 106 ∧ verseTotal .Hebrew v1_320 = 8182 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:8 (Pym 102, 8329). -/
def v1_321 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Resh, .Qof],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Vav, .He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 102 ∧ verseTotal .Hebrew v1_321 = 8329 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:9 (Pym 64, 5125). -/
def v1_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Ayin],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 64 ∧ verseTotal .Hebrew v1_322 = 5125 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:10 (Pym 30, 1287). -/
def v1_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 30 ∧ verseTotal .Hebrew v1_323 = 1287 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:11 (Pym 76, 4507). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Het, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .Nun, .Het, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 76 ∧ verseTotal .Hebrew v1_324 = 4507 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:12 (Pym 46, 1895). -/
def v1_325 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .He, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Het, .Lamed, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Nun, .Ayin],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 46 ∧ verseTotal .Hebrew v1_325 = 1895 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:13 (Pym 70, 4716). -/
def v1_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Tav, .Het, .Nun, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .He, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Mem, .Nun, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 70 ∧ verseTotal .Hebrew v1_326 = 4716 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:14 (Pym 105, 4499). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .He],
    [.Het, .Vav, .Mem, .He],
    [.Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Ayin, .Resh, .Bet, .He],
    [.Lamed, .Gimel, .Yod, .Het, .Vav, .NunFinal],
    [.Bet, .Nun, .Het, .Lamed],
    [.Vav, .Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Dalet, .Gimel, .Yod, .MemFinal],
    [.Vav, .Samekh, .Bet, .Bet],
    [.Lamed, .Ayin, .Pe, .Lamed],
    [.Vav, .Yod, .Gimel, .Bet, .Yod, .He, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 105 ∧ verseTotal .Hebrew v1_327 = 4499 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:15 (Pym 76, 5124). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Nun, .Kaf, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Mem, .Lamed],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Bet, .He, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Het, .Vav, .Tsadi, .He],
    [.Lamed, .Ayin, .Yod, .Resh]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 76 ∧ verseTotal .Hebrew v1_328 = 5124 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:16 (Pym 68, 3030). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Ayin, .Bet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 68 ∧ verseTotal .Hebrew v1_329 = 3030 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:17 (Pym 32, 1192). -/
def v1_330 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Bet, .Bet, .Mem, .Vav, .Tav],
    [.Resh, .Qof],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 32 ∧ verseTotal .Hebrew v1_330 = 1192 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:18 (Pym 80, 4879). -/
def v1_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Tav, .Pe, .Lamed, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Dalet, .Bet, .Resh, .Yod],
    [.He, .Het, .Zayin, .Yod, .MemFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 80 ∧ verseTotal .Hebrew v1_331 = 4879 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:19 (Pym 93, 6084). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Lamed, .Tav, .Vav],
    [.Vav, .He, .Ayin, .Tav, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Vav, .Mem, .Ayin, .Lamed, .Vav],
    [.Vav, .He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Bet, .He, .MemFinal],
    [.Bet, .Mem, .Vav, .Tav],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .Nun, .Ayin, .Vav],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Vav, .Zayin, .Yod]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 93 ∧ verseTotal .Hebrew v1_332 = 6084 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:20 (Pym 44, 3094). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Mem, .Nun, .Shin, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 44 ∧ verseTotal .Hebrew v1_333 = 3094 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:21 (Pym 43, 3812). -/
def v1_334 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 43 ∧ verseTotal .Hebrew v1_334 = 3812 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:22 (Pym 69, 3996). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Pe, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Zayin, .Bet, .Het],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .MemFinal]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 69 ∧ verseTotal .Hebrew v1_335 = 3996 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:23 (Pym 46, 1739). -/
def v1_336 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Kaf, .Nun, .Ayin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .He, .Kaf, .Nun, .Ayin],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.He, .Resh, .Bet, .He],
    [.Alef, .Shin, .Mem, .He]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 46 ∧ verseTotal .Hebrew v1_336 = 1739 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:24 (Pym 27, 1727). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 27 ∧ verseTotal .Hebrew v1_337 = 1727 := ⟨rfl, rfl⟩

/-- 2 Chronicles 33:25 (Pym 59, 3989). -/
def v1_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 59 ∧ verseTotal .Hebrew v1_338 = 3989 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:1 (Pym 45, 3417). -/
def v1_339 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 45 ∧ verseTotal .Hebrew v1_339 = 3417 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:2 (Pym 49, 2204). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Samekh, .Resh],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 49 ∧ verseTotal .Hebrew v1_340 = 2204 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:3 (Pym 111, 6982). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Mem, .Vav, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Nun, .Ayin, .Resh],
    [.He, .Het, .Lamed],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Bet, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.He, .Het, .Lamed],
    [.Lamed, .Tet, .He, .Resh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 111 ∧ verseTotal .Hebrew v1_341 = 6982 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:4 (Pym 102, 5880). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Tav, .Tsadi, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Gimel, .Dalet, .Ayin],
    [.Vav, .He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Samekh, .Kaf, .Vav, .Tav],
    [.Shin, .Bet, .Resh],
    [.Vav, .He, .Dalet, .Qof],
    [.Vav, .Yod, .Zayin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 102 ∧ verseTotal .Hebrew v1_342 = 5880 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:5 (Pym 45, 3584). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Resh, .PeFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .He, .Resh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 45 ∧ verseTotal .Hebrew v1_343 = 3584 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:6 (Pym 41, 2880). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Bet, .He, .Resh],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 41 ∧ verseTotal .Hebrew v1_344 = 2880 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:7 (Pym 71, 5682). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Tav, .Tav],
    [.Lamed, .He, .Dalet, .Qof],
    [.Vav, .Kaf, .Lamed],
    [.He, .Het, .Mem, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 71 ∧ verseTotal .Hebrew v1_345 = 5682 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:8 (Pym 101, 7643). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Lamed, .Tet, .He, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Shin, .Pe, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Tsadi, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .He, .Vav],
    [.Shin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Alef, .Het],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Het, .Zayin],
    [.He, .Mem, .Zayin, .Kaf, .Yod, .Resh],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 101 ∧ verseTotal .Hebrew v1_346 = 7643 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:9 (Pym 118, 6899). -/
def v1_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Mem, .Vav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Pe, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 118 ∧ verseTotal .Hebrew v1_347 = 6899 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:10 (Pym 80, 5218). -/
def v1_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Mem, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Vav, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .Vav, .Qof],
    [.Vav, .Lamed, .Het, .Zayin, .Qof],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 80 ∧ verseTotal .Hebrew v1_348 = 5218 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:11 (Pym 73, 5849). -/
def v1_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Qof, .Nun, .Vav, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.Mem, .Het, .Tsadi, .Bet],
    [.Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Bet, .Resh, .Vav, .Tav],
    [.Vav, .Lamed, .Qof, .Resh, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 73 ∧ verseTotal .Hebrew v1_349 = 5849 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:12 (Pym 104, 5058). -/
def v1_350 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Yod, .Het, .Tav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .He, .Tav, .Yod, .MemFinal],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Shin, .Yod, .Resh]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 104 ∧ verseTotal .Hebrew v1_350 = 5058 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:13 (Pym 65, 2988). -/
def v1_351 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Samekh, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Tsadi, .Het, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Ayin, .Bet, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Bet, .Vav, .Dalet, .He],
    [.Vav, .Mem, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Samekh, .Vav, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 65 ∧ verseTotal .Hebrew v1_351 = 2988 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:14 (Pym 58, 3722). -/
def v1_352 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Mem, .Vav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Alef],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 58 ∧ verseTotal .Hebrew v1_352 = 3722 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:15 (Pym 67, 5133). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Pe, .NunFinal]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 67 ∧ verseTotal .Hebrew v1_353 = 5133 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:16 (Pym 61, 4330). -/
def v1_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Pe, .NunFinal],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 61 ∧ verseTotal .Hebrew v1_354 = 4330 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:17 (Pym 58, 3127). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav, .He, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.He, .Mem, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Ayin, .Vav, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 58 ∧ verseTotal .Hebrew v1_355 = 3127 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:18 (Pym 56, 3334). -/
def v1_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Samekh, .Pe, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Vav],
    [.Shin, .Pe, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 56 ∧ verseTotal .Hebrew v1_356 = 3334 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:19 (Pym 35, 2601). -/
def v1_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 35 ∧ verseTotal .Hebrew v1_357 = 2601 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:20 (Pym 72, 4903). -/
def v1_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .He],
    [.Ayin, .Bet, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 72 ∧ verseTotal .Hebrew v1_358 = 4903 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:21 (Pym 129, 9284). -/
def v1_359 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.He, .Nun, .Shin, .Alef, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Het, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Kaf, .He],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 129 ∧ verseTotal .Hebrew v1_359 = 9284 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:22 (Pym 94, 6374). -/
def v1_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Dalet, .He],
    [.He, .Nun, .Bet, .Yod, .Alef, .He],
    [.Alef, .Shin, .Tav],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Tav, .Vav, .Qof, .He, .Tav],
    [.Bet, .NunFinal],
    [.Het, .Samekh, .Resh, .He],
    [.Shin, .Vav, .Mem, .Resh],
    [.He, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Alef],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Mem, .Shin, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Zayin, .Alef, .Tav]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 94 ∧ verseTotal .Hebrew v1_360 = 6374 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:23 (Pym 47, 3530). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 47 ∧ verseTotal .Hebrew v1_361 = 3530 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:24 (Pym 80, 4758). -/
def v1_362 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Lamed, .Vav, .Tav],
    [.He, .Kaf, .Tav, .Vav, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 80 ∧ verseTotal .Hebrew v1_362 = 4758 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:25 (Pym 76, 5079). -/
def v1_363 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Tet, .Yod, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Kaf, .Ayin, .Yod, .Samekh, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .Tav, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 76 ∧ verseTotal .Hebrew v1_363 = 5079 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:26 (Pym 71, 4699). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 71 ∧ verseTotal .Hebrew v1_364 = 4699 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:27 (Pym 101, 6620). -/
def v1_365 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Resh, .KafFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Tav, .Kaf, .Nun, .Ayin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .Vav],
    [.Vav, .Tav, .Kaf, .Nun, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Tav, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Vav, .Tav, .Bet, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 101 ∧ verseTotal .Hebrew v1_365 = 6620 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:28 (Pym 98, 6066). -/
def v1_366 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Samekh, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Tav],
    [.Alef, .Lamed],
    [.Qof, .Bet, .Resh, .Tav, .Yod, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 98 ∧ verseTotal .Hebrew v1_366 = 6066 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:29 (Pym 34, 1846). -/
def v1_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 34 ∧ verseTotal .Hebrew v1_367 = 1846 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:30 (Pym 107, 5366). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Samekh, .Pe, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 107 ∧ verseTotal .Hebrew v1_368 = 5366 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:31 (Pym 120, 8758). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Shin, .Mem, .Vav, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Dalet, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 120 ∧ verseTotal .Hebrew v1_369 = 8758 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:32 (Pym 63, 4041). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 63 ∧ verseTotal .Hebrew v1_370 = 4041 := ⟨rfl, rfl⟩

/-- 2 Chronicles 34:33 (Pym 110, 6984). -/
def v1_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Bet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 110 ∧ verseTotal .Hebrew v1_371 = 6984 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:1 (Pym 54, 3756). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 54 ∧ verseTotal .Hebrew v1_372 = 3756 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:2 (Pym 39, 2507). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 39 ∧ verseTotal .Hebrew v1_373 = 2507 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:3 (Pym 121, 8393). -/
def v1_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Mem, .Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Qof, .Dalet, .Vav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Shin, .Alef],
    [.Bet, .Kaf, .Tav, .PeFinal],
    [.Ayin, .Tav, .He],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 121 ∧ verseTotal .Hebrew v1_374 = 8393 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:4 (Pym 56, 3670). -/
def v1_375 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Vav, .Nun, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Tav, .Bet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Mem, .Kaf, .Tav, .Bet],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 56 ∧ verseTotal .Hebrew v1_375 = 3670 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:5 (Pym 50, 3268). -/
def v1_376 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet, .Vav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Lamed, .Pe, .Lamed, .Gimel, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Het, .Lamed, .Qof, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 50 ∧ verseTotal .Hebrew v1_376 = 3268 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:6 (Pym 47, 2928). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet, .Vav],
    [.He, .Pe, .Samekh, .Het],
    [.Vav, .He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 47 ∧ verseTotal .Hebrew v1_377 = 2928 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:7 (Pym 88, 5449). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.Lamed, .Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Lamed, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Resh, .Kaf, .Vav, .Shin],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 88 ∧ verseTotal .Hebrew v1_378 = 5449 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:8 (Pym 101, 5831). -/
def v1_379 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Lamed, .Nun, .Dalet, .Bet, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Nun, .Gimel, .Yod, .Dalet, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Bet, .Qof, .Resh],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 101 ∧ verseTotal .Hebrew v1_379 = 5831 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:9 (Pym 88, 4869). -/
def v1_380 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Vav, .Nun, .Nun, .Yod, .He, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.Vav, .Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Het, .Shin, .Bet, .Yod, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Shin, .Resh, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 88 ∧ verseTotal .Hebrew v1_380 = 4869 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:10 (Pym 53, 2566). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Vav, .NunFinal],
    [.He, .Ayin, .Bet, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .MemFinal],
    [.Kaf, .Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 53 ∧ verseTotal .Hebrew v1_381 = 2566 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:11 (Pym 39, 1631). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.He, .Pe, .Samekh, .Het],
    [.Vav, .Yod, .Zayin, .Resh, .Qof, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Pe, .Shin, .Yod, .Tet, .Yod, .MemFinal]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 39 ∧ verseTotal .Hebrew v1_382 = 1631 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:12 (Pym 66, 4865). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Yod, .Resh, .Vav],
    [.He, .Ayin, .Lamed, .He],
    [.Lamed, .Tav, .Tav, .MemFinal],
    [.Lamed, .Mem, .Pe, .Lamed, .Gimel, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Qof, .Resh]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 66 ∧ verseTotal .Hebrew v1_383 = 4865 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:13 (Pym 64, 3933). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Shin, .Lamed, .Vav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Alef, .Shin],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Bet, .Samekh, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Lamed, .Het, .Vav, .Tav],
    [.Vav, .Yod, .Resh, .Yod, .Tsadi, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 64 ∧ verseTotal .Hebrew v1_384 = 3933 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:14 (Pym 86, 2641). -/
def v1_385 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .He, .Het, .Lamed, .Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 86 ∧ verseTotal .Hebrew v1_385 = 2641 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:15 (Pym 106, 5979). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Mem, .Dalet, .MemFinal],
    [.Kaf, .Mem, .Tsadi, .Vav, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.Vav, .He, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Dalet, .Tav, .Vav, .NunFinal],
    [.Het, .Vav, .Zayin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Samekh, .Vav, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 106 ∧ verseTotal .Hebrew v1_386 = 5979 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:16 (Pym 68, 4263). -/
def v1_387 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Vav, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 68 ∧ verseTotal .Hebrew v1_387 = 4263 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:17 (Pym 51, 4109). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 51 ∧ verseTotal .Hebrew v1_388 = 4109 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:18 (Pym 111, 6221). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .He],
    [.Pe, .Samekh, .Het],
    [.Kaf, .Mem, .He, .Vav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Mem, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Pe, .Samekh, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Vav, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 111 ∧ verseTotal .Hebrew v1_389 = 6221 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:19 (Pym 36, 2786). -/
def v1_390 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Nun, .Ayin, .Shin, .He],
    [.He, .Pe, .Samekh, .Het],
    [.He, .Zayin, .He]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 36 ∧ verseTotal .Hebrew v1_390 = 2786 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:20 (Pym 75, 5725). -/
def v1_391 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Ayin, .Lamed, .He],
    [.Nun, .Kaf, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Kaf, .Resh, .Kaf, .Mem, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 75 ∧ verseTotal .Hebrew v1_391 = 5725 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:21 (Pym 101, 4787). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Bet, .He, .Lamed, .Nun, .Yod],
    [.Het, .Dalet, .Lamed],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Het, .Yod, .Tav, .KafFinal]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 101 ∧ verseTotal .Hebrew v1_392 = 4787 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:22 (Pym 75, 3407). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Samekh, .Bet],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Vav],
    [.He, .Tav, .Het, .Pe, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Kaf, .Vav],
    [.Mem, .Pe, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Bet, .Qof, .Ayin, .Tav],
    [.Mem, .Gimel, .Dalet, .Vav]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 75 ∧ verseTotal .Hebrew v1_393 = 3407 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:23 (Pym 53, 2304). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Vav],
    [.He, .Yod, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Ayin, .Bet, .Yod, .Resh, .Vav, .Nun, .Yod],
    [.Kaf, .Yod],
    [.He, .Het, .Lamed, .Yod, .Tav, .Yod],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 53 ∧ verseTotal .Hebrew v1_394 = 2304 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:24 (Pym 108, 6496). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Yod, .Resh, .He, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Vav, .Yod, .Resh, .Kaf, .Yod, .Bet, .He, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Kaf, .Bet],
    [.He, .Mem, .Shin, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Vav, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Qof, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Tav, .Alef, .Bet, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 108 ∧ verseTotal .Hebrew v1_395 = 6496 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:25 (Pym 96, 6441). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Nun, .NunFinal],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Resh, .Vav, .Tav],
    [.Bet, .Qof, .Yod, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Vav, .MemFinal],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Nun, .Vav, .Tav]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 96 ∧ verseTotal .Hebrew v1_396 = 6441 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:26 (Pym 34, 2740). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Het, .Samekh, .Dalet, .Yod, .Vav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 34 ∧ verseTotal .Hebrew v1_397 = 2740 := ⟨rfl, rfl⟩

/-- 2 Chronicles 35:27 (Pym 50, 2844). -/
def v1_398 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .Vav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 50 ∧ verseTotal .Hebrew v1_398 = 2844 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:1 (Pym 49, 2900). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 49 ∧ verseTotal .Hebrew v1_399 = 2900 := ⟨rfl, rfl⟩
