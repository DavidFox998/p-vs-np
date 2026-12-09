/-!
# The Tapestry — Tanakh 01-Gen, part 1 of 4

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


/-- Genesis 1:1 (Pym 28, 2701). -/
def v0_0 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Bet, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 28 ∧ verseTotal .Hebrew v0_0 = 2701 := ⟨rfl, rfl⟩

/-- Genesis 1:2 (Pym 52, 3546). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.He, .Yod, .Tav, .He],
    [.Tav, .He, .Vav],
    [.Vav, .Bet, .He, .Vav],
    [.Vav, .Het, .Shin, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tav, .He, .Vav, .MemFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Resh, .Het, .Pe, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 52 ∧ verseTotal .Hebrew v0_1 = 3546 := ⟨rfl, rfl⟩

/-- Genesis 1:3 (Pym 23, 813). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Yod],
    [.Alef, .Vav, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Vav, .Resh]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 23 ∧ verseTotal .Hebrew v0_2 = 813 := ⟨rfl, rfl⟩

/-- Genesis 1:4 (Pym 45, 1776). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Vav, .Yod, .Bet, .Dalet, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Alef, .Vav, .Resh],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Het, .Shin, .KafFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 45 ∧ verseTotal .Hebrew v0_3 = 1776 := ⟨rfl, rfl⟩

/-- Genesis 1:5 (Pym 49, 2141). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Het, .Shin, .KafFinal],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Qof, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 49 ∧ verseTotal .Hebrew v0_4 = 2141 := ⟨rfl, rfl⟩

/-- Genesis 1:6 (Pym 44, 1660). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Yod],
    [.Resh, .Qof, .Yod, .Ayin],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Bet, .Dalet, .Yod, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 44 ∧ verseTotal .Hebrew v0_5 = 1660 := ⟨rfl, rfl⟩

/-- Genesis 1:7 (Pym 65, 4541). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Qof, .Yod, .Ayin],
    [.Vav, .Yod, .Bet, .Dalet, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Resh, .Qof, .Yod, .Ayin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Resh, .Qof, .Yod, .Ayin],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 65 ∧ verseTotal .Hebrew v0_6 = 4541 := ⟨rfl, rfl⟩

/-- Genesis 1:8 (Pym 39, 2255). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Resh, .Qof, .Yod, .Ayin],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Qof, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Shin, .Nun, .Yod]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 39 ∧ verseTotal .Hebrew v0_7 = 2255 := ⟨rfl, rfl⟩

/-- Genesis 1:9 (Pym 52, 3068). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Tav, .Resh, .Alef, .He],
    [.He, .Yod, .Bet, .Shin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 52 ∧ verseTotal .Hebrew v0_8 = 3068 := ⟨rfl, rfl⟩

/-- Genesis 1:10 (Pym 49, 2074). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod, .Bet, .Shin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Mem, .Qof, .Vav, .He],
    [.He, .Mem, .Yod, .MemFinal],
    [.Qof, .Resh, .Alef],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 49 ∧ verseTotal .Hebrew v0_9 = 2074 := ⟨rfl, rfl⟩

/-- Genesis 1:11 (Pym 69, 5165). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Dalet, .Shin, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .Shin, .Alef],
    [.Ayin, .Shin, .Bet],
    [.Mem, .Zayin, .Resh, .Yod, .Ayin],
    [.Zayin, .Resh, .Ayin],
    [.Ayin, .TsadiFinal],
    [.Pe, .Resh, .Yod],
    [.Ayin, .Shin, .He],
    [.Pe, .Resh, .Yod],
    [.Lamed, .Mem, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 69 ∧ verseTotal .Hebrew v0_10 = 5165 := ⟨rfl, rfl⟩

/-- Genesis 1:12 (Pym 67, 4335). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Vav, .Tsadi, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .Shin, .Alef],
    [.Ayin, .Shin, .Bet],
    [.Mem, .Zayin, .Resh, .Yod, .Ayin],
    [.Zayin, .Resh, .Ayin],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Ayin, .TsadiFinal],
    [.Ayin, .Shin, .He],
    [.Pe, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Bet, .Vav],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 67 ∧ verseTotal .Hebrew v0_11 = 4335 := ⟨rfl, rfl⟩

/-- Genesis 1:13 (Pym 22, 1342). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Qof, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Shin, .Lamed, .Yod, .Shin, .Yod]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 22 ∧ verseTotal .Hebrew v0_12 = 1342 := ⟨rfl, rfl⟩

/-- Genesis 1:14 (Pym 76, 3744). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Yod],
    [.Mem, .Alef, .Resh, .Tav],
    [.Bet, .Resh, .Qof, .Yod, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Dalet, .Yod, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Tav, .Tav],
    [.Vav, .Lamed, .Mem, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 76 ∧ verseTotal .Hebrew v0_13 = 3744 := ⟨rfl, rfl⟩

/-- Genesis 1:15 (Pym 37, 2224). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Mem, .Alef, .Vav, .Resh, .Tav],
    [.Bet, .Resh, .Qof, .Yod, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .Alef, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 37 ∧ verseTotal .Hebrew v0_14 = 2224 := ⟨rfl, rfl⟩

/-- Genesis 1:16 (Pym 79, 5820). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Mem, .Alef, .Resh, .Tav],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Alef, .Vav, .Resh],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Lamed, .Mem, .Mem, .Shin, .Lamed, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Alef, .Vav, .Resh],
    [.He, .Qof, .Tet, .NunFinal],
    [.Lamed, .Mem, .Mem, .Shin, .Lamed, .Tav],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 79 ∧ verseTotal .Hebrew v0_15 = 5820 := ⟨rfl, rfl⟩

/-- Genesis 1:17 (Pym 33, 2412). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Resh, .Qof, .Yod, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .Alef, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 33 ∧ verseTotal .Hebrew v0_16 = 2412 := ⟨rfl, rfl⟩

/-- Genesis 1:18 (Pym 51, 1659). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Shin, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Lamed, .He, .Bet, .Dalet, .Yod, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Alef, .Vav, .Resh],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Het, .Shin, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 51 ∧ verseTotal .Hebrew v0_17 = 1659 := ⟨rfl, rfl⟩

/-- Genesis 1:19 (Pym 22, 984). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Qof, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Resh, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 22 ∧ verseTotal .Hebrew v0_18 = 984 := ⟨rfl, rfl⟩

/-- Genesis 1:20 (Pym 57, 3906). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh, .Tsadi, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Shin, .Resh, .TsadiFinal],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.Vav, .Ayin, .Vav, .PeFinal],
    [.Yod, .Ayin, .Vav, .Pe, .PeFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Resh, .Qof, .Yod, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 57 ∧ verseTotal .Hebrew v0_19 = 3906 := ⟨rfl, rfl⟩

/-- Genesis 1:21 (Pym 89, 5834). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tav, .Nun, .Yod, .Nun, .MemFinal],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.He, .Het, .Yod, .He],
    [.He, .Resh, .Mem, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Resh, .Tsadi, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.Kaf, .Nun, .PeFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 89 ∧ verseTotal .Hebrew v0_20 = 5834 := ⟨rfl, rfl⟩

/-- Genesis 1:22 (Pym 52, 2889). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Vav, .PeFinal],
    [.Yod, .Resh, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 52 ∧ verseTotal .Hebrew v0_21 = 2889 := ⟨rfl, rfl⟩

/-- Genesis 1:23 (Pym 22, 1060). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Qof, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Het, .Mem, .Yod, .Shin, .Yod]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 22 ∧ verseTotal .Hebrew v0_22 = 1060 := ⟨rfl, rfl⟩

/-- Genesis 1:24 (Pym 56, 3279). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Vav, .Tsadi, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Bet, .He, .Mem, .He],
    [.Vav, .Resh, .Mem, .Shin],
    [.Vav, .Het, .Yod, .Tav, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 56 ∧ verseTotal .Hebrew v0_23 = 3279 := ⟨rfl, rfl⟩

/-- Genesis 1:25 (Pym 69, 3864). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Mem, .Shin],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 69 ∧ verseTotal .Hebrew v0_24 = 3864 := ⟨rfl, rfl⟩

/-- Genesis 1:26 (Pym 84, 4764). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Ayin, .Shin, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Tsadi, .Lamed, .Mem, .Nun, .Vav],
    [.Kaf, .Dalet, .Mem, .Vav, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Bet, .Dalet, .Gimel, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Resh, .Mem, .Shin],
    [.He, .Resh, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 84 ∧ verseTotal .Hebrew v0_25 = 4764 := ⟨rfl, rfl⟩

/-- Genesis 1:27 (Pym 50, 2816). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Tsadi, .Lamed, .Mem, .Vav],
    [.Bet, .Tsadi, .Lamed, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Resh, .Alef],
    [.Alef, .Tav, .Vav],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Nun, .Qof, .Bet, .He],
    [.Bet, .Resh, .Alef],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 50 ∧ verseTotal .Hebrew v0_26 = 2816 := ⟨rfl, rfl⟩

/-- Genesis 1:28 (Pym 88, 5457). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Pe, .Resh, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Bet, .Shin, .He],
    [.Vav, .Resh, .Dalet, .Vav],
    [.Bet, .Dalet, .Gimel, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Yod, .He],
    [.He, .Resh, .Mem, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 88 ∧ verseTotal .Hebrew v0_27 = 5457 := ⟨rfl, rfl⟩

/-- Genesis 1:29 (Pym 83, 6158). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.Zayin, .Resh, .Ayin],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Pe, .Resh, .Yod],
    [.Ayin, .TsadiFinal],
    [.Zayin, .Resh, .Ayin],
    [.Zayin, .Resh, .Ayin],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 83 ∧ verseTotal .Hebrew v0_28 = 6158 := ⟨rfl, rfl⟩

/-- Genesis 1:30 (Pym 69, 4747). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Resh, .Vav, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Resh, .Qof],
    [.Ayin, .Shin, .Bet],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 69 ∧ verseTotal .Hebrew v0_29 = 4747 := ⟨rfl, rfl⟩

/-- Genesis 1:31 (Pym 50, 3065). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .He, .Nun, .He],
    [.Tet, .Vav, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Qof, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Shin, .Yod]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 50 ∧ verseTotal .Hebrew v0_30 = 3065 := ⟨rfl, rfl⟩

/-- Genesis 2:1 (Pym 22, 958). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 22 ∧ verseTotal .Hebrew v0_31 = 958 := ⟨rfl, rfl⟩

/-- Genesis 2:2 (Pym 61, 4616). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 61 ∧ verseTotal .Hebrew v0_32 = 4616 := ⟨rfl, rfl⟩

/-- Genesis 2:3 (Pym 61, 4928). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Vav],
    [.Shin, .Bet, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 61 ∧ verseTotal .Hebrew v0_33 = 4928 := ⟨rfl, rfl⟩

/-- Genesis 2:4 (Pym 50, 3462). -/
def v0_34 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .He, .Bet, .Resh, .Alef, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 50 ∧ verseTotal .Hebrew v0_34 = 3462 := ⟨rfl, rfl⟩

/-- Genesis 2:5 (Pym 80, 3906). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Yod, .Het],
    [.He, .Shin, .Dalet, .He],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.He, .Shin, .Dalet, .He],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Tsadi, .Mem, .Het],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Mem, .Tet, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 80 ∧ verseTotal .Hebrew v0_35 = 3906 := ⟨rfl, rfl⟩

/-- Genesis 2:6 (Pym 30, 1574). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet],
    [.Yod, .Ayin, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Shin, .Qof, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 30 ∧ verseTotal .Hebrew v0_36 = 1574 := ⟨rfl, rfl⟩

/-- Genesis 2:7 (Pym 62, 2999). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tsadi, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Pe, .Resh],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Yod, .Pe, .Het],
    [.Bet, .Alef, .Pe, .Yod, .Vav],
    [.Nun, .Shin, .Mem, .Tav],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Het, .Yod, .He]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 62 ∧ verseTotal .Hebrew v0_37 = 2999 := ⟨rfl, rfl⟩

/-- Genesis 2:8 (Pym 41, 2518). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Gimel, .NunFinal],
    [.Bet, .Ayin, .Dalet, .NunFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Resh]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 41 ∧ verseTotal .Hebrew v0_38 = 2518 := ⟨rfl, rfl⟩

/-- Genesis 2:9 (Pym 71, 2806). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Mem, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Nun, .Het, .Mem, .Dalet],
    [.Lamed, .Mem, .Resh, .Alef, .He],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Ayin, .TsadiFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Gimel, .NunFinal],
    [.Vav, .Ayin, .TsadiFinal],
    [.He, .Dalet, .Ayin, .Tav],
    [.Tet, .Vav, .Bet],
    [.Vav, .Resh, .Ayin]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 71 ∧ verseTotal .Hebrew v0_39 = 2806 := ⟨rfl, rfl⟩

/-- Genesis 2:10 (Pym 45, 3391). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Nun, .He, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Ayin, .Dalet, .NunFinal],
    [.Lamed, .He, .Shin, .Qof, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Gimel, .NunFinal],
    [.Vav, .Mem, .Shin, .MemFinal],
    [.Yod, .Pe, .Resh, .Dalet],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 45 ∧ verseTotal .Hebrew v0_40 = 3391 := ⟨rfl, rfl⟩

/-- Genesis 2:11 (Pym 40, 2551). -/
def v0_41 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Pe, .Yod, .Shin, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.He, .Samekh, .Bet, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Vav, .Yod, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.He, .Zayin, .He, .Bet]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 40 ∧ verseTotal .Hebrew v0_41 = 2551 := ⟨rfl, rfl⟩

/-- Genesis 2:12 (Pym 30, 1148). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Vav, .Alef],
    [.Tet, .Vav, .Bet],
    [.Shin, .MemFinal],
    [.He, .Bet, .Dalet, .Lamed, .Het],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.He, .Shin, .He, .MemFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 30 ∧ verseTotal .Hebrew v0_42 = 1148 := ⟨rfl, rfl⟩

/-- Genesis 2:13 (Pym 34, 2203). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.He, .Nun, .He, .Resh],
    [.He, .Shin, .Nun, .Yod],
    [.Gimel, .Yod, .Het, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.He, .Samekh, .Vav, .Bet, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Vav, .Shin]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 34 ∧ verseTotal .Hebrew v0_43 = 2203 := ⟨rfl, rfl⟩

/-- Genesis 2:14 (Pym 49, 3781). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.He, .Nun, .He, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Het, .Dalet, .Qof, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .He, .Lamed, .KafFinal],
    [.Qof, .Dalet, .Mem, .Tav],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .He, .Nun, .He, .Resh],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.He, .Vav, .Alef],
    [.Pe, .Resh, .Tav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 49 ∧ verseTotal .Hebrew v0_44 = 3781 := ⟨rfl, rfl⟩

/-- Genesis 2:15 (Pym 42, 1643). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .He, .Vav],
    [.Bet, .Gimel, .NunFinal],
    [.Ayin, .Dalet, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .He],
    [.Vav, .Lamed, .Shin, .Mem, .Resh, .He]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 42 ∧ verseTotal .Hebrew v0_45 = 1643 := ⟨rfl, rfl⟩

/-- Genesis 2:16 (Pym 38, 1455). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.He, .Gimel, .NunFinal],
    [.Alef, .Kaf, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 38 ∧ verseTotal .Hebrew v0_46 = 1455 := ⟨rfl, rfl⟩

/-- Genesis 2:17 (Pym 45, 3183). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .TsadiFinal],
    [.He, .Dalet, .Ayin, .Tav],
    [.Tet, .Vav, .Bet],
    [.Vav, .Resh, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Kaf, .Lamed, .KafFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 45 ∧ verseTotal .Hebrew v0_47 = 3183 := ⟨rfl, rfl⟩

/-- Genesis 2:18 (Pym 45, 1702). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.He, .Yod, .Vav, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Ayin, .Zayin, .Resh],
    [.Kaf, .Nun, .Gimel, .Dalet, .Vav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 45 ∧ verseTotal .Hebrew v0_48 = 1702 := ⟨rfl, rfl⟩

/-- Genesis 2:19 (Pym 93, 5247). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Mem, .He],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 93 ∧ verseTotal .Hebrew v0_49 = 5247 := ⟨rfl, rfl⟩

/-- Genesis 2:20 (Pym 60, 3258). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Lamed, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef],
    [.Ayin, .Zayin, .Resh],
    [.Kaf, .Nun, .Gimel, .Dalet, .Vav]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 60 ∧ verseTotal .Hebrew v0_50 = 3258 := ⟨rfl, rfl⟩

/-- Genesis 2:21 (Pym 56, 4236). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Resh, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Yod, .Shin, .NunFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Het, .Tav],
    [.Mem, .Tsadi, .Lamed, .Ayin, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.Bet, .Shin, .Resh],
    [.Tav, .Het, .Tav, .Nun, .He]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 56 ∧ verseTotal .Hebrew v0_51 = 4236 := ⟨rfl, rfl⟩

/-- Genesis 2:22 (Pym 46, 1996). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tsadi, .Lamed, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Bet, .Alef, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 46 ∧ verseTotal .Hebrew v0_52 = 1996 := ⟨rfl, rfl⟩

/-- Genesis 2:23 (Pym 57, 4407). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Ayin, .Tsadi, .MemFinal],
    [.Mem, .Ayin, .Tsadi, .Mem, .Yod],
    [.Vav, .Bet, .Shin, .Resh],
    [.Mem, .Bet, .Shin, .Resh, .Yod],
    [.Lamed, .Zayin, .Alef, .Tav],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Yod, .Shin],
    [.Lamed, .Qof, .Het, .He],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 57 ∧ verseTotal .Hebrew v0_53 = 4407 := ⟨rfl, rfl⟩

/-- Genesis 2:24 (Pym 43, 2837). -/
def v0_54 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Vav],
    [.Vav, .Dalet, .Bet, .Qof],
    [.Bet, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Shin, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 43 ∧ verseTotal .Hebrew v0_54 = 2837 := ⟨rfl, rfl⟩

/-- Genesis 2:25 (Pym 34, 2626). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Resh, .Vav, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Bet, .Shin, .Shin, .Vav]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 34 ∧ verseTotal .Hebrew v0_55 = 2626 := ⟨rfl, rfl⟩

/-- Genesis 3:1 (Pym 75, 4348). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Het, .Shin],
    [.He, .Yod, .He],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.He, .Gimel, .NunFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 75 ∧ verseTotal .Hebrew v0_56 = 4348 := ⟨rfl, rfl⟩

/-- Genesis 3:2 (Pym 28, 2001). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Nun, .Het, .Shin],
    [.Mem, .Pe, .Resh, .Yod],
    [.Ayin, .TsadiFinal],
    [.He, .Gimel, .NunFinal],
    [.Nun, .Alef, .Kaf, .Lamed]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 28 ∧ verseTotal .Hebrew v0_57 = 2001 := ⟨rfl, rfl⟩

/-- Genesis 3:3 (Pym 53, 3989). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Pe, .Resh, .Yod],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Gimel, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Ayin, .Vav],
    [.Bet, .Vav],
    [.Pe, .NunFinal],
    [.Tav, .Mem, .Tav, .Vav, .NunFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 53 ∧ verseTotal .Hebrew v0_58 = 3989 := ⟨rfl, rfl⟩

/-- Genesis 3:4 (Pym 25, 2335). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Het, .Shin],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Alef],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Tav, .Vav, .NunFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 25 ∧ verseTotal .Hebrew v0_59 = 2335 := ⟨rfl, rfl⟩

/-- Genesis 3:5 (Pym 59, 1949). -/
def v0_60 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Kaf, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Pe, .Qof, .Het, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Kaf, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.Tet, .Vav, .Bet],
    [.Vav, .Resh, .Ayin]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 59 ∧ verseTotal .Hebrew v0_60 = 1949 := ⟨rfl, rfl⟩

/-- Genesis 3:6 (Pym 84, 5323). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.He, .Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.He, .Ayin, .TsadiFinal],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Kaf, .Yod],
    [.Tav, .Alef, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Mem, .Dalet],
    [.He, .Ayin, .TsadiFinal],
    [.Lamed, .He, .Shin, .Kaf, .Yod, .Lamed],
    [.Vav, .Tav, .Qof, .Het],
    [.Mem, .Pe, .Resh, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef, .Yod, .Shin, .He],
    [.Ayin, .Mem, .He],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 84 ∧ verseTotal .Hebrew v0_61 = 5323 := ⟨rfl, rfl⟩

/-- Genesis 3:7 (Pym 55, 4066). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Qof, .Het, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Resh, .Mem, .MemFinal],
    [.He, .MemFinal],
    [.Vav, .Yod, .Tav, .Pe, .Resh, .Vav],
    [.Ayin, .Lamed, .He],
    [.Tav, .Alef, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Het, .Gimel, .Resh, .Tav]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 55 ∧ verseTotal .Hebrew v0_62 = 4066 := ⟨rfl, rfl⟩

/-- Genesis 3:8 (Pym 73, 4064). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Gimel, .NunFinal],
    [.Lamed, .Resh, .Vav, .Het],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Tav, .Het, .Bet, .Alef],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .TsadiFinal],
    [.He, .Gimel, .NunFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 73 ∧ verseTotal .Hebrew v0_63 = 4064 := ⟨rfl, rfl⟩

/-- Genesis 3:9 (Pym 31, 839). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Kaf, .He]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 31 ∧ verseTotal .Hebrew v0_64 = 839 := ⟨rfl, rfl⟩

/-- Genesis 3:10 (Pym 38, 2350). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Qof, .Lamed, .KafFinal],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Gimel, .NunFinal],
    [.Vav, .Alef, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Alef, .Het, .Bet, .Alef]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 38 ∧ verseTotal .Hebrew v0_65 = 2350 := ⟨rfl, rfl⟩

/-- Genesis 3:11 (Pym 53, 3542). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Alef, .Tav, .He],
    [.He, .Mem, .NunFinal],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Alef, .Kaf, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Kaf, .Lamed, .Tav]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 53 ∧ verseTotal .Hebrew v0_66 = 3542 := ⟨rfl, rfl⟩

/-- Genesis 3:12 (Pym 42, 2967). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.He, .Vav, .Alef],
    [.Nun, .Tav, .Nun, .He],
    [.Lamed, .Yod],
    [.Mem, .NunFinal],
    [.He, .Ayin, .TsadiFinal],
    [.Vav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 42 ∧ verseTotal .Hebrew v0_67 = 2967 := ⟨rfl, rfl⟩

/-- Genesis 3:13 (Pym 50, 3692). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Shin, .He],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.He, .Nun, .Het, .Shin],
    [.He, .Shin, .Yod, .Alef, .Nun, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 50 ∧ verseTotal .Hebrew v0_68 = 3692 := ⟨rfl, rfl⟩

/-- Genesis 3:14 (Pym 81, 5365). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .Het, .Shin],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Resh, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Gimel, .Het, .Nun, .KafFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .KafFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 81 ∧ verseTotal .Hebrew v0_69 = 5365 := ⟨rfl, rfl⟩

/-- Genesis 3:15 (Pym 61, 4266). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Bet, .He],
    [.Alef, .Shin, .Yod, .Tav],
    [.Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Vav, .Pe, .KafFinal],
    [.Resh, .Alef, .Shin],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Vav, .Pe, .Nun, .Vav],
    [.Ayin, .Qof, .Bet]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 61 ∧ verseTotal .Hebrew v0_70 = 4266 := ⟨rfl, rfl⟩

/-- Genesis 3:16 (Pym 63, 4246). -/
def v0_71 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Resh, .Bet, .He],
    [.Alef, .Resh, .Bet, .He],
    [.Ayin, .Tsadi, .Bet, .Vav, .Nun, .KafFinal],
    [.Vav, .He, .Resh, .Nun, .KafFinal],
    [.Bet, .Ayin, .Tsadi, .Bet],
    [.Tav, .Lamed, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Yod, .Shin, .KafFinal],
    [.Tav, .Shin, .Vav, .Qof, .Tav, .KafFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Mem, .Shin, .Lamed],
    [.Bet, .KafFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 63 ∧ verseTotal .Hebrew v0_71 = 4246 := ⟨rfl, rfl⟩

/-- Genesis 3:17 (Pym 92, 6338). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Resh, .Vav, .Resh, .He],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh, .KafFinal],
    [.Bet, .Ayin, .Tsadi, .Bet, .Vav, .NunFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .KafFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 92 ∧ verseTotal .Hebrew v0_72 = 6338 := ⟨rfl, rfl⟩

/-- Genesis 3:18 (Pym 30, 2758). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Vav, .TsadiFinal],
    [.Vav, .Dalet, .Resh, .Dalet, .Resh],
    [.Tav, .Tsadi, .Mem, .Yod, .Het],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Bet],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 30 ∧ verseTotal .Hebrew v0_73 = 2758 := ⟨rfl, rfl⟩

/-- Genesis 3:19 (Pym 56, 4191). -/
def v0_74 : VerseOf .Hebrew := [
    [.Bet, .Zayin, .Ayin, .Tav],
    [.Alef, .Pe, .Yod, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Kaf, .Yod],
    [.Mem, .Mem, .Nun, .He],
    [.Lamed, .Qof, .Het, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Pe, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Tav, .Shin, .Vav, .Bet]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 56 ∧ verseTotal .Hebrew v0_74 = 4191 := ⟨rfl, rfl⟩

/-- Genesis 3:20 (Pym 33, 2004). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Shin, .Tav, .Vav],
    [.Het, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Yod]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 33 ∧ verseTotal .Hebrew v0_75 = 2004 := ⟨rfl, rfl⟩

/-- Genesis 3:21 (Pym 37, 2856). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef, .Shin, .Tav, .Vav],
    [.Kaf, .Tav, .Nun, .Vav, .Tav],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Yod, .Lamed, .Bet, .Shin, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 37 ∧ verseTotal .Hebrew v0_76 = 2856 := ⟨rfl, rfl⟩

/-- Genesis 3:22 (Pym 79, 3150). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Yod, .He],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Tet, .Vav, .Bet],
    [.Vav, .Resh, .Ayin],
    [.Vav, .Ayin, .Tav, .He],
    [.Pe, .NunFinal],
    [.Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Lamed, .Qof, .Het],
    [.Gimel, .MemFinal],
    [.Mem, .Ayin, .TsadiFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Vav, .Het, .Yod],
    [.Lamed, .Ayin, .Lamed, .MemFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 79 ∧ verseTotal .Hebrew v0_77 = 3150 := ⟨rfl, rfl⟩

/-- Genesis 3:23 (Pym 42, 2275). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Gimel, .NunFinal],
    [.Ayin, .Dalet, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 42 ∧ verseTotal .Hebrew v0_78 = 2275 := ⟨rfl, rfl⟩

/-- Genesis 3:24 (Pym 67, 5469). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Resh, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .Kaf, .NunFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Gimel, .NunFinal],
    [.Ayin, .Dalet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .He, .Tet],
    [.He, .Het, .Resh, .Bet],
    [.He, .Mem, .Tav, .He, .Pe, .Kaf, .Tav],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .TsadiFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 67 ∧ verseTotal .Hebrew v0_79 = 5469 := ⟨rfl, rfl⟩

/-- Genesis 4:1 (Pym 49, 4834). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Dalet, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Het, .Vav, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Qof, .Yod, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Qof, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 49 ∧ verseTotal .Hebrew v0_80 = 4834 := ⟨rfl, rfl⟩

/-- Genesis 4:2 (Pym 46, 2670). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Samekh, .PeFinal],
    [.Lamed, .Lamed, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Bet, .Lamed],
    [.Resh, .Ayin, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Qof, .Yod, .NunFinal],
    [.He, .Yod, .He],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Mem, .He]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 46 ∧ verseTotal .Hebrew v0_81 = 2670 := ⟨rfl, rfl⟩

/-- Genesis 4:3 (Pym 36, 1084). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Qof, .Yod, .NunFinal],
    [.Mem, .Pe, .Resh, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 36 ∧ verseTotal .Hebrew v0_82 = 1084 := ⟨rfl, rfl⟩

/-- Genesis 4:4 (Pym 51, 2093). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Lamed],
    [.He, .Bet, .Yod, .Alef],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Bet, .Kaf, .Resh, .Vav, .Tav],
    [.Tsadi, .Alef, .Nun, .Vav],
    [.Vav, .Mem, .Het, .Lamed, .Bet, .He, .NunFinal],
    [.Vav, .Yod, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Bet, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Nun, .Het, .Tav, .Vav]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 51 ∧ verseTotal .Hebrew v0_83 = 2093 := ⟨rfl, rfl⟩

/-- Genesis 4:5 (Pym 39, 1881). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Qof, .Yod, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Ayin, .He],
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Qof, .Yod, .NunFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 39 ∧ verseTotal .Hebrew v0_84 = 1881 := ⟨rfl, rfl⟩

/-- Genesis 4:6 (Pym 34, 1219). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Qof, .Yod, .NunFinal],
    [.Lamed, .Mem, .He],
    [.Het, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 34 ∧ verseTotal .Hebrew v0_85 = 1219 := ⟨rfl, rfl⟩

/-- Genesis 4:7 (Pym 56, 5421). -/
def v0_86 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Tav, .Yod, .Tet, .Yod, .Bet],
    [.Shin, .Alef, .Tav],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Tet, .Yod, .Bet],
    [.Lamed, .Pe, .Tav, .Het],
    [.Het, .Tet, .Alef, .Tav],
    [.Resh, .Bet, .TsadiFinal],
    [.Vav, .Alef, .Lamed, .Yod, .KafFinal],
    [.Tav, .Shin, .Vav, .Qof, .Tav, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Mem, .Shin, .Lamed],
    [.Bet, .Vav]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 56 ∧ verseTotal .Hebrew v0_86 = 5421 := ⟨rfl, rfl⟩

/-- Genesis 4:8 (Pym 54, 1959). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Bet, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Qof, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Bet, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .He, .Resh, .Gimel, .He, .Vav]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 54 ∧ verseTotal .Hebrew v0_87 = 1959 := ⟨rfl, rfl⟩

/-- Genesis 4:9 (Pym 46, 1988). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Qof, .Yod, .NunFinal],
    [.Alef, .Yod],
    [.He, .Bet, .Lamed],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.He, .Shin, .Mem, .Resh],
    [.Alef, .Het, .Yod],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 46 ∧ verseTotal .Hebrew v0_88 = 1988 := ⟨rfl, rfl⟩

/-- Genesis 4:10 (Pym 36, 1807). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Mem, .Yod],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Tsadi, .Ayin, .Qof, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 36 ∧ verseTotal .Hebrew v0_89 = 1807 := ⟨rfl, rfl⟩

/-- Genesis 4:11 (Pym 47, 4117). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Resh, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tsadi, .Tav, .He],
    [.Alef, .Tav],
    [.Pe, .Yod, .He],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Yod],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Mem, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 47 ∧ verseTotal .Hebrew v0_90 = 4117 := ⟨rfl, rfl⟩

/-- Genesis 4:12 (Pym 38, 3309). -/
def v0_91 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .PeFinal],
    [.Tav, .Tav],
    [.Kaf, .Het, .He],
    [.Lamed, .KafFinal],
    [.Nun, .Ayin],
    [.Vav, .Nun, .Dalet],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 38 ∧ verseTotal .Hebrew v0_91 = 3309 := ⟨rfl, rfl⟩

/-- Genesis 4:13 (Pym 26, 1044). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Vav, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .Alef]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 26 ∧ verseTotal .Hebrew v0_92 = 1044 := ⟨rfl, rfl⟩

/-- Genesis 4:14 (Pym 65, 4041). -/
def v0_93 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Gimel, .Resh, .Shin, .Tav],
    [.Alef, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Nun, .Ayin],
    [.Vav, .Nun, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Alef, .Yod],
    [.Yod, .He, .Resh, .Gimel, .Nun, .Yod]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 65 ∧ verseTotal .Hebrew v0_93 = 4041 := ⟨rfl, rfl⟩

/-- Genesis 4:15 (Pym 64, 4285). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Resh, .Gimel],
    [.Qof, .Yod, .NunFinal],
    [.Shin, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Yod, .NunFinal],
    [.Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 64 ∧ verseTotal .Hebrew v0_94 = 4285 := ⟨rfl, rfl⟩

/-- Genesis 4:16 (Pym 34, 1842). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Qof, .Yod, .NunFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Vav, .Dalet],
    [.Qof, .Dalet, .Mem, .Tav],
    [.Ayin, .Dalet, .NunFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 34 ∧ verseTotal .Hebrew v0_95 = 1842 := ⟨rfl, rfl⟩

/-- Genesis 4:17 (Pym 58, 4706). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Qof, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Nun, .He],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Shin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Het, .Nun, .Vav, .KafFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 58 ∧ verseTotal .Hebrew v0_96 = 4706 := ⟨rfl, rfl⟩

/-- Genesis 4:18 (Pym 65, 4330). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Lamed, .Het, .Nun, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh, .Dalet],
    [.Vav, .Ayin, .Yod, .Resh, .Dalet],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Het, .Vav, .Yod, .Alef, .Lamed],
    [.Vav, .Mem, .Het, .Yod, .Yod, .Alef, .Lamed],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Tav, .Vav, .Shin, .Alef, .Lamed],
    [.Vav, .Mem, .Tav, .Vav, .Shin, .Alef, .Lamed],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Lamed, .Mem, .KafFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 65 ∧ verseTotal .Hebrew v0_97 = 4330 := ⟨rfl, rfl⟩

/-- Genesis 4:19 (Pym 36, 3429). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Lamed, .Mem, .KafFinal],
    [.Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Tav],
    [.Ayin, .Dalet, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Tsadi, .Lamed, .He]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 36 ∧ verseTotal .Hebrew v0_98 = 3429 := ⟨rfl, rfl⟩

/-- Genesis 4:20 (Pym 32, 1556). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Ayin, .Dalet, .He],
    [.Alef, .Tav],
    [.Yod, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Bet, .Yod],
    [.Yod, .Shin, .Bet],
    [.Alef, .He, .Lamed],
    [.Vav, .Mem, .Qof, .Nun, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 32 ∧ verseTotal .Hebrew v0_99 = 1556 := ⟨rfl, rfl⟩

/-- Genesis 4:21 (Pym 34, 1657). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Yod, .Vav, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Lamed],
    [.Tav, .Pe, .Shin],
    [.Kaf, .Nun, .Vav, .Resh],
    [.Vav, .Ayin, .Vav, .Gimel, .Bet]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 34 ∧ verseTotal .Hebrew v0_100 = 1657 := ⟨rfl, rfl⟩

/-- Genesis 4:22 (Pym 55, 4318). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Lamed, .He],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Tav, .Vav, .Bet, .Lamed],
    [.Qof, .Yod, .NunFinal],
    [.Lamed, .Tet, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Resh, .Shin],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Alef, .Het, .Vav, .Tav],
    [.Tav, .Vav, .Bet, .Lamed],
    [.Qof, .Yod, .NunFinal],
    [.Nun, .Ayin, .Mem, .He]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 55 ∧ verseTotal .Hebrew v0_101 = 4318 := ⟨rfl, rfl⟩

/-- Genesis 4:23 (Pym 69, 4667). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .KafFinal],
    [.Lamed, .Nun, .Shin, .Yod, .Vav],
    [.Ayin, .Dalet, .He],
    [.Vav, .Tsadi, .Lamed, .He],
    [.Shin, .Mem, .Ayin, .NunFinal],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Nun, .Shin, .Yod],
    [.Lamed, .Mem, .KafFinal],
    [.He, .Alef, .Zayin, .Nun, .He],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.He, .Resh, .Gimel, .Tav, .Yod],
    [.Lamed, .Pe, .Tsadi, .Ayin, .Yod],
    [.Vav, .Yod, .Lamed, .Dalet],
    [.Lamed, .Het, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 69 ∧ verseTotal .Hebrew v0_102 = 4667 := ⟨rfl, rfl⟩

/-- Genesis 4:24 (Pym 28, 2063). -/
def v0_103 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Yod, .Qof, .MemFinal],
    [.Qof, .Yod, .NunFinal],
    [.Vav, .Lamed, .Mem, .KafFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 28 ∧ verseTotal .Hebrew v0_103 = 2063 := ⟨rfl, rfl⟩

/-- Genesis 4:25 (Pym 66, 6560). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Tav],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Het, .Resh],
    [.Tav, .Het, .Tav],
    [.He, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.He, .Resh, .Gimel, .Vav],
    [.Qof, .Yod, .NunFinal]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 66 ∧ verseTotal .Hebrew v0_104 = 6560 := ⟨rfl, rfl⟩

/-- Genesis 4:26 (Pym 45, 3064). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Tav],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Alef, .Nun, .Vav, .Shin],
    [.Alef, .Zayin],
    [.He, .Vav, .Het, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 45 ∧ verseTotal .Hebrew v0_105 = 3064 := ⟨rfl, rfl⟩

/-- Genesis 5:1 (Pym 44, 2949). -/
def v0_106 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Bet, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Dalet, .Mem, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 44 ∧ verseTotal .Hebrew v0_106 = 2949 := ⟨rfl, rfl⟩

/-- Genesis 5:2 (Pym 42, 2761). -/
def v0_107 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Nun, .Qof, .Bet, .He],
    [.Bet, .Resh, .Alef, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Bet, .Resh, .Alef, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 42 ∧ verseTotal .Hebrew v0_107 = 2761 := ⟨rfl, rfl⟩

/-- Genesis 5:3 (Pym 47, 4025). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Dalet, .Mem, .Vav, .Tav, .Vav],
    [.Kaf, .Tsadi, .Lamed, .Mem, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .Tav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 47 ∧ verseTotal .Hebrew v0_108 = 4025 := ⟨rfl, rfl⟩

/-- Genesis 5:4 (Pym 49, 3336). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 49 ∧ verseTotal .Hebrew v0_109 = 3336 := ⟨rfl, rfl⟩

/-- Genesis 5:5 (Pym 41, 3780). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Yod],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 41 ∧ verseTotal .Hebrew v0_110 = 3780 := ⟨rfl, rfl⟩

/-- Genesis 5:6 (Pym 31, 3098). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Shin, .Tav],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Nun, .Vav, .Shin]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 31 ∧ verseTotal .Hebrew v0_111 = 3098 := ⟨rfl, rfl⟩

/-- Genesis 5:7 (Pym 55, 4369). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Shin, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Nun, .Vav, .Shin],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 55 ∧ verseTotal .Hebrew v0_112 = 4369 := ⟨rfl, rfl⟩

/-- Genesis 5:8 (Pym 38, 4561). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Shin, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 38 ∧ verseTotal .Hebrew v0_113 = 4561 := ⟨rfl, rfl⟩

/-- Genesis 5:9 (Pym 27, 2233). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Qof, .Yod, .Nun, .NunFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 27 ∧ verseTotal .Hebrew v0_114 = 2233 := ⟨rfl, rfl⟩

/-- Genesis 5:10 (Pym 60, 4385). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Qof, .Yod, .Nun, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 60 ∧ verseTotal .Hebrew v0_115 = 4385 := ⟨rfl, rfl⟩

/-- Genesis 5:11 (Pym 36, 3286). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 36 ∧ verseTotal .Hebrew v0_116 = 3286 := ⟨rfl, rfl⟩

/-- Genesis 5:12 (Pym 29, 1614). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Qof, .Yod, .Nun, .NunFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Mem, .He, .Lamed, .Lamed, .Alef, .Lamed]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 29 ∧ verseTotal .Hebrew v0_117 = 1614 := ⟨rfl, rfl⟩

/-- Genesis 5:13 (Pym 61, 3564). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Qof, .Yod, .Nun, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 61 ∧ verseTotal .Hebrew v0_118 = 3564 := ⟨rfl, rfl⟩

/-- Genesis 5:14 (Pym 36, 3361). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Qof, .Yod, .Nun, .NunFinal],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 36 ∧ verseTotal .Hebrew v0_119 = 3361 := ⟨rfl, rfl⟩

/-- Genesis 5:15 (Pym 35, 2600). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Mem, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Resh, .Dalet]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 35 ∧ verseTotal .Hebrew v0_120 = 2600 := ⟨rfl, rfl⟩

/-- Genesis 5:16 (Pym 59, 3925). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Mem, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Dalet],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 59 ∧ verseTotal .Hebrew v0_121 = 3925 := ⟨rfl, rfl⟩

/-- Genesis 5:17 (Pym 44, 3471). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Mem, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Het, .Mem, .Shin],
    [.Vav, .Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 44 ∧ verseTotal .Hebrew v0_122 = 3471 := ⟨rfl, rfl⟩

/-- Genesis 5:18 (Pym 37, 3352). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Het, .Nun, .Vav, .KafFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 37 ∧ verseTotal .Hebrew v0_123 = 3352 := ⟨rfl, rfl⟩

/-- Genesis 5:19 (Pym 48, 2832). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 48 ∧ verseTotal .Hebrew v0_124 = 2832 := ⟨rfl, rfl⟩

/-- Genesis 5:20 (Pym 40, 4156). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 40 ∧ verseTotal .Hebrew v0_125 = 4156 := ⟨rfl, rfl⟩

/-- Genesis 5:21 (Pym 32, 2718). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Het, .Mem, .Shin],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Tav, .Vav, .Shin, .Lamed, .Het]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 32 ∧ verseTotal .Hebrew v0_126 = 2718 := ⟨rfl, rfl⟩

/-- Genesis 5:22 (Pym 60, 4566). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .He, .Lamed, .KafFinal],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tav, .Vav, .Shin, .Lamed, .Het],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 60 ∧ verseTotal .Hebrew v0_127 = 4566 := ⟨rfl, rfl⟩

/-- Genesis 5:23 (Pym 35, 3022). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Het, .Mem, .Shin],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 35 ∧ verseTotal .Hebrew v0_128 = 3022 := ⟨rfl, rfl⟩

/-- Genesis 5:24 (Pym 37, 1831). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .He, .Lamed, .KafFinal],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 37 ∧ verseTotal .Hebrew v0_129 = 1831 := ⟨rfl, rfl⟩

/-- Genesis 5:25 (Pym 39, 3340). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Mem, .Tav, .Vav, .Shin, .Lamed, .Het],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Lamed, .Mem, .KafFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 39 ∧ verseTotal .Hebrew v0_130 = 3340 := ⟨rfl, rfl⟩

/-- Genesis 5:26 (Pym 64, 4948). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Mem, .Tav, .Vav, .Shin, .Lamed, .Het],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Mem, .KafFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 64 ∧ verseTotal .Hebrew v0_131 = 4948 := ⟨rfl, rfl⟩

/-- Genesis 5:27 (Pym 42, 4746). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Mem, .Tav, .Vav, .Shin, .Lamed, .Het],
    [.Tav, .Shin, .Ayin],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 42 ∧ verseTotal .Hebrew v0_132 = 4746 := ⟨rfl, rfl⟩

/-- Genesis 5:28 (Pym 34, 2585). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Lamed, .Mem, .KafFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .NunFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 34 ∧ verseTotal .Hebrew v0_133 = 2585 := ⟨rfl, rfl⟩

/-- Genesis 5:29 (Pym 60, 3497). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Nun, .Het],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.Yod, .Nun, .Het, .Mem, .Nun, .Vav],
    [.Mem, .Mem, .Ayin, .Shin, .Nun, .Vav],
    [.Vav, .Mem, .Ayin, .Tsadi, .Bet, .Vav, .NunFinal],
    [.Yod, .Dalet, .Yod, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Resh, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 60 ∧ verseTotal .Hebrew v0_134 = 3497 := ⟨rfl, rfl⟩

/-- Genesis 5:30 (Pym 57, 4164). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Lamed, .Mem, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het],
    [.Het, .Mem, .Shin],
    [.Vav, .Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 57 ∧ verseTotal .Hebrew v0_135 = 4164 := ⟨rfl, rfl⟩

/-- Genesis 5:31 (Pym 39, 3022). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Lamed, .Mem, .KafFinal],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 39 ∧ verseTotal .Hebrew v0_136 = 3022 := ⟨rfl, rfl⟩

/-- Genesis 5:32 (Pym 39, 3492). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Het],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Nun, .Het],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Het, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Pe, .Tav]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 39 ∧ verseTotal .Hebrew v0_137 = 3492 := ⟨rfl, rfl⟩

/-- Genesis 6:1 (Pym 38, 1270). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.He, .Het, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 38 ∧ verseTotal .Hebrew v0_138 = 1270 := ⟨rfl, rfl⟩

/-- Genesis 6:2 (Pym 54, 3198). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Bet, .Tav],
    [.He, .Nun, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Vav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 54 ∧ verseTotal .Hebrew v0_139 = 3198 := ⟨rfl, rfl⟩

/-- Genesis 6:3 (Pym 57, 2804). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Vav, .NunFinal],
    [.Resh, .Vav, .Het, .Yod],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Bet, .Shin, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Shin, .Resh],
    [.Vav, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 57 ∧ verseTotal .Hebrew v0_140 = 2804 := ⟨rfl, rfl⟩

/-- Genesis 6:4 (Pym 88, 4065). -/
def v0_141 : VerseOf .Hebrew := [
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .He],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Shin, .MemFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 88 ∧ verseTotal .Hebrew v0_141 = 4065 := ⟨rfl, rfl⟩

/-- Genesis 6:5 (Pym 48, 3318). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Resh, .Bet, .He],
    [.Resh, .Ayin, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Tsadi, .Resh],
    [.Mem, .Het, .Shin, .Bet, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Resh, .Qof],
    [.Resh, .Ayin],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 48 ∧ verseTotal .Hebrew v0_142 = 3318 := ⟨rfl, rfl⟩

/-- Genesis 6:6 (Pym 35, 1936). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tav, .Ayin, .Tsadi, .Bet],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 35 ∧ verseTotal .Hebrew v0_143 = 1936 := ⟨rfl, rfl⟩

/-- Genesis 6:7 (Pym 78, 5081). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Het, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Alef, .Tav, .Yod],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Ayin, .Dalet],
    [.Resh, .Mem, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Het, .Mem, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 78 ∧ verseTotal .Hebrew v0_144 = 5081 := ⟨rfl, rfl⟩

/-- Genesis 6:8 (Pym 17, 421). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het],
    [.Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 17 ∧ verseTotal .Hebrew v0_145 = 421 := ⟨rfl, rfl⟩

/-- Genesis 6:9 (Pym 47, 3649). -/
def v0_146 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav],
    [.Nun, .Het],
    [.Nun, .Het],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .He],
    [.Bet, .Dalet, .Resh, .Tav, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Tav, .He, .Lamed, .KafFinal],
    [.Nun, .Het]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 47 ∧ verseTotal .Hebrew v0_146 = 3649 := ⟨rfl, rfl⟩

/-- Genesis 6:10 (Pym 29, 2938). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Nun, .Het],
    [.Shin, .Lamed, .Shin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Het, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Pe, .Tav]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 29 ∧ verseTotal .Hebrew v0_147 = 2938 := ⟨rfl, rfl⟩

/-- Genesis 6:11 (Pym 31, 2552). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Het, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Samekh]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 31 ∧ verseTotal .Hebrew v0_148 = 2552 := ⟨rfl, rfl⟩

/-- Genesis 6:12 (Pym 48, 4161). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Shin, .Het, .Tav, .He],
    [.Kaf, .Yod],
    [.He, .Shin, .Het, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 48 ∧ verseTotal .Hebrew v0_149 = 4161 := ⟨rfl, rfl⟩

/-- Genesis 6:13 (Pym 62, 3697). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Het],
    [.Qof, .TsadiFinal],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Samekh],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .He, .Nun, .Nun, .Yod],
    [.Mem, .Shin, .Het, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 62 ∧ verseTotal .Hebrew v0_150 = 3697 := ⟨rfl, rfl⟩

/-- Genesis 6:14 (Pym 49, 5484). -/
def v0_151 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Tav, .Bet, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Gimel, .Pe, .Resh],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Tav, .Bet, .He],
    [.Vav, .Kaf, .Pe, .Resh, .Tav],
    [.Alef, .Tav, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Vav, .Mem, .Het, .Vav, .TsadiFinal],
    [.Bet, .Kaf, .Pe, .Resh]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 49 ∧ verseTotal .Hebrew v0_151 = 5484 := ⟨rfl, rfl⟩

/-- Genesis 6:15 (Pym 56, 5398). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .KafFinal],
    [.He, .Tav, .Bet, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav, .He]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 56 ∧ verseTotal .Hebrew v0_152 = 5398 := ⟨rfl, rfl⟩

/-- Genesis 6:16 (Pym 63, 6786). -/
def v0_153 : VerseOf .Hebrew := [
    [.Tsadi, .He, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Tav, .Bet, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Mem, .He],
    [.Tav, .Kaf, .Lamed, .Nun, .He],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Pe, .Tav, .Het],
    [.He, .Tav, .Bet, .He],
    [.Bet, .Tsadi, .Dalet, .He],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 63 ∧ verseTotal .Hebrew v0_153 = 6786 := ⟨rfl, rfl⟩

/-- Genesis 6:17 (Pym 71, 5462). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Bet, .Vav, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Resh, .Vav, .Het],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Gimel, .Vav, .Ayin]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 71 ∧ verseTotal .Hebrew v0_154 = 5462 := ⟨rfl, rfl⟩

/-- Genesis 6:18 (Pym 50, 4947). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 50 ∧ verseTotal .Hebrew v0_155 = 4947 := ⟨rfl, rfl⟩

/-- Genesis 6:19 (Pym 50, 3352). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Het, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Tav, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He],
    [.Lamed, .He, .Het, .Yod, .Tav],
    [.Alef, .Tav, .KafFinal],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Nun, .Qof, .Bet, .He],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 50 ∧ verseTotal .Hebrew v0_156 = 3352 := ⟨rfl, rfl⟩

/-- Genesis 6:20 (Pym 62, 2485). -/
def v0_157 : VerseOf .Hebrew := [
    [.Mem, .He, .Ayin, .Vav, .PeFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Mem, .Kaf, .Lamed],
    [.Resh, .Mem, .Shin],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .He, .Het, .Yod, .Vav, .Tav]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 62 ∧ verseTotal .Hebrew v0_157 = 2485 := ⟨rfl, rfl⟩

/-- Genesis 6:21 (Pym 46, 2164). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Alef, .Samekh, .Pe, .Tav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 46 ∧ verseTotal .Hebrew v0_158 = 2164 := ⟨rfl, rfl⟩

/-- Genesis 6:22 (Pym 28, 2054). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Nun, .Het],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 28 ∧ verseTotal .Hebrew v0_159 = 2054 := ⟨rfl, rfl⟩

/-- Genesis 7:1 (Pym 55, 3386). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Het],
    [.Bet, .Alef],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Dalet, .Vav, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 55 ∧ verseTotal .Hebrew v0_160 = 3386 := ⟨rfl, rfl⟩

/-- Genesis 7:2 (Pym 67, 5053). -/
def v0_161 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.He, .Tet, .He, .Vav, .Resh, .He],
    [.Tav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tet, .He, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .Tav, .Vav]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 67 ∧ verseTotal .Hebrew v0_161 = 5053 := ⟨rfl, rfl⟩

/-- Genesis 7:3 (Pym 46, 3095). -/
def v0_162 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Mem, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Nun, .Qof, .Bet, .He],
    [.Lamed, .Het, .Yod, .Vav, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 46 ∧ verseTotal .Hebrew v0_162 = 3095 := ⟨rfl, rfl⟩

/-- Genesis 7:4 (Pym 83, 4888). -/
def v0_163 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Bet, .Ayin, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Mem, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Mem, .Het, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 83 ∧ verseTotal .Hebrew v0_163 = 4888 := ⟨rfl, rfl⟩

/-- Genesis 7:5 (Pym 20, 1148). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Nun, .Het],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 20 ∧ verseTotal .Hebrew v0_164 = 1148 := ⟨rfl, rfl⟩

/-- Genesis 7:6 (Pym 32, 2113). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het],
    [.Bet, .NunFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .He, .Mem, .Bet, .Vav, .Lamed],
    [.He, .Yod, .He],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 32 ∧ verseTotal .Hebrew v0_165 = 2113 := ⟨rfl, rfl⟩

/-- Genesis 7:7 (Pym 44, 2461). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Nun, .Het],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Yod],
    [.He, .Mem, .Bet, .Vav, .Lamed]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 44 ∧ verseTotal .Hebrew v0_166 = 2461 := ⟨rfl, rfl⟩

/-- Genesis 7:8 (Pym 56, 2875). -/
def v0_167 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.He, .Tet, .He, .Vav, .Resh, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .He],
    [.Tet, .He, .Resh, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Resh, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 56 ∧ verseTotal .Hebrew v0_167 = 2875 := ⟨rfl, rfl⟩

/-- Genesis 7:9 (Pym 45, 2898). -/
def v0_168 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Het],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Nun, .Qof, .Bet, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 45 ∧ verseTotal .Hebrew v0_168 = 2898 := ⟨rfl, rfl⟩

/-- Genesis 7:10 (Pym 31, 1494). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod],
    [.He, .Mem, .Bet, .Vav, .Lamed],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 31 ∧ verseTotal .Hebrew v0_169 = 1494 := ⟨rfl, rfl⟩

/-- Genesis 7:11 (Pym 83, 7425). -/
def v0_170 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Lamed, .Het, .Yod, .Yod],
    [.Nun, .Het],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .Bet, .Qof, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Yod, .Nun, .Tav],
    [.Tav, .He, .Vav, .MemFinal],
    [.Resh, .Bet, .He],
    [.Vav, .Alef, .Resh, .Bet, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Pe, .Tav, .Het, .Vav]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 83 ∧ verseTotal .Hebrew v0_170 = 7425 := ⟨rfl, rfl⟩

/-- Genesis 7:12 (Pym 34, 1558). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Gimel, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 34 ∧ verseTotal .Hebrew v0_171 = 1558 := ⟨rfl, rfl⟩

/-- Genesis 7:13 (Pym 57, 4470). -/
def v0_172 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Alef],
    [.Nun, .Het],
    [.Vav, .Shin, .MemFinal],
    [.Vav, .Het, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav],
    [.Bet, .Nun, .Yod],
    [.Nun, .Het],
    [.Vav, .Alef, .Shin, .Tav],
    [.Nun, .Het],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 57 ∧ verseTotal .Hebrew v0_172 = 4470 := ⟨rfl, rfl⟩

/-- Genesis 7:14 (Pym 75, 3184). -/
def v0_173 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Het, .Yod, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Resh, .Mem, .Shin],
    [.He, .Resh, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Kaf, .Nun, .PeFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 75 ∧ verseTotal .Hebrew v0_173 = 3184 := ⟨rfl, rfl⟩

/-- Genesis 7:15 (Pym 42, 2745). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Het],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Resh, .Vav, .Het],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 42 ∧ verseTotal .Hebrew v0_174 = 2745 := ⟨rfl, rfl⟩

/-- Genesis 7:16 (Pym 51, 2557). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Yod, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Nun, .Qof, .Bet, .He],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet, .Vav]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 51 ∧ verseTotal .Hebrew v0_175 = 2557 := ⟨rfl, rfl⟩

/-- Genesis 7:17 (Pym 55, 3426). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Bet, .Vav, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Tav, .Bet, .He],
    [.Vav, .Tav, .Resh, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 55 ∧ verseTotal .Hebrew v0_176 = 3426 := ⟨rfl, rfl⟩

/-- Genesis 7:18 (Pym 41, 2190). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Bet, .Resh, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.He, .Tav, .Bet, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 41 ∧ verseTotal .Hebrew v0_177 = 2190 := ⟨rfl, rfl⟩

/-- Genesis 7:19 (Pym 52, 3029). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Yod, .MemFinal],
    [.Gimel, .Bet, .Resh, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Kaf, .Samekh, .Vav],
    [.Kaf, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.He, .Gimel, .Bet, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 52 ∧ verseTotal .Hebrew v0_178 = 3029 := ⟨rfl, rfl⟩

/-- Genesis 7:20 (Pym 34, 1852). -/
def v0_179 : VerseOf .Hebrew := [
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Gimel, .Bet, .Resh, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Samekh, .Vav],
    [.He, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 34 ∧ verseTotal .Hebrew v0_179 = 1852 := ⟨rfl, rfl⟩

/-- Genesis 7:21 (Pym 60, 3587). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Vav, .Ayin],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.He, .Resh, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Ayin, .Vav, .PeFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Het, .Yod, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.He, .Shin, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 60 ∧ verseTotal .Hebrew v0_180 = 3587 := ⟨rfl, rfl⟩

/-- Genesis 7:22 (Pym 35, 2976). -/
def v0_181 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Mem, .Tav],
    [.Resh, .Vav, .Het],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Alef, .Pe, .Yod, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Bet, .He],
    [.Mem, .Tav, .Vav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 35 ∧ verseTotal .Hebrew v0_181 = 2976 := ⟨rfl, rfl⟩

/-- Genesis 7:23 (Pym 83, 5303). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Ayin, .Dalet],
    [.Resh, .Mem, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Het, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Alef, .Resh],
    [.Alef, .KafFinal],
    [.Nun, .Het],
    [.Vav, .Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tav, .Bet, .He]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 83 ∧ verseTotal .Hebrew v0_182 = 5303 := ⟨rfl, rfl⟩

/-- Genesis 7:24 (Pym 28, 1619). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Bet, .Resh, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 28 ∧ verseTotal .Hebrew v0_183 = 1619 := ⟨rfl, rfl⟩

/-- Genesis 8:1 (Pym 71, 4525). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tav, .Bet, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Vav],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 71 ∧ verseTotal .Hebrew v0_184 = 4525 := ⟨rfl, rfl⟩

/-- Genesis 8:2 (Pym 41, 3227). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Kaf, .Resh, .Vav],
    [.Mem, .Ayin, .Yod, .Nun, .Tav],
    [.Tav, .He, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Lamed, .Alef],
    [.He, .Gimel, .Shin, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 41 ∧ verseTotal .Hebrew v0_185 = 3227 := ⟨rfl, rfl⟩

/-- Genesis 8:3 (Pym 50, 2751). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Shin, .Vav, .Bet],
    [.Vav, .Yod, .Het, .Samekh, .Resh, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 50 ∧ verseTotal .Hebrew v0_186 = 2751 := ⟨rfl, rfl⟩

/-- Genesis 8:4 (Pym 42, 3659). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Nun, .Het],
    [.He, .Tav, .Bet, .He],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Alef, .Resh, .Resh, .Tet]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 42 ∧ verseTotal .Hebrew v0_187 = 3659 := ⟨rfl, rfl⟩

/-- Genesis 8:5 (Pym 56, 3426). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Het, .Samekh, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Bet, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Nun, .Resh, .Alef, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 56 ∧ verseTotal .Hebrew v0_188 = 3426 := ⟨rfl, rfl⟩

/-- Genesis 8:6 (Pym 39, 2985). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Nun, .Het],
    [.Alef, .Tav],
    [.Het, .Lamed, .Vav, .NunFinal],
    [.He, .Tav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 39 ∧ verseTotal .Hebrew v0_189 = 2985 := ⟨rfl, rfl⟩

/-- Genesis 8:7 (Pym 40, 2877). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Tsadi, .Vav, .Alef],
    [.Vav, .Shin, .Vav, .Bet],
    [.Ayin, .Dalet],
    [.Yod, .Bet, .Shin, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 40 ∧ verseTotal .Hebrew v0_190 = 2877 := ⟨rfl, rfl⟩

/-- Genesis 8:8 (Pym 40, 2486). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Mem, .Alef, .Tav, .Vav],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.He, .Qof, .Lamed, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 40 ∧ verseTotal .Hebrew v0_191 = 2486 := ⟨rfl, rfl⟩

/-- Genesis 8:9 (Pym 83, 4043). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .He],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Mem, .Nun, .Vav, .Het],
    [.Lamed, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .He],
    [.Vav, .Tav, .Shin, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He],
    [.Kaf, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Tav, .Bet, .He]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 83 ∧ verseTotal .Hebrew v0_192 = 4043 := ⟨rfl, rfl⟩

/-- Genesis 8:10 (Pym 40, 2738). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Tav, .Bet, .He]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 40 ∧ verseTotal .Hebrew v0_193 = 2738 := ⟨rfl, rfl⟩

/-- Genesis 8:11 (Pym 58, 3123). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Lamed, .Ayin, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed, .He],
    [.Zayin, .Yod, .Tav],
    [.Tet, .Resh, .PeFinal],
    [.Bet, .Pe, .Yod, .He],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Nun, .Het],
    [.Kaf, .Yod],
    [.Qof, .Lamed, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 58 ∧ verseTotal .Hebrew v0_194 = 3123 := ⟨rfl, rfl⟩

/-- Genesis 8:12 (Pym 50, 2733). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Het, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .He],
    [.Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 50 ∧ verseTotal .Hebrew v0_195 = 2733 := ⟨rfl, rfl⟩

/-- Genesis 8:13 (Pym 83, 5479). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Alef, .Het, .Tav],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Het, .Resh, .Bet, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Nun, .Het],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Samekh, .He],
    [.He, .Tav, .Bet, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Het, .Resh, .Bet, .Vav],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 83 ∧ verseTotal .Hebrew v0_196 = 5479 := ⟨rfl, rfl⟩

/-- Genesis 8:14 (Pym 35, 2701). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Yod, .Bet, .Shin, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 35 ∧ verseTotal .Hebrew v0_197 = 2701 := ⟨rfl, rfl⟩

/-- Genesis 8:15 (Pym 18, 668). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Het],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 18 ∧ verseTotal .Hebrew v0_198 = 668 := ⟨rfl, rfl⟩

/-- Genesis 8:16 (Pym 32, 2683). -/
def v0_199 : VerseOf .Hebrew := [
    [.Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Tav, .Bet, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 32 ∧ verseTotal .Hebrew v0_199 = 2683 := ⟨rfl, rfl⟩

/-- Genesis 8:17 (Pym 76, 5674). -/
def v0_200 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Bet, .Ayin, .Vav, .PeFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Resh, .Mem, .Shin],
    [.He, .Resh, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Shin, .Resh, .Tsadi, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Pe, .Resh, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 76 ∧ verseTotal .Hebrew v0_200 = 5674 := ⟨rfl, rfl⟩

/-- Genesis 8:18 (Pym 27, 1793). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Nun, .Het],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 27 ∧ verseTotal .Hebrew v0_201 = 1793 := ⟨rfl, rfl⟩

/-- Genesis 8:19 (Pym 50, 3404). -/
def v0_202 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Het, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Resh, .Mem, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Kaf, .Lamed],
    [.Resh, .Vav, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Tav, .Bet, .He]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 50 ∧ verseTotal .Hebrew v0_202 = 3404 := ⟨rfl, rfl⟩

/-- Genesis 8:20 (Pym 57, 1891). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Nun, .Het],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.He, .Tet, .He, .Vav, .Resh, .He],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Vav, .PeFinal],
    [.He, .Tet, .He, .Resh],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Tav],
    [.Bet, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 57 ∧ verseTotal .Hebrew v0_203 = 1891 := ⟨rfl, rfl⟩

/-- Genesis 8:21 (Pym 108, 6087). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Resh, .Yod, .Het],
    [.He, .Nun, .Yod, .Het, .Het],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .PeFinal],
    [.Lamed, .Qof, .Lamed, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Resh],
    [.Lamed, .Bet],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Resh, .Ayin],
    [.Mem, .Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 108 ∧ verseTotal .Hebrew v0_204 = 6087 := ⟨rfl, rfl⟩

/-- Genesis 8:22 (Pym 49, 2915). -/
def v0_205 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Qof, .Tsadi, .Yod, .Resh],
    [.Vav, .Qof, .Resh],
    [.Vav, .Het, .MemFinal],
    [.Vav, .Qof, .Yod, .TsadiFinal],
    [.Vav, .Het, .Resh, .PeFinal],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Tav, .Vav]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 49 ∧ verseTotal .Hebrew v0_205 = 2915 := ⟨rfl, rfl⟩

/-- Genesis 9:1 (Pym 47, 2870). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Pe, .Resh, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 47 ∧ verseTotal .Hebrew v0_206 = 2870 := ⟨rfl, rfl⟩

/-- Genesis 9:2 (Pym 74, 4648). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Resh, .Alef, .Kaf, .MemFinal],
    [.Vav, .Het, .Tav, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Mem, .Shin],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 74 ∧ verseTotal .Hebrew v0_207 = 4648 := ⟨rfl, rfl⟩

/-- Genesis 9:3 (Pym 43, 3430). -/
def v0_208 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Resh, .Mem, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Het, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Kaf, .Yod, .Resh, .Qof],
    [.Ayin, .Shin, .Bet],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 43 ∧ verseTotal .Hebrew v0_208 = 3430 := ⟨rfl, rfl⟩

/-- Genesis 9:4 (Pym 20, 1499). -/
def v0_209 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Shin, .Resh],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.Dalet, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 20 ∧ verseTotal .Hebrew v0_209 = 1499 := ⟨rfl, rfl⟩

/-- Genesis 9:5 (Pym 66, 4541). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Kaf, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Het, .Yod, .He],
    [.Alef, .Dalet, .Resh, .Shin, .Nun, .Vav],
    [.Vav, .Mem, .Yod, .Dalet],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 66 ∧ verseTotal .Hebrew v0_210 = 4541 := ⟨rfl, rfl⟩

/-- Genesis 9:6 (Pym 40, 2105). -/
def v0_211 : VerseOf .Hebrew := [
    [.Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Dalet, .Mem, .Vav],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Tsadi, .Lamed, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 40 ∧ verseTotal .Hebrew v0_211 = 2105 := ⟨rfl, rfl⟩

/-- Genesis 9:7 (Pym 25, 2057). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Pe, .Resh, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Shin, .Resh, .Tsadi, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Bet, .Vav],
    [.Bet, .He]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 25 ∧ verseTotal .Hebrew v0_212 = 2057 := ⟨rfl, rfl⟩

/-- Genesis 9:8 (Pym 28, 1215). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Het],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 28 ∧ verseTotal .Hebrew v0_213 = 1215 := ⟨rfl, rfl⟩

/-- Genesis 9:9 (Pym 37, 2879). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 37 ∧ verseTotal .Hebrew v0_214 = 2879 := ⟨rfl, rfl⟩

/-- Genesis 9:10 (Pym 64, 4729). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.He, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Vav, .PeFinal],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.He, .Tav, .Bet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 64 ∧ verseTotal .Hebrew v0_215 = 4729 := ⟨rfl, rfl⟩

/-- Genesis 9:11 (Pym 62, 4776). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Mem, .Yod],
    [.He, .Mem, .Bet, .Vav, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Bet, .Vav, .Lamed],
    [.Lamed, .Shin, .Het, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 62 ∧ verseTotal .Hebrew v0_216 = 4776 := ⟨rfl, rfl⟩

/-- Genesis 9:12 (Pym 68, 5360). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Vav, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 68 ∧ verseTotal .Hebrew v0_217 = 5360 := ⟨rfl, rfl⟩

/-- Genesis 9:13 (Pym 39, 4154). -/
def v0_218 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Qof, .Shin, .Tav, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 39 ∧ verseTotal .Hebrew v0_218 = 4154 := ⟨rfl, rfl⟩

/-- Genesis 9:14 (Pym 32, 2413). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Ayin, .Nun, .Nun, .Yod],
    [.Ayin, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Resh, .Alef, .Tav, .He],
    [.He, .Qof, .Shin, .Tav],
    [.Bet, .Ayin, .Nun, .NunFinal]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 32 ∧ verseTotal .Hebrew v0_219 = 2413 := ⟨rfl, rfl⟩

/-- Genesis 9:15 (Pym 73, 5142). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.He, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Bet, .Vav, .Lamed],
    [.Lamed, .Shin, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 73 ∧ verseTotal .Hebrew v0_220 = 5142 := ⟨rfl, rfl⟩

/-- Genesis 9:16 (Pym 67, 5220). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Qof, .Shin, .Tav],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod, .He],
    [.Lamed, .Zayin, .Kaf, .Resh],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 67 ∧ verseTotal .Hebrew v0_221 = 5220 := ⟨rfl, rfl⟩

/-- Genesis 9:17 (Pym 55, 4509). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Het],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Vav, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Mem, .Tav, .Yod],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 55 ∧ verseTotal .Hebrew v0_222 = 4509 := ⟨rfl, rfl⟩

/-- Genesis 9:18 (Pym 44, 1974). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Nun, .Het],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tav, .Bet, .He],
    [.Shin, .MemFinal],
    [.Vav, .Het, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav],
    [.Vav, .Het, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 44 ∧ verseTotal .Hebrew v0_223 = 1974 := ⟨rfl, rfl⟩

/-- Genesis 9:19 (Pym 27, 1444). -/
def v0_224 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Het],
    [.Vav, .Mem, .Alef, .Lamed, .He],
    [.Nun, .Pe, .Tsadi, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 27 ∧ verseTotal .Hebrew v0_224 = 1444 := ⟨rfl, rfl⟩

/-- Genesis 9:20 (Pym 21, 833). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Nun, .Het],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Yod, .Tet, .Ayin],
    [.Kaf, .Resh, .MemFinal]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 21 ∧ verseTotal .Hebrew v0_225 = 833 := ⟨rfl, rfl⟩

/-- Genesis 9:21 (Pym 28, 2335). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Yod, .NunFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Resh],
    [.Vav, .Yod, .Tav, .Gimel, .Lamed],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .He, .Lamed, .He]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 28 ∧ verseTotal .Hebrew v0_226 = 2335 := ⟨rfl, rfl⟩

/-- Genesis 9:22 (Pym 39, 2108). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Het, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Het, .Vav, .TsadiFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 39 ∧ verseTotal .Hebrew v0_227 = 2108 := ⟨rfl, rfl⟩

/-- Genesis 9:23 (Pym 87, 6794). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .Kaf, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Resh, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 87 ∧ verseTotal .Hebrew v0_228 = 6794 := ⟨rfl, rfl⟩

/-- Genesis 9:24 (Pym 33, 2015). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Qof, .TsadiFinal],
    [.Nun, .Het],
    [.Mem, .Yod, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Vav],
    [.He, .Qof, .Tet, .NunFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 33 ∧ verseTotal .Hebrew v0_229 = 2015 := ⟨rfl, rfl⟩

/-- Genesis 9:25 (Pym 30, 1141). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Resh],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Het, .Yod, .Vav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 30 ∧ verseTotal .Hebrew v0_230 = 1141 := ⟨rfl, rfl⟩

/-- Genesis 9:26 (Pym 33, 1270). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Mem, .Vav]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 33 ∧ verseTotal .Hebrew v0_231 = 1270 := ⟨rfl, rfl⟩

/-- Genesis 9:27 (Pym 38, 2243). -/
def v0_232 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod, .Pe, .Tav],
    [.Vav, .Yod, .Shin, .Kaf, .NunFinal],
    [.Bet, .Alef, .He, .Lamed, .Yod],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Mem, .Vav]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 38 ∧ verseTotal .Hebrew v0_232 = 2243 := ⟨rfl, rfl⟩

/-- Genesis 9:28 (Pym 33, 2575). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Nun, .Het],
    [.Alef, .Het, .Resh],
    [.He, .Mem, .Bet, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 33 ∧ verseTotal .Hebrew v0_233 = 2575 := ⟨rfl, rfl⟩

/-- Genesis 9:29 (Pym 35, 2992). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Nun, .Het],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 35 ∧ verseTotal .Hebrew v0_234 = 2992 := ⟨rfl, rfl⟩

/-- Genesis 10:1 (Pym 43, 2417). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Nun, .Het],
    [.Shin, .MemFinal],
    [.Het, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.He, .Mem, .Bet, .Vav, .Lamed]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 43 ∧ verseTotal .Hebrew v0_235 = 2417 := ⟨rfl, rfl⟩

/-- Genesis 10:2 (Pym 35, 2465). -/
def v0_236 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Pe, .Tav],
    [.Gimel, .Mem, .Resh],
    [.Vav, .Mem, .Gimel, .Vav, .Gimel],
    [.Vav, .Mem, .Dalet, .Yod],
    [.Vav, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Bet, .Lamed],
    [.Vav, .Mem, .Shin, .KafFinal],
    [.Vav, .Tav, .Yod, .Resh, .Samekh]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 35 ∧ verseTotal .Hebrew v0_236 = 2465 := ⟨rfl, rfl⟩

/-- Genesis 10:3 (Pym 23, 2039). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Mem, .Resh],
    [.Alef, .Shin, .Kaf, .Nun, .Zayin],
    [.Vav, .Resh, .Yod, .Pe, .Tav],
    [.Vav, .Tav, .Gimel, .Resh, .Mem, .He]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 23 ∧ verseTotal .Hebrew v0_237 = 2039 := ⟨rfl, rfl⟩

/-- Genesis 10:4 (Pym 28, 2280). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .He],
    [.Vav, .Tav, .Resh, .Shin, .Yod, .Shin],
    [.Kaf, .Tav, .Yod, .MemFinal],
    [.Vav, .Dalet, .Dalet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 28 ∧ verseTotal .Hebrew v0_238 = 2280 := ⟨rfl, rfl⟩

/-- Genesis 10:5 (Pym 44, 2925). -/
def v0_239 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Lamed, .He],
    [.Nun, .Pe, .Resh, .Dalet, .Vav],
    [.Alef, .Yod, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Lamed, .Shin, .Nun, .Vav],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .He, .MemFinal]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 44 ∧ verseTotal .Hebrew v0_239 = 2925 := ⟨rfl, rfl⟩

/-- Genesis 10:6 (Pym 24, 1125). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .MemFinal],
    [.Kaf, .Vav, .Shin],
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Pe, .Vav, .Tet],
    [.Vav, .Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 24 ∧ verseTotal .Hebrew v0_240 = 1125 := ⟨rfl, rfl⟩

/-- Genesis 10:7 (Pym 47, 2555). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Kaf, .Vav, .Shin],
    [.Samekh, .Bet, .Alef],
    [.Vav, .Het, .Vav, .Yod, .Lamed, .He],
    [.Vav, .Samekh, .Bet, .Tav, .He],
    [.Vav, .Resh, .Ayin, .Mem, .He],
    [.Vav, .Samekh, .Bet, .Tav, .Kaf, .Alef],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Ayin, .Mem, .He],
    [.Shin, .Bet, .Alef],
    [.Vav, .Dalet, .Dalet, .NunFinal]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 47 ∧ verseTotal .Hebrew v0_241 = 2555 := ⟨rfl, rfl⟩

/-- Genesis 10:8 (Pym 31, 2075). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Vav, .Shin],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Mem, .Resh, .Dalet],
    [.He, .Vav, .Alef],
    [.He, .Het, .Lamed],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Gimel, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 31 ∧ verseTotal .Hebrew v0_242 = 2075 := ⟨rfl, rfl⟩

/-- Genesis 10:9 (Pym 48, 1783). -/
def v0_243 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Gimel, .Bet, .Resh],
    [.Tsadi, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Nun, .Mem, .Resh, .Dalet],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Tsadi, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 48 ∧ verseTotal .Hebrew v0_243 = 1783 := ⟨rfl, rfl⟩

/-- Genesis 10:10 (Pym 39, 3184). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Resh, .KafFinal],
    [.Vav, .Alef, .Kaf, .Dalet],
    [.Vav, .Kaf, .Lamed, .Nun, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Nun, .Ayin, .Resh]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 39 ∧ verseTotal .Hebrew v0_244 = 3184 := ⟨rfl, rfl⟩

/-- Genesis 10:11 (Pym 44, 3363). -/
def v0_245 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Het, .Bet, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Het]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 44 ∧ verseTotal .Hebrew v0_245 = 3363 := ⟨rfl, rfl⟩

/-- Genesis 10:12 (Pym 33, 1370). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Resh, .Samekh, .NunFinal],
    [.Bet, .Yod, .NunFinal],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed, .Het],
    [.He, .Vav, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Gimel, .Dalet, .Lamed, .He]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 33 ∧ verseTotal .Hebrew v0_246 = 1370 := ⟨rfl, rfl⟩

/-- Genesis 10:13 (Pym 41, 3027). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Nun, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .He, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Pe, .Tav, .Het, .Yod, .MemFinal]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 41 ∧ verseTotal .Hebrew v0_247 = 3027 := ⟨rfl, rfl⟩

/-- Genesis 10:14 (Pym 43, 4777). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Tav, .Resh, .Samekh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Samekh, .Lamed, .Het, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 43 ∧ verseTotal .Hebrew v0_248 = 4777 := ⟨rfl, rfl⟩

/-- Genesis 10:15 (Pym 23, 1838). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .Ayin, .NunFinal],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Tsadi, .Yod, .Dalet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Tav]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 23 ∧ verseTotal .Hebrew v0_249 = 1838 := ⟨rfl, rfl⟩

/-- Genesis 10:16 (Pym 26, 2091). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Resh, .Gimel, .Shin, .Yod]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 26 ∧ verseTotal .Hebrew v0_250 = 2091 := ⟨rfl, rfl⟩

/-- Genesis 10:17 (Pym 23, 1770). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Resh, .Qof, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Yod, .Nun, .Yod]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 23 ∧ verseTotal .Hebrew v0_251 = 1770 := ⟨rfl, rfl⟩

/-- Genesis 10:18 (Pym 45, 3735). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .Dalet, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Het, .Resh],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 45 ∧ verseTotal .Hebrew v0_252 = 3735 := ⟨rfl, rfl⟩

/-- Genesis 10:19 (Pym 60, 2199). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Mem, .Tsadi, .Yod, .Dalet, .NunFinal],
    [.Bet, .Alef, .Kaf, .He],
    [.Gimel, .Resh, .Resh, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Zayin, .He],
    [.Bet, .Alef, .Kaf, .He],
    [.Samekh, .Dalet, .Mem, .He],
    [.Vav, .Ayin, .Mem, .Resh, .He],
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Shin, .Ayin]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 60 ∧ verseTotal .Hebrew v0_253 = 2199 := ⟨rfl, rfl⟩

/-- Genesis 10:20 (Pym 33, 2693). -/
def v0_254 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Het, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Lamed, .Shin, .Nun, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .He, .MemFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 33 ∧ verseTotal .Hebrew v0_254 = 2693 := ⟨rfl, rfl⟩

/-- Genesis 10:21 (Pym 34, 1429). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .MemFinal],
    [.Yod, .Lamed, .Dalet],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Het, .Yod],
    [.Yod, .Pe, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 34 ∧ verseTotal .Hebrew v0_255 = 1429 := ⟨rfl, rfl⟩

/-- Genesis 10:22 (Pym 29, 1969). -/
def v0_256 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Alef, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Vav, .Lamed, .Vav, .Dalet],
    [.Vav, .Alef, .Resh, .MemFinal]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 29 ∧ verseTotal .Hebrew v0_256 = 1969 := ⟨rfl, rfl⟩

/-- Genesis 10:23 (Pym 21, 1480). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Vav, .TsadiFinal],
    [.Vav, .Het, .Vav, .Lamed],
    [.Vav, .Gimel, .Tav, .Resh],
    [.Vav, .Mem, .Shin]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 21 ∧ verseTotal .Hebrew v0_257 = 1480 := ⟨rfl, rfl⟩

/-- Genesis 10:24 (Pym 27, 2455). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Het],
    [.Vav, .Shin, .Lamed, .Het],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Resh]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 27 ∧ verseTotal .Hebrew v0_258 = 2455 := ⟨rfl, rfl⟩

/-- Genesis 10:25 (Pym 51, 2387). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Ayin, .Bet, .Resh],
    [.Yod, .Lamed, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Pe, .Lamed, .Gimel],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Nun, .Pe, .Lamed, .Gimel, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Yod, .Qof, .Tet, .NunFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 51 ∧ verseTotal .Hebrew v0_259 = 2387 := ⟨rfl, rfl⟩

/-- Genesis 10:26 (Pym 37, 3298). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tet, .NunFinal],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Mem, .Vav, .Dalet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Tsadi, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Het]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 37 ∧ verseTotal .Hebrew v0_260 = 3298 := ⟨rfl, rfl⟩

/-- Genesis 10:27 (Pym 22, 1659). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Vav, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Zayin, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Qof, .Lamed, .He]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 22 ∧ verseTotal .Hebrew v0_261 = 1659 := ⟨rfl, rfl⟩

/-- Genesis 10:28 (Pym 22, 1716). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Vav, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Alef]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 22 ∧ verseTotal .Hebrew v0_262 = 1716 := ⟨rfl, rfl⟩

/-- Genesis 10:29 (Pym 34, 1904). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Bet, .Bet],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Qof, .Tet, .NunFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 34 ∧ verseTotal .Hebrew v0_263 = 1904 := ⟨rfl, rfl⟩

/-- Genesis 10:30 (Pym 27, 1527). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Vav, .Shin, .Bet, .MemFinal],
    [.Mem, .Mem, .Shin, .Alef],
    [.Bet, .Alef, .Kaf, .He],
    [.Samekh, .Pe, .Resh, .He],
    [.He, .Resh],
    [.He, .Qof, .Dalet, .MemFinal]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 27 ∧ verseTotal .Hebrew v0_264 = 1527 := ⟨rfl, rfl⟩

/-- Genesis 10:31 (Pym 33, 3013). -/
def v0_265 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Lamed, .Shin, .Nun, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Tav, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Yod, .He, .MemFinal]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 33 ∧ verseTotal .Hebrew v0_265 = 3013 := ⟨rfl, rfl⟩

/-- Genesis 10:32 (Pym 53, 3031). -/
def v0_266 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Nun, .Het],
    [.Lamed, .Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Alef, .Lamed, .He],
    [.Nun, .Pe, .Resh, .Dalet, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Resh],
    [.He, .Mem, .Bet, .Vav, .Lamed]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 53 ∧ verseTotal .Hebrew v0_266 = 3031 := ⟨rfl, rfl⟩

/-- Genesis 11:1 (Pym 27, 1496). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Pe, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 27 ∧ verseTotal .Hebrew v0_267 = 1496 := ⟨rfl, rfl⟩

/-- Genesis 11:2 (Pym 38, 2344). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Nun, .Samekh, .Ayin, .MemFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Qof, .Ayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 38 ∧ verseTotal .Hebrew v0_268 = 2344 := ⟨rfl, rfl⟩

/-- Genesis 11:3 (Pym 70, 3726). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.He, .Bet, .He],
    [.Nun, .Lamed, .Bet, .Nun, .He],
    [.Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Resh, .Pe, .He],
    [.Lamed, .Shin, .Resh, .Pe, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.He, .Lamed, .Bet, .Nun, .He],
    [.Lamed, .Alef, .Bet, .NunFinal],
    [.Vav, .He, .Het, .Mem, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Het, .Mem, .Resh]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 70 ∧ verseTotal .Hebrew v0_269 = 3726 := ⟨rfl, rfl⟩

/-- Genesis 11:4 (Pym 61, 3535). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Bet, .He],
    [.Nun, .Bet, .Nun, .He],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed],
    [.Vav, .Resh, .Alef, .Shin, .Vav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Pe, .NunFinal],
    [.Nun, .Pe, .Vav, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 61 ∧ verseTotal .Hebrew v0_270 = 3535 := ⟨rfl, rfl⟩

/-- Genesis 11:5 (Pym 39, 2723). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Gimel, .Dalet, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 39 ∧ verseTotal .Hebrew v0_271 = 2723 := ⟨rfl, rfl⟩

/-- Genesis 11:6 (Pym 66, 4607). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .NunFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Shin, .Pe, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Zayin, .He],
    [.He, .Het, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Tsadi, .Resh],
    [.Mem, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Zayin, .Mem, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 66 ∧ verseTotal .Hebrew v0_272 = 4607 := ⟨rfl, rfl⟩

/-- Genesis 11:7 (Pym 38, 3854). -/
def v0_273 : VerseOf .Hebrew := [
    [.He, .Bet, .He],
    [.Nun, .Resh, .Dalet, .He],
    [.Vav, .Nun, .Bet, .Lamed, .He],
    [.Shin, .MemFinal],
    [.Shin, .Pe, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Shin, .Pe, .Tav],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 38 ∧ verseTotal .Hebrew v0_273 = 3854 := ⟨rfl, rfl⟩

/-- Genesis 11:8 (Pym 39, 2450). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Het, .Dalet, .Lamed, .Vav],
    [.Lamed, .Bet, .Nun, .Tav],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 39 ∧ verseTotal .Hebrew v0_274 = 2450 := ⟨rfl, rfl⟩

/-- Genesis 11:9 (Pym 57, 3657). -/
def v0_275 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Bet, .Lamed, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Pe, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Shin, .MemFinal],
    [.He, .Pe, .Yod, .Tsadi, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 57 ∧ verseTotal .Hebrew v0_275 = 3657 := ⟨rfl, rfl⟩

/-- Genesis 11:10 (Pym 46, 4558). -/
def v0_276 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav],
    [.Shin, .MemFinal],
    [.Shin, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.He, .Mem, .Bet, .Vav, .Lamed]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 46 ∧ verseTotal .Hebrew v0_276 = 4558 := ⟨rfl, rfl⟩

/-- Genesis 11:11 (Pym 48, 3432). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 48 ∧ verseTotal .Hebrew v0_277 = 3432 := ⟨rfl, rfl⟩

/-- Genesis 11:12 (Pym 31, 2813). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Het, .Yod],
    [.Het, .Mem, .Shin],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Het]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 31 ∧ verseTotal .Hebrew v0_278 = 2813 := ⟨rfl, rfl⟩

/-- Genesis 11:13 (Pym 58, 4391). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Het],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 58 ∧ verseTotal .Hebrew v0_279 = 4391 := ⟨rfl, rfl⟩

/-- Genesis 11:14 (Pym 24, 2126). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het],
    [.Het, .Yod],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Resh]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 24 ∧ verseTotal .Hebrew v0_280 = 2126 := ⟨rfl, rfl⟩

/-- Genesis 11:15 (Pym 55, 4058). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 55 ∧ verseTotal .Hebrew v0_281 = 4058 := ⟨rfl, rfl⟩

/-- Genesis 11:16 (Pym 30, 2190). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Gimel]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 30 ∧ verseTotal .Hebrew v0_282 = 2190 := ⟨rfl, rfl⟩

/-- Genesis 11:17 (Pym 56, 3838). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Gimel],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 56 ∧ verseTotal .Hebrew v0_283 = 3838 := ⟨rfl, rfl⟩

/-- Genesis 11:18 (Pym 25, 1915). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Pe, .Lamed, .Gimel],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Vav]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 25 ∧ verseTotal .Hebrew v0_284 = 1915 := ⟨rfl, rfl⟩

/-- Genesis 11:19 (Pym 52, 3748). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Pe, .Lamed, .Gimel],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Vav],
    [.Tav, .Shin, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 52 ∧ verseTotal .Hebrew v0_285 = 3748 := ⟨rfl, rfl⟩

/-- Genesis 11:20 (Pym 31, 3067). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Resh, .Ayin, .Vav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Resh, .Vav, .Gimel]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 31 ∧ verseTotal .Hebrew v0_286 = 3067 := ⟨rfl, rfl⟩

/-- Genesis 11:21 (Pym 53, 3746). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Resh, .Ayin, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Resh, .Vav, .Gimel],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 53 ∧ verseTotal .Hebrew v0_287 = 3746 := ⟨rfl, rfl⟩

/-- Genesis 11:22 (Pym 27, 2299). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Shin, .Resh, .Vav, .Gimel],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Het, .Vav, .Resh]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 27 ∧ verseTotal .Hebrew v0_288 = 2299 := ⟨rfl, rfl⟩

/-- Genesis 11:23 (Pym 46, 2956). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Shin, .Resh, .Vav, .Gimel],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Vav, .Resh],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 46 ∧ verseTotal .Hebrew v0_289 = 2956 := ⟨rfl, rfl⟩

/-- Genesis 11:24 (Pym 30, 3114). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Nun, .Het, .Vav, .Resh],
    [.Tav, .Shin, .Ayin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Tav, .Resh, .Het]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 30 ∧ verseTotal .Hebrew v0_290 = 3114 := ⟨rfl, rfl⟩

/-- Genesis 11:25 (Pym 54, 4711). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Nun, .Het, .Vav, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Tav, .Resh, .Het],
    [.Tav, .Shin, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 54 ∧ verseTotal .Hebrew v0_291 = 4711 := ⟨rfl, rfl⟩

/-- Genesis 11:26 (Pym 38, 3446). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Tav, .Resh, .Het],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .NunFinal]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 38 ∧ verseTotal .Hebrew v0_292 = 3446 := ⟨rfl, rfl⟩

/-- Genesis 11:27 (Pym 52, 4886). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav],
    [.Tav, .Resh, .Het],
    [.Tav, .Resh, .Het],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .NunFinal],
    [.Vav, .He, .Resh, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Tet]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 52 ∧ verseTotal .Hebrew v0_293 = 4886 := ⟨rfl, rfl⟩

/-- Genesis 11:28 (Pym 38, 2940). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tav, .Resh, .Het],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .Vav],
    [.Bet, .Alef, .Vav, .Resh],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 38 ∧ verseTotal .Hebrew v0_294 = 2940 := ⟨rfl, rfl⟩

/-- Genesis 11:29 (Pym 66, 5191). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .Nun, .Het, .Vav, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Nun, .Het, .Vav, .Resh],
    [.Mem, .Lamed, .Kaf, .He],
    [.Bet, .Tav],
    [.He, .Resh, .NunFinal],
    [.Alef, .Bet, .Yod],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Bet, .Yod],
    [.Yod, .Samekh, .Kaf, .He]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 66 ∧ verseTotal .Hebrew v0_295 = 5191 := ⟨rfl, rfl⟩

/-- Genesis 11:30 (Pym 19, 1442). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .Resh, .Yod],
    [.Ayin, .Qof, .Resh, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Vav, .Lamed, .Dalet]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 19 ∧ verseTotal .Hebrew v0_296 = 1442 := ⟨rfl, rfl⟩

/-- Genesis 11:31 (Pym 98, 7840). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Tav, .Resh, .Het],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Vav, .Tet],
    [.Bet, .NunFinal],
    [.He, .Resh, .NunFinal],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Vav, .Resh],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Het, .Resh, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 98 ∧ verseTotal .Hebrew v0_297 = 7840 := ⟨rfl, rfl⟩

/-- Genesis 11:32 (Pym 38, 3629). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod],
    [.Tav, .Resh, .Het],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Tav, .Resh, .Het],
    [.Bet, .Het, .Resh, .NunFinal]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 38 ∧ verseTotal .Hebrew v0_298 = 3629 := ⟨rfl, rfl⟩

/-- Genesis 12:1 (Pym 54, 3095). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .Mem, .Mem, .Vav, .Lamed, .Dalet, .Tav, .KafFinal],
    [.Vav, .Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Alef, .KafFinal]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 54 ∧ verseTotal .Hebrew v0_299 = 3095 := ⟨rfl, rfl⟩

/-- Genesis 12:2 (Pym 36, 1400). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Shin, .KafFinal],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Alef, .Gimel, .Dalet, .Lamed, .He],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Resh, .Kaf, .He]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 36 ∧ verseTotal .Hebrew v0_300 = 1400 := ⟨rfl, rfl⟩

/-- Genesis 12:3 (Pym 41, 2193). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .He],
    [.Mem, .Bet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Vav, .Mem, .Qof, .Lamed, .Lamed, .KafFinal],
    [.Alef, .Alef, .Resh],
    [.Vav, .Nun, .Bet, .Resh, .Kaf, .Vav],
    [.Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 41 ∧ verseTotal .Hebrew v0_301 = 2193 := ⟨rfl, rfl⟩

/-- Genesis 12:4 (Pym 65, 4256). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Vav, .Tet],
    [.Vav, .Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Mem, .Het, .Resh, .NunFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 65 ∧ verseTotal .Hebrew v0_302 = 4256 := ⟨rfl, rfl⟩

/-- Genesis 12:5 (Pym 93, 8133). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Vav, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Kaf, .Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Shin, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Het, .Resh, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 93 ∧ verseTotal .Hebrew v0_303 = 8133 := ⟨rfl, rfl⟩

/-- Genesis 12:6 (Pym 45, 2368). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Mem, .Vav, .Resh, .He],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Alef, .Zayin],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 45 ∧ verseTotal .Hebrew v0_304 = 2368 := ⟨rfl, rfl⟩

/-- Genesis 12:7 (Pym 61, 3491). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 61 ∧ verseTotal .Hebrew v0_305 = 3491 := ⟨rfl, rfl⟩

/-- Genesis 12:8 (Pym 72, 3918). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Tav, .Qof],
    [.Mem, .Shin, .MemFinal],
    [.He, .He, .Resh, .He],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Tet],
    [.Alef, .He, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Yod],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 72 ∧ verseTotal .Hebrew v0_306 = 3918 := ⟨rfl, rfl⟩

/-- Genesis 12:9 (Pym 22, 707). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Nun, .Samekh, .Vav, .Ayin],
    [.He, .Nun, .Gimel, .Bet, .He]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 22 ∧ verseTotal .Hebrew v0_307 = 707 := ⟨rfl, rfl⟩

/-- Genesis 12:10 (Pym 44, 2649). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 44 ∧ verseTotal .Hebrew v0_308 = 2649 := ⟨rfl, rfl⟩

/-- Genesis 12:11 (Pym 61, 4876). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Alef, .Shin, .Tav, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Shin, .He],
    [.Yod, .Pe, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.Alef, .Tav]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 61 ∧ verseTotal .Hebrew v0_309 = 4876 := ⟨rfl, rfl⟩

/-- Genesis 12:12 (Pym 47, 3539). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Vav, .He, .Resh, .Gimel, .Vav],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .KafFinal],
    [.Yod, .Het, .Yod, .Vav]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 47 ∧ verseTotal .Hebrew v0_310 = 3539 := ⟨rfl, rfl⟩

/-- Genesis 12:13 (Pym 42, 2637). -/
def v0_311 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Yod],
    [.Nun, .Alef],
    [.Alef, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Yod],
    [.Bet, .Ayin, .Bet, .Vav, .Resh, .KafFinal],
    [.Vav, .Het, .Yod, .Tav, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Gimel, .Lamed, .Lamed, .KafFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 42 ∧ verseTotal .Hebrew v0_311 = 2637 := ⟨rfl, rfl⟩

/-- Genesis 12:14 (Pym 46, 2190). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Vav, .Alef],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .Pe, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 46 ∧ verseTotal .Hebrew v0_312 = 2190 := ⟨rfl, rfl⟩

/-- Genesis 12:15 (Pym 45, 3965). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .He],
    [.Shin, .Resh, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Tav, .Qof, .Het],
    [.He, .Alef, .Shin, .He],
    [.Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 45 ∧ verseTotal .Hebrew v0_313 = 3965 := ⟨rfl, rfl⟩

/-- Genesis 12:16 (Pym 58, 3332). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Bet, .Resh, .MemFinal],
    [.He, .Yod, .Tet, .Yod, .Bet],
    [.Bet, .Ayin, .Bet, .Vav, .Resh, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Het, .Tav],
    [.Vav, .Alef, .Tav, .Nun, .Tav],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 58 ∧ verseTotal .Hebrew v0_314 = 3332 := ⟨rfl, rfl⟩

/-- Genesis 12:17 (Pym 47, 3766). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Gimel, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Nun, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Resh, .Yod],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 47 ∧ verseTotal .Hebrew v0_315 = 3766 := ⟨rfl, rfl⟩

/-- Genesis 12:18 (Pym 50, 3796). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Yod],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 50 ∧ verseTotal .Hebrew v0_316 = 3796 := ⟨rfl, rfl⟩

/-- Genesis 12:19 (Pym 43, 3470). -/
def v0_317 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Het, .Tav, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Qof, .Het],
    [.Vav, .Lamed, .KafFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 43 ∧ verseTotal .Hebrew v0_317 = 3470 := ⟨rfl, rfl⟩

/-- Genesis 12:20 (Pym 43, 3859). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 43 ∧ verseTotal .Hebrew v0_318 = 3859 := ⟨rfl, rfl⟩

/-- Genesis 13:1 (Pym 42, 2329). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Vav, .Tet],
    [.Ayin, .Mem, .Vav],
    [.He, .Nun, .Gimel, .Bet, .He]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 42 ∧ verseTotal .Hebrew v0_319 = 2329 := ⟨rfl, rfl⟩

/-- Genesis 13:2 (Pym 25, 701). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .MemFinal],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Mem, .Qof, .Nun, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Zayin, .He, .Bet]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 25 ∧ verseTotal .Hebrew v0_320 = 701 := ⟨rfl, rfl⟩

/-- Genesis 13:3 (Pym 61, 3170). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Samekh, .Ayin, .Yod, .Vav],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Alef, .He, .Lamed, .He],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Yod]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 61 ∧ verseTotal .Hebrew v0_321 = 3170 := ⟨rfl, rfl⟩

/-- Genesis 13:4 (Pym 43, 3321). -/
def v0_322 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 43 ∧ verseTotal .Hebrew v0_322 = 3321 := ⟨rfl, rfl⟩

/-- Genesis 13:5 (Pym 33, 1389). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Tet],
    [.He, .He, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.He, .Yod, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Alef, .He, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 33 ∧ verseTotal .Hebrew v0_323 = 1389 := ⟨rfl, rfl⟩

/-- Genesis 13:6 (Pym 48, 3566). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Resh, .Kaf, .Vav, .Shin, .MemFinal],
    [.Resh, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 48 ∧ verseTotal .Hebrew v0_324 = 3566 := ⟨rfl, rfl⟩

/-- Genesis 13:7 (Pym 57, 2743). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Yod, .Bet],
    [.Bet, .Yod, .NunFinal],
    [.Resh, .Ayin, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Resh, .Ayin, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.Lamed, .Vav, .Tet],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Alef, .Zayin],
    [.Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 57 ∧ verseTotal .Hebrew v0_325 = 2743 := ⟨rfl, rfl⟩

/-- Genesis 13:8 (Pym 67, 2821). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Vav, .Tet],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .He, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .He],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Resh, .Ayin, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Resh, .Ayin, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 67 ∧ verseTotal .Hebrew v0_326 = 2821 := ⟨rfl, rfl⟩

/-- Genesis 13:9 (Pym 53, 2146). -/
def v0_327 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Pe, .Resh, .Dalet],
    [.Nun, .Alef],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Alef, .MemFinal],
    [.He, .Shin, .Mem, .Alef, .Lamed],
    [.Vav, .Alef, .Yod, .Mem, .Nun, .He],
    [.Vav, .Alef, .MemFinal],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Alef, .Shin, .Mem, .Alef, .Yod, .Lamed, .He]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 53 ∧ verseTotal .Hebrew v0_327 = 2146 := ⟨rfl, rfl⟩

/-- Genesis 13:10 (Pym 85, 5925). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Lamed, .Vav, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Kaf, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .He],
    [.Mem, .Shin, .Qof, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Het, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Resh, .He],
    [.Kaf, .Gimel, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Kaf, .He],
    [.Tsadi, .Ayin, .Resh]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 85 ∧ verseTotal .Hebrew v0_328 = 5925 := ⟨rfl, rfl⟩

/-- Genesis 13:11 (Pym 49, 2424). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Vav, .Tet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Kaf, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Lamed, .Vav, .Tet],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Vav, .Yod, .Pe, .Resh, .Dalet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 49 ∧ verseTotal .Hebrew v0_329 = 2424 := ⟨rfl, rfl⟩

/-- Genesis 13:12 (Pym 40, 2158). -/
def v0_330 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Lamed, .Vav, .Tet],
    [.Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Kaf, .Kaf, .Resh],
    [.Vav, .Yod, .Alef, .He, .Lamed],
    [.Ayin, .Dalet],
    [.Samekh, .Dalet, .MemFinal]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 40 ∧ verseTotal .Hebrew v0_330 = 2158 := ⟨rfl, rfl⟩

/-- Genesis 13:13 (Pym 26, 966). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Samekh, .Dalet, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 26 ∧ verseTotal .Hebrew v0_331 = 966 := ⟨rfl, rfl⟩

/-- Genesis 13:14 (Pym 75, 4015). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Pe, .Resh, .Dalet],
    [.Lamed, .Vav, .Tet],
    [.Mem, .Ayin, .Mem, .Vav],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Shin, .MemFinal],
    [.Tsadi, .Pe, .Nun, .He],
    [.Vav, .Nun, .Gimel, .Bet, .He],
    [.Vav, .Qof, .Dalet, .Mem, .He],
    [.Vav, .Yod, .Mem, .He]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 75 ∧ verseTotal .Hebrew v0_332 = 4015 := ⟨rfl, rfl⟩

/-- Genesis 13:15 (Pym 38, 2999). -/
def v0_333 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 38 ∧ verseTotal .Hebrew v0_333 = 2999 := ⟨rfl, rfl⟩

/-- Genesis 13:16 (Pym 55, 5057). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .MemFinal],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Yod, .Mem, .Nun, .He]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 55 ∧ verseTotal .Hebrew v0_334 = 5057 := ⟨rfl, rfl⟩

/-- Genesis 13:17 (Pym 32, 1992). -/
def v0_335 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.He, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Resh, .Kaf, .He],
    [.Vav, .Lamed, .Resh, .Het, .Bet, .He],
    [.Kaf, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .Nun, .Nun, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 32 ∧ verseTotal .Hebrew v0_335 = 1992 := ⟨rfl, rfl⟩

/-- Genesis 13:18 (Pym 50, 2296). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .He, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Alef, .Lamed, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 50 ∧ verseTotal .Hebrew v0_336 = 2296 := ⟨rfl, rfl⟩

/-- Genesis 14:1 (Pym 58, 3235). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Mem, .Resh, .Pe, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Nun, .Ayin, .Resh],
    [.Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Samekh, .Resh],
    [.Kaf, .Dalet, .Resh, .Lamed, .Ayin, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Tav, .Dalet, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 58 ∧ verseTotal .Hebrew v0_337 = 3235 := ⟨rfl, rfl⟩

/-- Genesis 14:2 (Pym 71, 4608). -/
def v0_338 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Tav],
    [.Bet, .Resh, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Resh, .Shin, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Resh, .He],
    [.Shin, .Nun, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Mem, .He],
    [.Vav, .Shin, .Mem, .Alef, .Bet, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Bet, .Yod, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Ayin],
    [.He, .Yod, .Alef],
    [.Tsadi, .Ayin, .Resh]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 71 ∧ verseTotal .Hebrew v0_338 = 4608 := ⟨rfl, rfl⟩

/-- Genesis 14:3 (Pym 28, 1047). -/
def v0_339 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Het, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Qof],
    [.He, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 28 ∧ verseTotal .Hebrew v0_339 = 1047 := ⟨rfl, rfl⟩

/-- Genesis 14:4 (Pym 39, 4543). -/
def v0_340 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Dalet, .Resh, .Lamed, .Ayin, .Mem, .Resh],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Resh, .Dalet, .Vav]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 39 ∧ verseTotal .Hebrew v0_340 = 4543 := ⟨rfl, rfl⟩

/-- Genesis 14:5 (Pym 88, 7498). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Alef],
    [.Kaf, .Dalet, .Resh, .Lamed, .Ayin, .Mem, .Resh],
    [.Vav, .He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Bet, .Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Qof, .Resh, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .Vav, .Zayin, .Yod, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .He],
    [.Qof, .Resh, .Yod, .Tav, .Yod, .MemFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 88 ∧ verseTotal .Hebrew v0_341 = 7498 := ⟨rfl, rfl⟩

/-- Genesis 14:6 (Pym 35, 2955). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Resh, .Yod],
    [.Bet, .He, .Resh, .Resh, .MemFinal],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 35 ∧ verseTotal .Hebrew v0_342 = 2955 := ⟨rfl, rfl⟩

/-- Genesis 14:7 (Pym 64, 4315). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Dalet, .He],
    [.He, .Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Het, .Tsadi, .Tsadi, .NunFinal],
    [.Tav, .Mem, .Resh]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 64 ∧ verseTotal .Hebrew v0_343 = 4315 := ⟨rfl, rfl⟩

/-- Genesis 14:8 (Pym 71, 3123). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Resh, .He],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Mem, .He],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Bet, .Yod, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Ayin],
    [.He, .Vav, .Alef],
    [.Tsadi, .Ayin, .Resh],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 71 ∧ verseTotal .Hebrew v0_344 = 3123 := ⟨rfl, rfl⟩

/-- Genesis 14:9 (Pym 71, 4732). -/
def v0_345 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Dalet, .Resh, .Lamed, .Ayin, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Tav, .Dalet, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Pe, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Nun, .Ayin, .Resh],
    [.Vav, .Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Samekh, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Mem, .Shin, .He]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 71 ∧ verseTotal .Hebrew v0_345 = 4732 := ⟨rfl, rfl⟩

/-- Genesis 14:10 (Pym 58, 4091). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Qof],
    [.He, .Shin, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Tav],
    [.Bet, .Alef, .Resh, .Tav],
    [.Het, .Mem, .Resh],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Mem, .Resh, .He],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .He],
    [.Nun, .Samekh, .Vav]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 58 ∧ verseTotal .Hebrew v0_346 = 4091 := ⟨rfl, rfl⟩

/-- Genesis 14:11 (Pym 34, 2146). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Kaf, .Shin],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Mem, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 34 ∧ verseTotal .Hebrew v0_347 = 2146 := ⟨rfl, rfl⟩

/-- Genesis 14:12 (Pym 42, 2331). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Tet],
    [.Vav, .Alef, .Tav],
    [.Resh, .Kaf, .Shin, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Samekh, .Dalet, .MemFinal]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 42 ∧ verseTotal .Hebrew v0_348 = 2331 := ⟨rfl, rfl⟩

/-- Genesis 14:13 (Pym 73, 3487). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Pe, .Lamed, .Yod, .Tet],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Bet, .Resh, .MemFinal],
    [.He, .Ayin, .Bet, .Resh, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Alef, .Lamed, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Het, .Yod],
    [.Alef, .Shin, .Kaf, .Lamed],
    [.Vav, .Alef, .Het, .Yod],
    [.Ayin, .Nun, .Resh],
    [.Vav, .He, .MemFinal],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 73 ∧ verseTotal .Hebrew v0_349 = 3487 := ⟨rfl, rfl⟩

/-- Genesis 14:14 (Pym 64, 4860). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .He],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Qof],
    [.Alef, .Tav],
    [.Het, .Nun, .Yod, .Kaf, .Yod, .Vav],
    [.Yod, .Lamed, .Yod, .Dalet, .Yod],
    [.Bet, .Yod, .Tav, .Vav],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Ayin, .Dalet],
    [.Dalet, .NunFinal]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 64 ∧ verseTotal .Hebrew v0_350 = 4860 := ⟨rfl, rfl⟩

/-- Genesis 14:15 (Pym 52, 2391). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Qof],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .MemFinal],
    [.Ayin, .Dalet],
    [.Het, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Shin, .Mem, .Alef, .Lamed],
    [.Lamed, .Dalet, .Mem, .Shin, .Qof]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 52 ∧ verseTotal .Hebrew v0_351 = 2391 := ⟨rfl, rfl⟩

/-- Genesis 14:16 (Pym 49, 4040). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Shin],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Tet],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Resh, .Kaf, .Shin, .Vav],
    [.He, .Shin, .Yod, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 49 ∧ verseTotal .Hebrew v0_352 = 4040 := ⟨rfl, rfl⟩

/-- Genesis 14:17 (Pym 71, 5336). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Vav, .Bet, .Vav],
    [.Mem, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Dalet, .Resh, .Lamed, .Ayin, .Mem, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Qof],
    [.Shin, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Ayin, .Mem, .Qof],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 71 ∧ verseTotal .Hebrew v0_353 = 5336 := ⟨rfl, rfl⟩

/-- Genesis 14:18 (Pym 41, 1346). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Kaf, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 41 ∧ verseTotal .Hebrew v0_354 = 1346 := ⟨rfl, rfl⟩

/-- Genesis 14:19 (Pym 39, 2046). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Lamed, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Qof, .Nun, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 39 ∧ verseTotal .Hebrew v0_355 = 2046 := ⟨rfl, rfl⟩

/-- Genesis 14:20 (Pym 39, 2583). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Gimel, .NunFinal],
    [.Tsadi, .Resh, .Yod, .KafFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Mem, .Kaf, .Lamed]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 39 ∧ verseTotal .Hebrew v0_356 = 2583 := ⟨rfl, rfl⟩

/-- Genesis 14:21 (Pym 34, 2339). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Tav, .NunFinal],
    [.Lamed, .Yod],
    [.He, .Nun, .Pe, .Shin],
    [.Vav, .He, .Resh, .Kaf, .Shin],
    [.Qof, .Het],
    [.Lamed, .KafFinal]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 34 ∧ verseTotal .Hebrew v0_357 = 2339 := ⟨rfl, rfl⟩

/-- Genesis 14:22 (Pym 50, 2510). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.He, .Resh, .Yod, .Mem, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Qof, .Nun, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 50 ∧ verseTotal .Hebrew v0_358 = 2510 := ⟨rfl, rfl⟩

/-- Genesis 14:23 (Pym 52, 4025). -/
def v0_359 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Mem, .Het, .Vav, .Tet],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Resh, .Vav, .KafFinal],
    [.Nun, .Ayin, .Lamed],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Qof, .Het],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.He, .Ayin, .Shin, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 52 ∧ verseTotal .Hebrew v0_359 = 4025 := ⟨rfl, rfl⟩

/-- Genesis 14:24 (Pym 62, 4177). -/
def v0_360 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Resh, .Qof],
    [.Alef, .Shin, .Resh],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Lamed, .Qof],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav, .Yod],
    [.Ayin, .Nun, .Resh],
    [.Alef, .Shin, .Kaf, .Lamed],
    [.Vav, .Mem, .Mem, .Resh, .Alef],
    [.He, .MemFinal],
    [.Yod, .Qof, .Het, .Vav],
    [.Het, .Lamed, .Qof, .MemFinal]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 62 ∧ verseTotal .Hebrew v0_360 = 4177 := ⟨rfl, rfl⟩

/-- Genesis 15:1 (Pym 68, 3276). -/
def v0_361 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .Mem, .Het, .Zayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Gimel, .NunFinal],
    [.Lamed, .KafFinal],
    [.Shin, .Kaf, .Resh, .KafFinal],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 68 ∧ verseTotal .Hebrew v0_361 = 3276 := ⟨rfl, rfl⟩

/-- Genesis 15:2 (Pym 61, 3858). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Resh, .Yod, .Resh, .Yod],
    [.Vav, .Bet, .NunFinal],
    [.Mem, .Shin, .Qof],
    [.Bet, .Yod, .Tav, .Yod],
    [.He, .Vav, .Alef],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 61 ∧ verseTotal .Hebrew v0_362 = 3858 := ⟨rfl, rfl⟩

/-- Genesis 15:3 (Pym 39, 3225). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.He, .NunFinal],
    [.Lamed, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Tav, .He],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .He, .Nun, .He],
    [.Bet, .NunFinal],
    [.Bet, .Yod, .Tav, .Yod],
    [.Yod, .Vav, .Resh, .Shin],
    [.Alef, .Tav, .Yod]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 39 ∧ verseTotal .Hebrew v0_363 = 3225 := ⟨rfl, rfl⟩

/-- Genesis 15:4 (Pym 51, 2604). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Shin, .KafFinal],
    [.Zayin, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Ayin, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Yod, .Resh, .Shin, .KafFinal]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 51 ∧ verseTotal .Hebrew v0_364 = 2604 := ⟨rfl, rfl⟩

/-- Genesis 15:5 (Pym 70, 3760). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Bet, .Tet],
    [.Nun, .Alef],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Vav, .Samekh, .Pe, .Resh],
    [.He, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Samekh, .Pe, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .Resh, .Ayin, .KafFinal]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 70 ∧ verseTotal .Hebrew v0_365 = 3760 := ⟨rfl, rfl⟩

/-- Genesis 15:6 (Pym 22, 696). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Mem, .NunFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Shin, .Bet, .He],
    [.Lamed, .Vav],
    [.Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 22 ∧ verseTotal .Hebrew v0_366 = 696 := ⟨rfl, rfl⟩

/-- Genesis 15:7 (Pym 55, 4970). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod, .KafFinal],
    [.Mem, .Alef, .Vav, .Resh],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 55 ∧ verseTotal .Hebrew v0_367 = 4970 := ⟨rfl, rfl⟩

/-- Genesis 15:8 (Pym 27, 1066). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .He],
    [.Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Resh, .Shin, .Nun, .He]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 27 ∧ verseTotal .Hebrew v0_368 = 1066 := ⟨rfl, rfl⟩

/-- Genesis 15:9 (Pym 47, 4163). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Qof, .Het, .He],
    [.Lamed, .Yod],
    [.Ayin, .Gimel, .Lamed, .He],
    [.Mem, .Shin, .Lamed, .Shin, .Tav],
    [.Vav, .Ayin, .Zayin],
    [.Mem, .Shin, .Lamed, .Shin, .Tav],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Mem, .Shin, .Lamed, .Shin],
    [.Vav, .Tav, .Resh],
    [.Vav, .Gimel, .Vav, .Zayin, .Lamed]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 47 ∧ verseTotal .Hebrew v0_369 = 4163 := ⟨rfl, rfl⟩

/-- Genesis 15:10 (Pym 57, 5946). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Tav, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Tav, .Resh, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Tav, .Resh]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 57 ∧ verseTotal .Hebrew v0_370 = 5946 := ⟨rfl, rfl⟩

/-- Genesis 15:11 (Pym 27, 1754). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Ayin, .Yod, .Tet],
    [.Ayin, .Lamed],
    [.He, .Pe, .Gimel, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Bet, .Resh, .MemFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 27 ∧ verseTotal .Hebrew v0_371 = 1754 := ⟨rfl, rfl⟩

/-- Genesis 15:12 (Pym 52, 3051). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Shin, .Mem, .Shin],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Vav, .Tav, .Resh, .Dalet, .Mem, .He],
    [.Nun, .Pe, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Mem, .He],
    [.Het, .Shin, .Kaf, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Nun, .Pe, .Lamed, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 52 ∧ verseTotal .Hebrew v0_372 = 3051 := ⟨rfl, rfl⟩

/-- Genesis 15:13 (Pym 61, 3823). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Bet, .Resh, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Gimel, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Vav, .Ayin, .Nun, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 61 ∧ verseTotal .Hebrew v0_373 = 3823 := ⟨rfl, rfl⟩

/-- Genesis 15:14 (Pym 42, 2169). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Dalet, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Resh, .Kaf, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 42 ∧ verseTotal .Hebrew v0_374 = 2169 := ⟨rfl, rfl⟩

/-- Genesis 15:15 (Pym 33, 2706). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Tav, .Qof, .Bet, .Resh],
    [.Bet, .Shin, .Yod, .Bet, .He],
    [.Tet, .Vav, .Bet, .He]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 33 ∧ verseTotal .Hebrew v0_375 = 2706 := ⟨rfl, rfl⟩

/-- Genesis 15:16 (Pym 37, 1839). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Resh],
    [.Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.He, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .MemFinal],
    [.Ayin, .Vav, .NunFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Ayin, .Dalet],
    [.He, .Nun, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 37 ∧ verseTotal .Hebrew v0_376 = 1839 := ⟨rfl, rfl⟩

/-- Genesis 15:17 (Pym 56, 3538). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Alef, .He],
    [.Vav, .Ayin, .Lamed, .Tet, .He],
    [.He, .Yod, .He],
    [.Vav, .He, .Nun, .He],
    [.Tav, .Nun, .Vav, .Resh],
    [.Ayin, .Shin, .NunFinal],
    [.Vav, .Lamed, .Pe, .Yod, .Dalet],
    [.Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.He, .Gimel, .Zayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 56 ∧ verseTotal .Hebrew v0_377 = 3538 := ⟨rfl, rfl⟩

/-- Genesis 15:18 (Pym 73, 6531). -/
def v0_378 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .Nun, .He, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Nun, .He, .Resh],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 73 ∧ verseTotal .Hebrew v0_378 = 6531 := ⟨rfl, rfl⟩

/-- Genesis 15:19 (Pym 24, 1771). -/
def v0_379 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Qof, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Nun, .Zayin, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Dalet, .Mem, .Nun, .Yod]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 24 ∧ verseTotal .Hebrew v0_379 = 1771 := ⟨rfl, rfl⟩

/-- Genesis 15:20 (Pym 24, 2282). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 24 ∧ verseTotal .Hebrew v0_380 = 2282 := ⟨rfl, rfl⟩

/-- Genesis 15:21 (Pym 35, 2703). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Resh, .Gimel, .Shin, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 35 ∧ verseTotal .Hebrew v0_381 = 2703 := ⟨rfl, rfl⟩

/-- Genesis 16:1 (Pym 38, 3309). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Yod],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .He],
    [.Shin, .Pe, .Het, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .Tav],
    [.Vav, .Shin, .Mem, .He],
    [.He, .Gimel, .Resh]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 38 ∧ verseTotal .Hebrew v0_382 = 3309 := ⟨rfl, rfl⟩

/-- Genesis 16:2 (Pym 71, 4930). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Ayin, .Tsadi, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Dalet, .Tav],
    [.Bet, .Alef],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Pe, .Het, .Tav, .Yod],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Alef, .Bet, .Nun, .He],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Shin, .Resh, .Yod]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 71 ∧ verseTotal .Hebrew v0_383 = 4930 := ⟨rfl, rfl⟩

/-- Genesis 16:3 (Pym 78, 8996). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Shin, .Resh, .Yod],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Resh],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .Tav],
    [.Shin, .Pe, .Het, .Tav, .He],
    [.Mem, .Qof, .TsadiFinal],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Yod, .Shin, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 78 ∧ verseTotal .Hebrew v0_384 = 8996 := ⟨rfl, rfl⟩

/-- Genesis 16:4 (Pym 38, 3409). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Gimel, .Resh],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Resh, .Alef],
    [.Kaf, .Yod],
    [.He, .Resh, .Tav, .He],
    [.Vav, .Tav, .Qof, .Lamed],
    [.Gimel, .Bet, .Resh, .Tav, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 38 ∧ verseTotal .Hebrew v0_385 = 3409 := ⟨rfl, rfl⟩

/-- Genesis 16:5 (Pym 78, 5684). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Het, .Mem, .Samekh, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Shin, .Pe, .Het, .Tav, .Yod],
    [.Bet, .Het, .Yod, .Qof, .KafFinal],
    [.Vav, .Tav, .Resh, .Alef],
    [.Kaf, .Yod],
    [.He, .Resh, .Tav, .He],
    [.Vav, .Alef, .Qof, .Lamed],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He],
    [.Yod, .Shin, .Pe, .Tet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 78 ∧ verseTotal .Hebrew v0_386 = 5684 := ⟨rfl, rfl⟩

/-- Genesis 16:6 (Pym 59, 4386). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Nun, .He],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Ayin, .Shin, .Yod],
    [.Lamed, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Tav, .Ayin, .Nun, .He],
    [.Shin, .Resh, .Yod],
    [.Vav, .Tav, .Bet, .Resh, .Het],
    [.Mem, .Pe, .Nun, .Yod, .He]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 59 ∧ verseTotal .Hebrew v0_387 = 4386 := ⟨rfl, rfl⟩

/-- Genesis 16:7 (Pym 41, 1809). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .NunFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Shin, .Vav, .Resh]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 41 ∧ verseTotal .Hebrew v0_388 = 1809 := ⟨rfl, rfl⟩

/-- Genesis 16:8 (Pym 56, 5394). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Resh],
    [.Shin, .Pe, .Het, .Tav],
    [.Shin, .Resh, .Yod],
    [.Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.Bet, .Alef, .Tav],
    [.Vav, .Alef, .Nun, .He],
    [.Tav, .Lamed, .Kaf, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Resh, .Yod],
    [.Gimel, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Resh, .Het, .Tav]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 56 ∧ verseTotal .Hebrew v0_389 = 5394 := ⟨rfl, rfl⟩

/-- Genesis 16:9 (Pym 39, 2761). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Vav, .Bet, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Resh, .Tav, .KafFinal],
    [.Vav, .He, .Tav, .Ayin, .Nun, .Yod],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet, .Yod, .He]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 39 ∧ verseTotal .Hebrew v0_390 = 2761 := ⟨rfl, rfl⟩

/-- Genesis 16:10 (Pym 39, 2156). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Resh, .Bet, .He],
    [.Alef, .Resh, .Bet, .He],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Mem, .Resh, .Bet]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 39 ∧ verseTotal .Hebrew v0_391 = 2156 := ⟨rfl, rfl⟩

/-- Genesis 16:11 (Pym 57, 3347). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .KafFinal],
    [.He, .Resh, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Tav],
    [.Bet, .NunFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Ayin, .Nun, .Yod, .KafFinal]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 57 ∧ verseTotal .Hebrew v0_392 = 3347 := ⟨rfl, rfl⟩

/-- Genesis 16:12 (Pym 43, 1225). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Pe, .Resh, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Vav, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Bet, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Yod, .Shin, .Kaf, .NunFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 43 ∧ verseTotal .Hebrew v0_393 = 1225 := ⟨rfl, rfl⟩

/-- Genesis 16:13 (Pym 51, 3428). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .He],
    [.He, .Gimel, .MemFinal],
    [.He, .Lamed, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Resh, .Alef, .Yod]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 51 ∧ verseTotal .Hebrew v0_394 = 3428 := ⟨rfl, rfl⟩

/-- Genesis 16:14 (Pym 36, 1966). -/
def v0_395 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Bet, .Alef, .Resh],
    [.Bet, .Alef, .Resh],
    [.Lamed, .Het, .Yod],
    [.Resh, .Alef, .Yod],
    [.He, .Nun, .He],
    [.Bet, .Yod, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Resh, .Dalet]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 36 ∧ verseTotal .Hebrew v0_395 = 1966 := ⟨rfl, rfl⟩

/-- Genesis 16:15 (Pym 44, 3140). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.He, .Gimel, .Resh],
    [.Lamed, .Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.He, .Gimel, .Resh],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 44 ∧ verseTotal .Hebrew v0_396 = 3140 := ⟨rfl, rfl⟩

/-- Genesis 16:16 (Pym 42, 3871). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Lamed, .Dalet, .Tav],
    [.He, .Gimel, .Resh],
    [.Alef, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Lamed, .Alef, .Bet, .Resh, .MemFinal]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 42 ∧ verseTotal .Hebrew v0_397 = 3871 := ⟨rfl, rfl⟩

/-- Genesis 17:1 (Pym 74, 5050). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.He, .Tav, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .He, .Yod, .He],
    [.Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 74 ∧ verseTotal .Hebrew v0_398 = 5050 := ⟨rfl, rfl⟩

/-- Genesis 17:2 (Pym 35, 1977). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Alef, .Resh, .Bet, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 35 ∧ verseTotal .Hebrew v0_399 = 1977 := ⟨rfl, rfl⟩
