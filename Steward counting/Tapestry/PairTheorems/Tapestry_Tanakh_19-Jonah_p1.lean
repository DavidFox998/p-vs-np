/-!
# The Tapestry — Tanakh 19-Jonah, part 1 of 1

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


/-- Jonah 1:1 (Pym 27, 1139). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Nun, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tav, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 27 ∧ verseTotal .Hebrew v0_0 = 1139 := ⟨rfl, rfl⟩

/-- Jonah 1:2 (Pym 44, 2523). -/
def v0_1 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Tav, .He],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 44 ∧ verseTotal .Hebrew v0_1 = 2523 := ⟨rfl, rfl⟩

/-- Jonah 1:3 (Pym 88, 6528). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Vav, .Nun, .He],
    [.Lamed, .Bet, .Resh, .Het],
    [.Tav, .Resh, .Shin, .Yod, .Shin, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .Pe, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Nun, .Yod, .He],
    [.Bet, .Alef, .He],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Shin, .Kaf, .Resh, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Bet, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Ayin, .Mem, .He, .MemFinal],
    [.Tav, .Resh, .Shin, .Yod, .Shin, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 88 ∧ verseTotal .Hebrew v0_2 = 6528 := ⟨rfl, rfl⟩

/-- Jonah 1:4 (Pym 51, 1819). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Tet, .Yod, .Lamed],
    [.Resh, .Vav, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Samekh, .Ayin, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Nun, .Yod, .He],
    [.Het, .Shin, .Bet, .He],
    [.Lamed, .He, .Shin, .Bet, .Resh]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 51 ∧ verseTotal .Hebrew v0_3 = 1819 := ⟨rfl, rfl⟩

/-- Jonah 1:5 (Pym 94, 4311). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.He, .Mem, .Lamed, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Tet, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Nun, .Yod, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Lamed, .He, .Qof, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Vav, .Nun, .He],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Kaf, .Tav, .Yod],
    [.He, .Samekh, .Pe, .Yod, .Nun, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Vav, .Yod, .Resh, .Dalet, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 94 ∧ verseTotal .Hebrew v0_4 = 4311 := ⟨rfl, rfl⟩

/-- Jonah 1:6 (Pym 68, 3336). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Resh, .Bet],
    [.He, .Het, .Bet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Nun, .Resh, .Dalet, .MemFinal],
    [.Qof, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Tav, .Ayin, .Shin, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Alef, .Bet, .Dalet]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 68 ∧ verseTotal .Hebrew v0_5 = 3336 := ⟨rfl, rfl⟩

/-- Jonah 1:7 (Pym 77, 4382). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Pe, .Yod, .Lamed, .He],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Vav, .Nun, .Dalet, .Ayin, .He],
    [.Bet, .Shin, .Lamed, .Mem, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Vav, .Nun, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 77 ∧ verseTotal .Hebrew v0_6 = 4382 := ⟨rfl, rfl⟩

/-- Jonah 1:8 (Pym 72, 3849). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .KafFinal],
    [.Vav, .Mem, .Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Mem, .He],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Tav, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 72 ∧ verseTotal .Hebrew v0_7 = 3849 := ⟨rfl, rfl⟩

/-- Jonah 1:9 (Pym 59, 3913). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .Resh, .Alef],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Bet, .Shin, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 59 ∧ verseTotal .Hebrew v0_8 = 3913 := ⟨rfl, rfl⟩

/-- Jonah 1:10 (Pym 78, 3587). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Resh, .Het],
    [.Kaf, .Yod],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 78 ∧ verseTotal .Hebrew v0_9 = 3587 := ⟨rfl, rfl⟩

/-- Jonah 1:11 (Pym 45, 2389). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Tav, .Qof],
    [.He, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .MemFinal],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Samekh, .Ayin, .Resh]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 45 ∧ verseTotal .Hebrew v0_10 = 2389 := ⟨rfl, rfl⟩

/-- Jonah 1:12 (Pym 73, 3120). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Alef, .Vav, .Nun, .Yod],
    [.Vav, .He, .Tet, .Yod, .Lamed, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Qof],
    [.He, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Lamed, .Yod],
    [.He, .Samekh, .Ayin, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 73 ∧ verseTotal .Hebrew v0_11 = 3120 := ⟨rfl, rfl⟩

/-- Jonah 1:13 (Pym 49, 2476). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Tav, .Resh, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.He, .Yod, .Bet, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .MemFinal],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Samekh, .Ayin, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 49 ∧ verseTotal .Hebrew v0_12 = 2476 := ⟨rfl, rfl⟩

/-- Jonah 1:14 (Pym 83, 5233). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Nun, .Alef, .Bet, .Dalet, .He],
    [.Bet, .Nun, .Pe, .Shin],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Het, .Pe, .Tsadi, .Tav],
    [.Ayin, .Shin, .Yod, .Tav]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 83 ∧ verseTotal .Hebrew v0_13 = 5233 := ⟨rfl, rfl⟩

/-- Jonah 1:15 (Pym 35, 1335). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Nun, .He],
    [.Vav, .Yod, .Tet, .Lamed, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Yod, .MemFinal],
    [.Mem, .Zayin, .Ayin, .Pe, .Vav]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 35 ∧ verseTotal .Hebrew v0_14 = 1335 := ⟨rfl, rfl⟩

/-- Jonah 1:16 (Pym 51, 1972). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Dalet, .Resh, .Vav],
    [.Nun, .Dalet, .Resh, .Yod, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 51 ∧ verseTotal .Hebrew v0_15 = 1972 := ⟨rfl, rfl⟩

/-- Jonah 2:1 (Pym 57, 2874). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Gimel],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Bet, .Lamed, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Vav, .Nun, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Bet, .Mem, .Ayin, .Yod],
    [.He, .Dalet, .Gimel],
    [.Shin, .Lamed, .Shin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Lamed, .Yod, .Lamed, .Vav, .Tav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 57 ∧ verseTotal .Hebrew v0_16 = 2874 := ⟨rfl, rfl⟩

/-- Jonah 2:2 (Pym 29, 913). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Yod, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Mem, .Mem, .Ayin, .Yod],
    [.He, .Dalet, .Gimel, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 29 ∧ verseTotal .Hebrew v0_17 = 913 := ⟨rfl, rfl⟩

/-- Jonah 2:3 (Pym 49, 3776). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Mem, .Tsadi, .Resh, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Qof, .Vav, .Lamed, .Yod]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 49 ∧ verseTotal .Hebrew v0_18 = 3776 := ⟨rfl, rfl⟩

/-- Jonah 2:4 (Pym 51, 2607). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Lamed, .Yod, .Kaf, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .Lamed, .He],
    [.Bet, .Lamed, .Bet, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .He, .Resh],
    [.Yod, .Samekh, .Bet, .Bet, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Bet, .Resh, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 51 ∧ verseTotal .Hebrew v0_19 = 2607 := ⟨rfl, rfl⟩

/-- Jonah 2:5 (Pym 46, 2692). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Nun, .Gimel, .Resh, .Shin, .Tav, .Yod],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .KafFinal],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Bet, .Yod, .Tet],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .KafFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 46 ∧ verseTotal .Hebrew v0_20 = 2692 := ⟨rfl, rfl⟩

/-- Jonah 2:6 (Pym 36, 2409). -/
def v0_21 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Pe, .Vav, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Nun, .Pe, .Shin],
    [.Tav, .He, .Vav, .MemFinal],
    [.Yod, .Samekh, .Bet, .Bet, .Nun, .Yod],
    [.Samekh, .Vav, .PeFinal],
    [.Het, .Bet, .Vav, .Shin],
    [.Lamed, .Resh, .Alef, .Shin, .Yod]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 36 ∧ verseTotal .Hebrew v0_21 = 2409 := ⟨rfl, rfl⟩

/-- Jonah 2:7 (Pym 51, 3248). -/
def v0_22 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Tsadi, .Bet, .Yod],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Tav, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Resh, .Het, .Yod, .He],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Mem, .Shin, .Het, .Tav],
    [.Het, .Yod, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 51 ∧ verseTotal .Hebrew v0_22 = 3248 := ⟨rfl, rfl⟩

/-- Jonah 2:8 (Pym 48, 4096). -/
def v0_23 : VerseOf .Hebrew := [
    [.Bet, .He, .Tav, .Ayin, .Tet, .PeFinal],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .KafFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 48 ∧ verseTotal .Hebrew v0_23 = 4096 := ⟨rfl, rfl⟩

/-- Jonah 2:9 (Pym 22, 1191). -/
def v0_24 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Lamed, .Yod],
    [.Shin, .Vav, .Alef],
    [.Het, .Samekh, .Dalet, .MemFinal],
    [.Yod, .Ayin, .Zayin, .Bet, .Vav]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 22 ∧ verseTotal .Hebrew v0_24 = 1191 := ⟨rfl, rfl⟩

/-- Jonah 2:10 (Pym 43, 3081). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Tav, .Vav, .Dalet, .He],
    [.Alef, .Zayin, .Bet, .Het, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Resh, .Tav, .Yod],
    [.Alef, .Shin, .Lamed, .Mem, .He],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 43 ∧ verseTotal .Hebrew v0_25 = 3081 := ⟨rfl, rfl⟩

/-- Jonah 2:11 (Pym 29, 1262). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Gimel],
    [.Vav, .Yod, .Qof, .Alef],
    [.Alef, .Tav],
    [.Yod, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .Bet, .Shin, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 29 ∧ verseTotal .Hebrew v0_26 = 1262 := ⟨rfl, rfl⟩

/-- Jonah 3:1 (Pym 25, 1396). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Nun, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 25 ∧ verseTotal .Hebrew v0_27 = 1396 := ⟨rfl, rfl⟩

/-- Jonah 3:2 (Pym 52, 2610). -/
def v0_28 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Yod, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 52 ∧ verseTotal .Hebrew v0_28 = 2610 := ⟨rfl, rfl⟩

/-- Jonah 3:3 (Pym 63, 2913). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Vav, .Nun, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Yod, .Nun, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Yod, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .He, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 63 ∧ verseTotal .Hebrew v0_29 = 2913 := ⟨rfl, rfl⟩

/-- Jonah 3:4 (Pym 59, 2325). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Yod, .Vav, .Nun, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .He, .Lamed, .KafFinal],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Nun, .Yod, .Nun, .Vav, .He],
    [.Nun, .He, .Pe, .Kaf, .Tav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 59 ∧ verseTotal .Hebrew v0_30 = 2325 := ⟨rfl, rfl⟩

/-- Jonah 3:5 (Pym 54, 2358). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Tsadi, .Vav, .MemFinal],
    [.Vav, .Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Mem, .Gimel, .Dalet, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tet, .Nun, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 54 ∧ verseTotal .Hebrew v0_31 = 2358 := ⟨rfl, rfl⟩

/-- Jonah 3:6 (Pym 58, 3080). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Ayin],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Dalet, .Resh, .Tav, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Samekh],
    [.Shin, .Qof],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Pe, .Resh]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 58 ∧ verseTotal .Hebrew v0_32 = 3080 := ⟨rfl, rfl⟩

/-- Jonah 3:7 (Pym 81, 3147). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .Yod, .Nun, .Vav, .He],
    [.Mem, .Tet, .Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Gimel, .Dalet, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Bet, .He, .Mem, .He],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .He, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .Tet, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Tav, .Vav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 81 ∧ verseTotal .Hebrew v0_33 = 3147 := ⟨rfl, rfl⟩

/-- Jonah 3:8 (Pym 71, 3679). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Kaf, .Samekh, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Bet, .He, .Mem, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Het, .Zayin, .Qof, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .Het, .Mem, .Samekh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 71 ∧ verseTotal .Hebrew v0_34 = 3679 := ⟨rfl, rfl⟩

/-- Jonah 3:9 (Pym 38, 1446). -/
def v0_35 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Nun, .Het, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Alef, .Bet, .Dalet]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 38 ∧ verseTotal .Hebrew v0_35 = 1446 := ⟨rfl, rfl⟩

/-- Jonah 3:10 (Pym 69, 4681). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Bet, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 69 ∧ verseTotal .Hebrew v0_36 = 4681 := ⟨rfl, rfl⟩

/-- Jonah 4:1 (Pym 24, 971). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Nun, .He],
    [.Resh, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 24 ∧ verseTotal .Hebrew v0_37 = 971 := ⟨rfl, rfl⟩

/-- Jonah 4:2 (Pym 113, 6942). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Dalet, .Mem, .Tav, .Yod],
    [.Lamed, .Bet, .Resh, .Het],
    [.Tav, .Resh, .Shin, .Yod, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 113 ∧ verseTotal .Hebrew v0_38 = 6942 := ⟨rfl, rfl⟩

/-- Jonah 4:3 (Pym 35, 2218). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Mem, .Vav, .Tav, .Yod],
    [.Mem, .Het, .Yod, .Yod]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 35 ∧ verseTotal .Hebrew v0_39 = 2218 := ⟨rfl, rfl⟩

/-- Jonah 4:4 (Pym 19, 577). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .He, .Yod, .Tet, .Bet],
    [.Het, .Resh, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 19 ∧ verseTotal .Hebrew v0_40 = 577 := ⟨rfl, rfl⟩

/-- Jonah 4:5 (Pym 68, 4623). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Vav, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Samekh, .Kaf, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Bet, .Tsadi, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef, .He],
    [.Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Ayin, .Yod, .Resh]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 68 ∧ verseTotal .Hebrew v0_41 = 4623 := ⟨rfl, rfl⟩

/-- Jonah 4:6 (Pym 83, 4163). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Yod, .Qof, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Yod, .Vav, .Nun, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Tsadi, .Lamed],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Lamed, .Vav],
    [.Mem, .Resh, .Ayin, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Yod, .Vav, .Nun, .He],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Qof, .Yod, .Vav, .NunFinal],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 83 ∧ verseTotal .Hebrew v0_42 = 4163 := ⟨rfl, rfl⟩

/-- Jonah 4:7 (Pym 46, 4238). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Het, .Resh],
    [.Lamed, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Yod, .Qof, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .Yod, .Bet, .Shin]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 46 ∧ verseTotal .Hebrew v0_43 = 4238 := ⟨rfl, rfl⟩

/-- Jonah 4:8 (Pym 87, 7196). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Yod, .Mem, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Het, .Resh, .Yod, .Shin, .Yod, .Tav],
    [.Vav, .Tav, .KafFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Yod, .Vav, .Nun, .He],
    [.Vav, .Yod, .Tav, .Ayin, .Lamed, .PeFinal],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tet, .Vav, .Bet],
    [.Mem, .Vav, .Tav, .Yod],
    [.Mem, .Het, .Yod, .Yod]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 87 ∧ verseTotal .Hebrew v0_44 = 7196 := ⟨rfl, rfl⟩

/-- Jonah 4:9 (Pym 54, 2176). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Nun, .He],
    [.He, .He, .Yod, .Tet, .Bet],
    [.Het, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Qof, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Yod, .Tet, .Bet],
    [.Het, .Resh, .He],
    [.Lamed, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 54 ∧ verseTotal .Hebrew v0_45 = 2176 := ⟨rfl, rfl⟩

/-- Jonah 4:10 (Pym 63, 3685). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Het, .Samekh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Qof, .Yod, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Lamed, .Tav],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Gimel, .Dalet, .Lamed, .Tav, .Vav],
    [.Shin, .Bet, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.He, .Yod, .He],
    [.Vav, .Bet, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Bet, .Dalet]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 63 ∧ verseTotal .Hebrew v0_46 = 3685 := ⟨rfl, rfl⟩

/-- Jonah 4:11 (Pym 83, 4846). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Vav, .Samekh],
    [.Ayin, .Lamed],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin],
    [.Bet, .He],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Resh, .Bet, .Vav],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Resh, .Bet, .He]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 83 ∧ verseTotal .Hebrew v0_47 = 4846 := ⟨rfl, rfl⟩
