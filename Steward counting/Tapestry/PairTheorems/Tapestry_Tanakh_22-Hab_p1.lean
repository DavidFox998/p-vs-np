/-!
# The Tapestry — Tanakh 22-Hab, part 1 of 1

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


/-- Habakkuk 1:1 (Pym 20, 1151). -/
def v0_0 : VerseOf .Hebrew := [
    [.He, .Mem, .Shin, .Alef],
    [.Alef, .Shin, .Resh],
    [.Het, .Zayin, .He],
    [.Het, .Bet, .Qof, .Vav, .Qof],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 20 ∧ verseTotal .Hebrew v0_0 = 1151 := ⟨rfl, rfl⟩

/-- Habakkuk 1:2 (Pym 40, 2959). -/
def v0_1 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Zayin, .Ayin, .Qof],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Het, .Mem, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 40 ∧ verseTotal .Hebrew v0_1 = 2959 := ⟨rfl, rfl⟩

/-- Habakkuk 1:3 (Pym 46, 2541). -/
def v0_2 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Ayin, .Mem, .Lamed],
    [.Tav, .Bet, .Yod, .Tet],
    [.Vav, .Shin, .Dalet],
    [.Vav, .Het, .Mem, .Samekh],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Yod, .Bet],
    [.Vav, .Mem, .Dalet, .Vav, .NunFinal],
    [.Yod, .Shin, .Alef]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 46 ∧ verseTotal .Hebrew v0_2 = 2541 := ⟨rfl, rfl⟩

/-- Habakkuk 1:4 (Pym 58, 4835). -/
def v0_3 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Tav, .Pe, .Vav, .Gimel],
    [.Tav, .Vav, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Kaf, .Tav, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Ayin, .Qof, .Lamed]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 58 ∧ verseTotal .Hebrew v0_3 = 4835 := ⟨rfl, rfl⟩

/-- Habakkuk 1:5 (Pym 52, 2649). -/
def v0_4 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Tet, .Vav],
    [.Vav, .He, .Tav, .Mem, .He, .Vav],
    [.Tav, .Mem, .He, .Vav],
    [.Kaf, .Yod],
    [.Pe, .Ayin, .Lamed],
    [.Pe, .Ayin, .Lamed],
    [.Bet, .Yod, .Mem, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Pe, .Resh]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 52 ∧ verseTotal .Hebrew v0_4 = 2649 := ⟨rfl, rfl⟩

/-- Habakkuk 1:6 (Pym 59, 4150). -/
def v0_5 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .Mem, .Resh],
    [.Vav, .He, .Nun, .Mem, .He, .Resh],
    [.He, .He, .Vav, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Resh, .Het, .Bet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Lamed, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 59 ∧ verseTotal .Hebrew v0_5 = 4150 := ⟨rfl, rfl⟩

/-- Habakkuk 1:7 (Pym 28, 1711). -/
def v0_6 : VerseOf .Hebrew := [
    [.Alef, .Yod, .MemFinal],
    [.Vav, .Nun, .Vav, .Resh, .Alef],
    [.He, .Vav, .Alef],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Shin, .Pe, .Tet, .Vav],
    [.Vav, .Shin, .Alef, .Tav, .Vav],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 28 ∧ verseTotal .Hebrew v0_6 = 1711 := ⟨rfl, rfl⟩

/-- Habakkuk 1:8 (Pym 66, 4114). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Lamed, .Vav],
    [.Mem, .Nun, .Mem, .Resh, .Yod, .MemFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Vav, .Het, .Dalet, .Vav],
    [.Mem, .Zayin, .Alef, .Bet, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Pe, .Shin, .Vav],
    [.Pe, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Yod, .Bet, .Alef, .Vav],
    [.Yod, .Ayin, .Pe, .Vav],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Het, .Shin],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 66 ∧ verseTotal .Hebrew v0_7 = 4114 := ⟨rfl, rfl⟩

/-- Habakkuk 1:9 (Pym 37, 1572). -/
def v0_8 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .He],
    [.Lamed, .Het, .Mem, .Samekh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Mem, .Gimel, .Mem, .Tav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Shin, .Bet, .Yod]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 37 ∧ verseTotal .Hebrew v0_8 = 1572 := ⟨rfl, rfl⟩

/-- Habakkuk 1:10 (Pym 55, 3132). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Yod, .Tav, .Qof, .Lamed, .Samekh],
    [.Vav, .Resh, .Zayin, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Het, .Qof],
    [.Lamed, .Vav],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Yod, .Shin, .Het, .Qof],
    [.Vav, .Yod, .Tsadi, .Bet, .Resh],
    [.Ayin, .Pe, .Resh],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 55 ∧ verseTotal .Hebrew v0_9 = 3132 := ⟨rfl, rfl⟩

/-- Habakkuk 1:11 (Pym 27, 1094). -/
def v0_10 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Het, .Lamed, .PeFinal],
    [.Resh, .Vav, .Het],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Zayin, .Vav],
    [.Kaf, .Het, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Vav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 27 ∧ verseTotal .Hebrew v0_10 = 1094 := ⟨rfl, rfl⟩

/-- Habakkuk 1:12 (Pym 57, 3737). -/
def v0_11 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav, .He],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Shin, .Mem, .Tav, .Vav],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Lamed, .He, .Vav, .Kaf, .Yod, .Het],
    [.Yod, .Samekh, .Dalet, .Tav, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 57 ∧ verseTotal .Hebrew v0_11 = 3737 := ⟨rfl, rfl⟩

/-- Habakkuk 1:13 (Pym 65, 4500). -/
def v0_12 : VerseOf .Hebrew := [
    [.Tet, .He, .Vav, .Resh],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Vav, .Tav],
    [.Resh, .Ayin],
    [.Vav, .He, .Bet, .Yod, .Tet],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Mem, .He],
    [.Tav, .Bet, .Yod, .Tet],
    [.Bet, .Vav, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Tav, .Het, .Resh, .Yod, .Shin],
    [.Bet, .Bet, .Lamed, .Ayin],
    [.Resh, .Shin, .Ayin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 65 ∧ verseTotal .Hebrew v0_12 = 4500 := ⟨rfl, rfl⟩

/-- Habakkuk 1:14 (Pym 26, 1887). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Shin, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal],
    [.Kaf, .Resh, .Mem, .Shin],
    [.Lamed, .Alef],
    [.Mem, .Shin, .Lamed],
    [.Bet, .Vav]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 26 ∧ verseTotal .Hebrew v0_13 = 1887 := ⟨rfl, rfl⟩

/-- Habakkuk 1:15 (Pym 48, 2143). -/
def v0_14 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .He],
    [.Bet, .Het, .Kaf, .He],
    [.He, .Ayin, .Lamed, .He],
    [.Yod, .Gimel, .Resh, .He, .Vav],
    [.Bet, .Het, .Resh, .Mem, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .He, .Vav],
    [.Bet, .Mem, .Kaf, .Mem, .Resh, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Vav, .Yod, .Gimel, .Yod, .Lamed]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 48 ∧ verseTotal .Hebrew v0_14 = 2143 := ⟨rfl, rfl⟩

/-- Habakkuk 1:16 (Pym 48, 2469). -/
def v0_15 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Zayin, .Bet, .Het],
    [.Lamed, .Het, .Resh, .Mem, .Vav],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Lamed, .Mem, .Kaf, .Mem, .Resh, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Bet, .He, .Mem, .He],
    [.Shin, .Mem, .NunFinal],
    [.Het, .Lamed, .Qof, .Vav],
    [.Vav, .Mem, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Resh, .Alef, .He]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 48 ∧ verseTotal .Hebrew v0_15 = 2469 := ⟨rfl, rfl⟩

/-- Habakkuk 1:17 (Pym 33, 1631). -/
def v0_16 : VerseOf .Hebrew := [
    [.He, .Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Resh, .Yod, .Qof],
    [.Het, .Resh, .Mem, .Vav],
    [.Vav, .Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .He, .Resh, .Gimel],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Mem, .Vav, .Lamed]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 33 ∧ verseTotal .Hebrew v0_16 = 1631 := ⟨rfl, rfl⟩

/-- Habakkuk 2:1 (Pym 59, 4560). -/
def v0_17 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Ayin, .Mem, .Dalet, .He],
    [.Vav, .Alef, .Tav, .Yod, .Tsadi, .Bet, .He],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Tsadi, .Pe, .He],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Mem, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Vav, .Mem, .He],
    [.Alef, .Shin, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Tav, .Vav, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 59 ∧ verseTotal .Hebrew v0_17 = 4560 := ⟨rfl, rfl⟩

/-- Habakkuk 2:2 (Pym 48, 2547). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Bet, .Alef, .Resh],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Vav, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Vav, .TsadiFinal],
    [.Qof, .Vav, .Resh, .Alef],
    [.Bet, .Vav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 48 ∧ verseTotal .Hebrew v0_18 = 2547 := ⟨rfl, rfl⟩

/-- Habakkuk 2:3 (Pym 54, 1637). -/
def v0_19 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Pe, .Het],
    [.Lamed, .Qof, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Zayin, .Bet],
    [.Alef, .MemFinal],
    [.Yod, .Tav, .Mem, .He, .Mem, .He],
    [.Het, .Kaf, .He],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Yod, .Bet, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Het, .Resh]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 54 ∧ verseTotal .Hebrew v0_19 = 1637 := ⟨rfl, rfl⟩

/-- Habakkuk 2:4 (Pym 35, 1983). -/
def v0_20 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Pe, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Resh, .He],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Vav],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .Tav, .Vav],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 35 ∧ verseTotal .Hebrew v0_20 = 1983 := ⟨rfl, rfl⟩

/-- Habakkuk 2:5 (Pym 91, 3955). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .NunFinal],
    [.Bet, .Vav, .Gimel, .Dalet],
    [.Gimel, .Bet, .Resh],
    [.Yod, .He, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Nun, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Het, .Yod, .Bet],
    [.Kaf, .Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 91 ∧ verseTotal .Hebrew v0_21 = 3955 := ⟨rfl, rfl⟩

/-- Habakkuk 2:6 (Pym 71, 3035). -/
def v0_22 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Lamed, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Shin, .Lamed],
    [.Yod, .Shin, .Alef, .Vav],
    [.Vav, .Mem, .Lamed, .Yod, .Tsadi, .He],
    [.Het, .Yod, .Dalet, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Vav, .Yod],
    [.He, .Mem, .Resh, .Bet, .He],
    [.Lamed, .Alef],
    [.Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Vav, .Mem, .Kaf, .Bet, .Yod, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Bet, .Tet, .Yod, .Tet]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 71 ∧ verseTotal .Hebrew v0_22 = 3035 := ⟨rfl, rfl⟩

/-- Habakkuk 2:7 (Pym 43, 2933). -/
def v0_23 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Pe, .Tav, .Ayin],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Nun, .Shin, .Kaf, .Yod, .KafFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .Vav],
    [.Mem, .Zayin, .Ayin, .Zayin, .Ayin, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Mem, .Shin, .Samekh, .Vav, .Tav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 43 ∧ verseTotal .Hebrew v0_23 = 2933 := ⟨rfl, rfl⟩

/-- Habakkuk 2:8 (Pym 58, 3913). -/
def v0_24 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Shin, .Lamed, .Vav, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Shin, .Lamed, .Vav, .KafFinal],
    [.Kaf, .Lamed],
    [.Yod, .Tav, .Resh],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Dalet, .Mem, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Mem, .Samekh],
    [.Alef, .Resh, .TsadiFinal],
    [.Qof, .Resh, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 58 ∧ verseTotal .Hebrew v0_24 = 3913 := ⟨rfl, rfl⟩

/-- Habakkuk 2:9 (Pym 38, 2498). -/
def v0_25 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Bet, .Tsadi, .Ayin],
    [.Bet, .Tsadi, .Ayin],
    [.Resh, .Ayin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Bet, .Mem, .Resh, .Vav, .MemFinal],
    [.Qof, .Nun, .Vav],
    [.Lamed, .He, .Nun, .Tsadi, .Lamed],
    [.Mem, .Kaf, .PeFinal],
    [.Resh, .Ayin]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 38 ∧ verseTotal .Hebrew v0_25 = 2498 := ⟨rfl, rfl⟩

/-- Habakkuk 2:10 (Pym 33, 3222). -/
def v0_26 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Tsadi, .Tav],
    [.Bet, .Shin, .Tav],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Het, .Vav, .Tet, .Alef],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 33 ∧ verseTotal .Hebrew v0_26 = 3222 := ⟨rfl, rfl⟩

/-- Habakkuk 2:11 (Pym 26, 1571). -/
def v0_27 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Bet, .NunFinal],
    [.Mem, .Qof, .Yod, .Resh],
    [.Tav, .Zayin, .Ayin, .Qof],
    [.Vav, .Kaf, .Pe, .Yod, .Samekh],
    [.Mem, .Ayin, .TsadiFinal],
    [.Yod, .Ayin, .Nun, .Nun, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 26 ∧ verseTotal .Hebrew v0_27 = 1571 := ⟨rfl, rfl⟩

/-- Habakkuk 2:12 (Pym 28, 1014). -/
def v0_28 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Bet, .Nun, .He],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Vav, .Nun, .NunFinal],
    [.Qof, .Resh, .Yod, .He],
    [.Bet, .Ayin, .Vav, .Lamed, .He]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 28 ∧ verseTotal .Hebrew v0_28 = 1014 := ⟨rfl, rfl⟩

/-- Habakkuk 2:13 (Pym 50, 2269). -/
def v0_29 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Nun, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Yod, .Gimel, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Dalet, .Yod],
    [.Alef, .Shin],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Bet, .Dalet, .Yod],
    [.Resh, .Yod, .Qof],
    [.Yod, .Ayin, .Pe, .Vav]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 50 ∧ verseTotal .Hebrew v0_29 = 2269 := ⟨rfl, rfl⟩

/-- Habakkuk 2:14 (Pym 36, 2116). -/
def v0_30 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Mem, .Lamed, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Kaf, .Samekh, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 36 ∧ verseTotal .Hebrew v0_30 = 2116 := ⟨rfl, rfl⟩

/-- Habakkuk 2:15 (Pym 42, 2697). -/
def v0_31 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Mem, .Shin, .Qof, .He],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .Samekh, .Pe, .Het],
    [.Het, .Mem, .Tav, .KafFinal],
    [.Vav, .Alef, .PeFinal],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Bet, .Yod, .Tet],
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Vav, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 42 ∧ verseTotal .Hebrew v0_31 = 2697 := ⟨rfl, rfl⟩

/-- Habakkuk 2:16 (Pym 59, 3769). -/
def v0_32 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Mem, .Kaf, .Bet, .Vav, .Dalet],
    [.Shin, .Tav, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Ayin, .Resh, .Lamed],
    [.Tav, .Samekh, .Vav, .Bet],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Vav, .Samekh],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Qof, .Yod, .Qof, .Lamed, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 59 ∧ verseTotal .Hebrew v0_32 = 3769 := ⟨rfl, rfl⟩

/-- Habakkuk 2:17 (Pym 54, 2871). -/
def v0_33 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Mem, .Samekh],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Yod, .Kaf, .Samekh, .KafFinal],
    [.Vav, .Shin, .Dalet],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Yod, .Het, .Yod, .Tav, .NunFinal],
    [.Mem, .Dalet, .Mem, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Mem, .Samekh],
    [.Alef, .Resh, .TsadiFinal],
    [.Qof, .Resh, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 54 ∧ verseTotal .Hebrew v0_33 = 2871 := ⟨rfl, rfl⟩

/-- Habakkuk 2:18 (Pym 64, 3649). -/
def v0_34 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.He, .Vav, .Ayin, .Yod, .Lamed],
    [.Pe, .Samekh, .Lamed],
    [.Kaf, .Yod],
    [.Pe, .Samekh, .Lamed, .Vav],
    [.Yod, .Tsadi, .Resh, .Vav],
    [.Mem, .Samekh, .Kaf, .He],
    [.Vav, .Mem, .Vav, .Resh, .He],
    [.Shin, .Qof, .Resh],
    [.Kaf, .Yod],
    [.Bet, .Tet, .Het],
    [.Yod, .Tsadi, .Resh],
    [.Yod, .Tsadi, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 64 ∧ verseTotal .Hebrew v0_34 = 3649 := ⟨rfl, rfl⟩

/-- Habakkuk 2:19 (Pym 64, 3033). -/
def v0_35 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .TsadiFinal],
    [.He, .Qof, .Yod, .Tsadi, .He],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Lamed, .Alef, .Bet, .NunFinal],
    [.Dalet, .Vav, .Mem, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Resh, .He],
    [.He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Tav, .Pe, .Vav, .Shin],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed],
    [.Resh, .Vav, .Het],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 64 ∧ verseTotal .Hebrew v0_35 = 3033 := ⟨rfl, rfl⟩

/-- Habakkuk 2:20 (Pym 27, 1106). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Vav],
    [.He, .Samekh],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 27 ∧ verseTotal .Hebrew v0_36 = 1106 := ⟨rfl, rfl⟩

/-- Habakkuk 3:1 (Pym 23, 1698). -/
def v0_37 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed, .He],
    [.Lamed, .Het, .Bet, .Qof, .Vav, .Qof],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Shin, .Gimel, .Yod, .Nun, .Vav, .Tav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 23 ∧ verseTotal .Hebrew v0_37 = 1698 := ⟨rfl, rfl⟩

/-- Habakkuk 3:2 (Pym 64, 5153). -/
def v0_38 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Shin, .Mem, .Ayin, .KafFinal],
    [.Yod, .Resh, .Alef, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Ayin, .Lamed, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .He, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Vav, .Dalet, .Yod, .Ayin],
    [.Bet, .Resh, .Gimel, .Zayin],
    [.Resh, .Het, .MemFinal],
    [.Tav, .Zayin, .Kaf, .Vav, .Resh]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 64 ∧ verseTotal .Hebrew v0_38 = 5153 := ⟨rfl, rfl⟩

/-- Habakkuk 3:3 (Pym 53, 3403). -/
def v0_39 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .He],
    [.Mem, .Tav, .Yod, .Mem, .NunFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Qof, .Dalet, .Vav, .Shin],
    [.Mem, .He, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Samekh, .Lamed, .He],
    [.Kaf, .Samekh, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Dalet, .Vav],
    [.Vav, .Tav, .He, .Lamed, .Tav, .Vav],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 53 ∧ verseTotal .Hebrew v0_39 = 3403 := ⟨rfl, rfl⟩

/-- Habakkuk 3:4 (Pym 34, 1711). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .He],
    [.Kaf, .Alef, .Vav, .Resh],
    [.Tav, .He, .Yod, .He],
    [.Qof, .Resh, .Nun, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Shin, .MemFinal],
    [.Het, .Bet, .Yod, .Vav, .NunFinal],
    [.Ayin, .Zayin, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 34 ∧ verseTotal .Hebrew v0_40 = 1711 := ⟨rfl, rfl⟩

/-- Habakkuk 3:5 (Pym 24, 1408). -/
def v0_41 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Yod, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Resh, .Shin, .PeFinal],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 24 ∧ verseTotal .Hebrew v0_41 = 1408 := ⟨rfl, rfl⟩

/-- Habakkuk 3:6 (Pym 59, 4115). -/
def v0_42 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Dalet],
    [.Vav, .Yod, .Mem, .Dalet, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Alef, .He],
    [.Vav, .Yod, .Tav, .Resh],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Pe, .Tsadi, .Tsadi, .Vav],
    [.He, .Resh, .Resh, .Yod],
    [.Ayin, .Dalet],
    [.Shin, .Het, .Vav],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Lamed, .Yod, .Kaf, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 59 ∧ verseTotal .Hebrew v0_42 = 4115 := ⟨rfl, rfl⟩

/-- Habakkuk 3:7 (Pym 38, 3275). -/
def v0_43 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .He, .Lamed, .Yod],
    [.Kaf, .Vav, .Shin, .NunFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav, .NunFinal],
    [.Yod, .Resh, .Yod, .Ayin, .Vav, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 38 ∧ verseTotal .Hebrew v0_43 = 3275 := ⟨rfl, rfl⟩

/-- Habakkuk 3:8 (Pym 60, 3776). -/
def v0_44 : VerseOf .Hebrew := [
    [.He, .Bet, .Nun, .He, .Resh, .Yod, .MemFinal],
    [.Het, .Resh, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Bet, .Nun, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Pe, .KafFinal],
    [.Alef, .MemFinal],
    [.Bet, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh, .Yod, .KafFinal],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Yod, .KafFinal],
    [.Yod, .Shin, .Vav, .Ayin, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 60 ∧ verseTotal .Hebrew v0_44 = 3776 := ⟨rfl, rfl⟩

/-- Habakkuk 3:9 (Pym 39, 4874). -/
def v0_45 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Yod, .He],
    [.Tav, .Ayin, .Vav, .Resh],
    [.Qof, .Shin, .Tav, .KafFinal],
    [.Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Mem, .Tet, .Vav, .Tav],
    [.Alef, .Mem, .Resh],
    [.Samekh, .Lamed, .He],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Tav, .Bet, .Qof, .Ayin],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 39 ∧ verseTotal .Hebrew v0_45 = 4874 := ⟨rfl, rfl⟩

/-- Habakkuk 3:10 (Pym 44, 2880). -/
def v0_46 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav, .KafFinal],
    [.Yod, .Het, .Yod, .Lamed, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Zayin, .Resh, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Tav, .He, .Vav, .MemFinal],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Resh, .Vav, .MemFinal],
    [.Yod, .Dalet, .Yod, .He, .Vav],
    [.Nun, .Shin, .Alef]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 44 ∧ verseTotal .Hebrew v0_46 = 2880 := ⟨rfl, rfl⟩

/-- Habakkuk 3:11 (Pym 38, 2330). -/
def v0_47 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Shin],
    [.Yod, .Resh, .Het],
    [.Ayin, .Mem, .Dalet],
    [.Zayin, .Bet, .Lamed, .He],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Het, .Tsadi, .Yod, .KafFinal],
    [.Yod, .He, .Lamed, .Kaf, .Vav],
    [.Lamed, .Nun, .Gimel, .He],
    [.Bet, .Resh, .Qof],
    [.Het, .Nun, .Yod, .Tav, .KafFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 38 ∧ verseTotal .Hebrew v0_47 = 2330 := ⟨rfl, rfl⟩

/-- Habakkuk 3:12 (Pym 22, 1826). -/
def v0_48 : VerseOf .Hebrew := [
    [.Bet, .Zayin, .Ayin, .MemFinal],
    [.Tav, .Tsadi, .Ayin, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .PeFinal],
    [.Tav, .Dalet, .Vav, .Shin],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 22 ∧ verseTotal .Hebrew v0_48 = 1826 := ⟨rfl, rfl⟩

/-- Habakkuk 3:13 (Pym 53, 5513). -/
def v0_49 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Lamed, .Yod, .Shin, .Ayin],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Yod, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Mem, .Shin, .Yod, .Het, .KafFinal],
    [.Mem, .Het, .Tsadi, .Tav],
    [.Resh, .Alef, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.Ayin, .Dalet],
    [.Tsadi, .Vav, .Alef, .Resh],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 53 ∧ verseTotal .Hebrew v0_49 = 5513 := ⟨rfl, rfl⟩

/-- Habakkuk 3:14 (Pym 49, 3653). -/
def v0_50 : VerseOf .Hebrew := [
    [.Nun, .Qof, .Bet, .Tav],
    [.Bet, .Mem, .Tet, .Yod, .Vav],
    [.Resh, .Alef, .Shin],
    [.Pe, .Resh, .Zayin, .Vav],
    [.Yod, .Samekh, .Ayin, .Resh, .Vav],
    [.Lamed, .He, .Pe, .Yod, .Tsadi, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Tsadi, .Tav, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Ayin, .Nun, .Yod],
    [.Bet, .Mem, .Samekh, .Tav, .Resh]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 49 ∧ verseTotal .Hebrew v0_50 = 3653 := ⟨rfl, rfl⟩

/-- Habakkuk 3:15 (Pym 22, 1422). -/
def v0_51 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Tav],
    [.Bet, .Yod, .MemFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .KafFinal],
    [.Het, .Mem, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 22 ∧ verseTotal .Hebrew v0_51 = 1422 := ⟨rfl, rfl⟩

/-- Habakkuk 3:16 (Pym 75, 5889). -/
def v0_52 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Vav, .Tav, .Resh, .Gimel, .Zayin],
    [.Bet, .Tet, .Nun, .Yod],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Tsadi, .Lamed, .Lamed, .Vav],
    [.Shin, .Pe, .Tav, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Resh, .Qof, .Bet],
    [.Bet, .Ayin, .Tsadi, .Mem, .Yod],
    [.Vav, .Tav, .Het, .Tav, .Yod],
    [.Alef, .Resh, .Gimel, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Vav, .Het],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Yod, .Gimel, .Vav, .Dalet, .Nun, .Vav]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 75 ∧ verseTotal .Hebrew v0_52 = 5889 := ⟨rfl, rfl⟩

/-- Habakkuk 3:17 (Pym 74, 5465). -/
def v0_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Alef, .Nun, .He],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Resh, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Bet, .Vav, .Lamed],
    [.Bet, .Gimel, .Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .Het, .Shin],
    [.Mem, .Ayin, .Shin, .He],
    [.Zayin, .Yod, .Tav],
    [.Vav, .Shin, .Dalet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.Alef, .Kaf, .Lamed],
    [.Gimel, .Zayin, .Resh],
    [.Mem, .Mem, .Kaf, .Lamed, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Bet, .Resh, .Pe, .Tav, .Yod, .MemFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 74 ∧ verseTotal .Hebrew v0_53 = 5465 := ⟨rfl, rfl⟩

/-- Habakkuk 3:18 (Pym 29, 701). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Ayin, .Lamed, .Vav, .Zayin, .He],
    [.Alef, .Gimel, .Yod, .Lamed, .He],
    [.Bet, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Yod]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 29 ∧ verseTotal .Hebrew v0_54 = 701 := ⟨rfl, rfl⟩

/-- Habakkuk 3:19 (Pym 53, 2822). -/
def v0_55 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Het, .Yod, .Lamed, .Yod],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Kaf, .Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod],
    [.Yod, .Dalet, .Resh, .Kaf, .Nun, .Yod],
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Bet, .Nun, .Gimel, .Yod, .Nun, .Vav, .Tav, .Yod]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 53 ∧ verseTotal .Hebrew v0_55 = 2822 := ⟨rfl, rfl⟩
