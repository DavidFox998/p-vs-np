/-!
# The Tapestry — Tanakh 18-Obad, part 1 of 1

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


/-- Obadiah 1:1 (Pym 76, 3286). -/
def v0_0 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .Vav, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Yod, .Resh],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Qof, .Vav, .Mem, .Vav],
    [.Vav, .Nun, .Qof, .Vav, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 76 ∧ verseTotal .Hebrew v0_0 = 3286 := ⟨rfl, rfl⟩

/-- Obadiah 1:2 (Pym 26, 1636). -/
def v0_1 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Qof, .Tet, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Zayin, .Vav, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 26 ∧ verseTotal .Hebrew v0_1 = 1636 := ⟨rfl, rfl⟩

/-- Obadiah 1:3 (Pym 50, 2920). -/
def v0_2 : VerseOf .Hebrew := [
    [.Zayin, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Bet, .KafFinal],
    [.He, .Shin, .Yod, .Alef, .KafFinal],
    [.Shin, .Kaf, .Nun, .Yod],
    [.Bet, .Het, .Gimel, .Vav, .Yod],
    [.Samekh, .Lamed, .Ayin],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Shin, .Bet, .Tav, .Vav],
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Mem, .Yod],
    [.Yod, .Vav, .Resh, .Dalet, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 50 ∧ verseTotal .Hebrew v0_2 = 2920 := ⟨rfl, rfl⟩

/-- Obadiah 1:4 (Pym 45, 2496). -/
def v0_3 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Gimel, .Bet, .Yod, .He],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Qof, .Nun, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Vav, .Resh, .Yod, .Dalet, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 45 ∧ verseTotal .Hebrew v0_3 = 2496 := ⟨rfl, rfl⟩

/-- Obadiah 1:5 (Pym 71, 2899). -/
def v0_4 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Gimel, .Nun, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Dalet, .Dalet, .Yod],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Dalet, .Mem, .Yod, .Tav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Gimel, .Nun, .Bet, .Vav],
    [.Dalet, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Shin, .Alef, .Yod, .Resh, .Vav],
    [.Ayin, .Lamed, .Lamed, .Vav, .Tav]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 71 ∧ verseTotal .Hebrew v0_4 = 2899 := ⟨rfl, rfl⟩

/-- Obadiah 1:6 (Pym 21, 1255). -/
def v0_5 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Het, .Pe, .Shin, .Vav],
    [.Ayin, .Shin, .Vav],
    [.Nun, .Bet, .Ayin, .Vav],
    [.Mem, .Tsadi, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 21 ∧ verseTotal .Hebrew v0_5 = 1255 := ⟨rfl, rfl⟩

/-- Obadiah 1:7 (Pym 71, 4823). -/
def v0_6 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Shin, .Lamed, .Het, .Vav, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.He, .Shin, .Yod, .Alef, .Vav, .KafFinal],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Shin, .Lamed, .Mem, .KafFinal],
    [.Lamed, .Het, .Mem, .KafFinal],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Mem, .Zayin, .Vav, .Resh],
    [.Tav, .Het, .Tav, .Yod, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Bet, .Vav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 71 ∧ verseTotal .Hebrew v0_6 = 4823 := ⟨rfl, rfl⟩

/-- Obadiah 1:8 (Pym 48, 1961). -/
def v0_7 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Tav, .Bet, .Vav, .Nun, .He],
    [.Mem, .He, .Resh],
    [.Ayin, .Shin, .Vav]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 48 ∧ verseTotal .Hebrew v0_7 = 1961 := ⟨rfl, rfl⟩

/-- Obadiah 1:9 (Pym 35, 3092). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tav, .Vav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .KafFinal],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Yod, .Shin],
    [.Mem, .He, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Qof, .Tet, .Lamed]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 35 ∧ verseTotal .Hebrew v0_8 = 3092 := ⟨rfl, rfl⟩

/-- Obadiah 1:10 (Pym 30, 2034). -/
def v0_9 : VerseOf .Hebrew := [
    [.Mem, .Het, .Mem, .Samekh],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Tav, .Kaf, .Samekh, .KafFinal],
    [.Bet, .Vav, .Shin, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 30 ∧ verseTotal .Hebrew v0_9 = 2034 := ⟨rfl, rfl⟩

/-- Obadiah 1:11 (Pym 69, 3795). -/
def v0_10 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Mem, .Dalet, .KafFinal],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Bet, .Vav, .Tav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Het, .Yod, .Lamed, .Vav],
    [.Vav, .Nun, .Kaf, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Shin, .Ayin, .Resh, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Dalet, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 69 ∧ verseTotal .Hebrew v0_10 = 3795 := ⟨rfl, rfl⟩

/-- Obadiah 1:12 (Pym 63, 3018). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Resh, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Nun, .Kaf, .Resh, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Het],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Bet, .Dalet, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Gimel, .Dalet, .Lamed],
    [.Pe, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 63 ∧ verseTotal .Hebrew v0_11 = 3018 := ⟨rfl, rfl⟩

/-- Obadiah 1:13 (Pym 66, 4048). -/
def v0_12 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Alef],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Resh, .Ayin, .Tav, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .He],
    [.Bet, .Het, .Yod, .Lamed, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .Vav]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 66 ∧ verseTotal .Hebrew v0_12 = 4048 := ⟨rfl, rfl⟩

/-- Obadiah 1:14 (Pym 47, 3830). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Pe, .Resh, .Qof],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Yod, .Tet, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Samekh, .Gimel, .Resh],
    [.Shin, .Resh, .Yod, .Dalet, .Yod, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 47 ∧ verseTotal .Hebrew v0_13 = 3830 := ⟨rfl, rfl⟩

/-- Obadiah 1:15 (Pym 49, 3304). -/
def v0_14 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Gimel, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Vav, .Bet],
    [.Bet, .Resh, .Alef, .Shin, .KafFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 49 ∧ verseTotal .Hebrew v0_14 = 3304 := ⟨rfl, rfl⟩

/-- Obadiah 1:16 (Pym 53, 4633). -/
def v0_15 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Tav, .Yod, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Yod, .Shin, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Shin, .Tav, .Vav],
    [.Vav, .Lamed, .Ayin, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Kaf, .Lamed, .Vav, .Alef],
    [.He, .Yod, .Vav]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 53 ∧ verseTotal .Hebrew v0_15 = 4633 := ⟨rfl, rfl⟩

/-- Obadiah 1:17 (Pym 45, 3471). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Vav, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Mem, .Vav, .Resh, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 45 ∧ verseTotal .Hebrew v0_16 = 3471 := ⟨rfl, rfl⟩

/-- Obadiah 1:18 (Pym 76, 4718). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .He, .Bet, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Qof, .Shin],
    [.Vav, .Dalet, .Lamed, .Qof, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 76 ∧ verseTotal .Hebrew v0_17 = 4718 := ⟨rfl, rfl⟩

/-- Obadiah 1:19 (Pym 69, 6797). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.He, .Nun, .Gimel, .Bet],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Vav, .He, .Shin, .Pe, .Lamed, .He],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Shin, .Dalet, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Dalet, .He],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 69 ∧ verseTotal .Hebrew v0_18 = 6797 := ⟨rfl, rfl⟩

/-- Obadiah 1:20 (Pym 65, 5846). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Lamed, .Tav],
    [.He, .Het, .Lamed],
    [.He, .Zayin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Nun, .Ayin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Tsadi, .Resh, .Pe, .Tav],
    [.Vav, .Gimel, .Lamed, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Samekh, .Pe, .Resh, .Dalet],
    [.Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Nun, .Gimel, .Bet]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 65 ∧ verseTotal .Hebrew v0_19 = 5846 := ⟨rfl, rfl⟩

/-- Obadiah 1:21 (Pym 44, 2930). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Mem, .Vav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 44 ∧ verseTotal .Hebrew v0_20 = 2930 := ⟨rfl, rfl⟩
