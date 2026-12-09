/-!
# The Tapestry — Tanakh 29-Job, part 2 of 3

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


/-- Job 17:10 (Pym 31, 1246). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Tav, .Shin, .Bet, .Vav],
    [.Vav, .Bet, .Alef, .Vav],
    [.Nun, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Bet, .Kaf, .MemFinal],
    [.Het, .Kaf, .MemFinal]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 31 ∧ verseTotal .Hebrew v1_0 = 1246 := ⟨rfl, rfl⟩

/-- Job 17:11 (Pym 24, 1951). -/
def v1_1 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Zayin, .Mem, .Tav, .Yod],
    [.Nun, .Tav, .Qof, .Vav],
    [.Mem, .Vav, .Resh, .Shin, .Yod],
    [.Lamed, .Bet, .Bet, .Yod]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 24 ∧ verseTotal .Hebrew v1_1 = 1951 := ⟨rfl, rfl⟩

/-- Job 17:12 (Pym 27, 1550). -/
def v1_2 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Vav, .Resh],
    [.Qof, .Resh, .Vav, .Bet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Shin, .KafFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 27 ∧ verseTotal .Hebrew v1_2 = 1550 := ⟨rfl, rfl⟩

/-- Job 17:13 (Pym 28, 2122). -/
def v1_3 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Qof, .Vav, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Yod, .Tav, .Yod],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Resh, .Pe, .Dalet, .Tav, .Yod],
    [.Yod, .Tsadi, .Vav, .Ayin, .Yod]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 28 ∧ verseTotal .Hebrew v1_3 = 2122 := ⟨rfl, rfl⟩

/-- Job 17:14 (Pym 27, 2619). -/
def v1_4 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Het, .Tav],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Mem, .Yod],
    [.Vav, .Alef, .Het, .Tav, .Yod],
    [.Lamed, .Resh, .Mem, .He]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 27 ∧ verseTotal .Hebrew v1_4 = 2619 := ⟨rfl, rfl⟩

/-- Job 17:15 (Pym 26, 2568). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .He],
    [.Alef, .Pe, .Vav],
    [.Tav, .Qof, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Qof, .Vav, .Tav, .Yod],
    [.Mem, .Yod],
    [.Yod, .Shin, .Vav, .Resh, .Nun, .He]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 26 ∧ verseTotal .Hebrew v1_5 = 2568 := ⟨rfl, rfl⟩

/-- Job 17:16 (Pym 24, 1977). -/
def v1_6 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Tav, .Resh, .Dalet, .Nun, .He],
    [.Alef, .MemFinal],
    [.Yod, .Het, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Nun, .Het, .Tav]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 24 ∧ verseTotal .Hebrew v1_6 = 1977 := ⟨rfl, rfl⟩

/-- Job 18:1 (Pym 17, 756). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Bet, .Lamed, .Dalet, .Dalet],
    [.He, .Shin, .Het, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 17 ∧ verseTotal .Hebrew v1_7 = 756 := ⟨rfl, rfl⟩

/-- Job 18:2 (Pym 33, 2285). -/
def v1_8 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Tav, .Shin, .Yod, .Mem, .Vav, .NunFinal],
    [.Qof, .Nun, .Tsadi, .Yod],
    [.Lamed, .Mem, .Lamed, .Yod, .NunFinal],
    [.Tav, .Bet, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Nun, .Dalet, .Bet, .Resh]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 33 ∧ verseTotal .Hebrew v1_8 = 2285 := ⟨rfl, rfl⟩

/-- Job 18:3 (Pym 28, 975). -/
def v1_9 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Het, .Shin, .Bet, .Nun, .Vav],
    [.Kaf, .Bet, .He, .Mem, .He],
    [.Nun, .Tet, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 28 ∧ verseTotal .Hebrew v1_9 = 975 := ⟨rfl, rfl⟩

/-- Job 18:4 (Pym 37, 2907). -/
def v1_10 : VerseOf .Hebrew := [
    [.Tet, .Resh, .PeFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Alef, .Pe, .Vav],
    [.He, .Lamed, .Mem, .Ayin, .Nun, .KafFinal],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Ayin, .Tav, .Qof],
    [.Tsadi, .Vav, .Resh],
    [.Mem, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 37 ∧ verseTotal .Hebrew v1_10 = 2907 := ⟨rfl, rfl⟩

/-- Job 18:5 (Pym 27, 1650). -/
def v1_11 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Resh],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .He],
    [.Shin, .Bet, .Yod, .Bet],
    [.Alef, .Shin, .Vav]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 27 ∧ verseTotal .Hebrew v1_11 = 1650 := ⟨rfl, rfl⟩

/-- Job 18:6 (Pym 23, 1061). -/
def v1_12 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh],
    [.Het, .Shin, .KafFinal],
    [.Bet, .Alef, .He, .Lamed, .Vav],
    [.Vav, .Nun, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Dalet, .Ayin, .KafFinal]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 23 ∧ verseTotal .Hebrew v1_12 = 1061 := ⟨rfl, rfl⟩

/-- Job 18:7 (Pym 24, 1886). -/
def v1_13 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Resh, .Vav],
    [.Tsadi, .Ayin, .Dalet, .Yod],
    [.Alef, .Vav, .Nun, .Vav],
    [.Vav, .Tav, .Shin, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Ayin, .Tsadi, .Tav, .Vav]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 24 ∧ verseTotal .Hebrew v1_13 = 1886 := ⟨rfl, rfl⟩

/-- Job 18:8 (Pym 27, 2419). -/
def v1_14 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Bet, .Resh, .Shin, .Tav],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Bet, .Kaf, .He],
    [.Yod, .Tav, .He, .Lamed, .KafFinal]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 27 ∧ verseTotal .Hebrew v1_14 = 2419 := ⟨rfl, rfl⟩

/-- Job 18:9 (Pym 22, 709). -/
def v1_15 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Het, .Zayin],
    [.Bet, .Ayin, .Qof, .Bet],
    [.Pe, .Het],
    [.Yod, .Het, .Zayin, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tsadi, .Mem, .Yod, .MemFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 22 ∧ verseTotal .Hebrew v1_15 = 709 := ⟨rfl, rfl⟩

/-- Job 18:10 (Pym 26, 1522). -/
def v1_16 : VerseOf .Hebrew := [
    [.Tet, .Mem, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Bet, .Lamed, .Vav],
    [.Vav, .Mem, .Lamed, .Kaf, .Dalet, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .Tav, .Yod, .Bet]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 26 ∧ verseTotal .Hebrew v1_16 = 1522 := ⟨rfl, rfl⟩

/-- Job 18:11 (Pym 27, 1481). -/
def v1_17 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Ayin, .Tav, .He, .Vav],
    [.Bet, .Lamed, .He, .Vav, .Tav],
    [.Vav, .He, .Pe, .Yod, .Tsadi, .He, .Vav],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 27 ∧ verseTotal .Hebrew v1_17 = 1481 := ⟨rfl, rfl⟩

/-- Job 18:12 (Pym 22, 727). -/
def v1_18 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Alef, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .Dalet],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Tsadi, .Lamed, .Ayin, .Vav]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 22 ∧ verseTotal .Hebrew v1_18 = 727 := ⟨rfl, rfl⟩

/-- Job 18:13 (Pym 26, 1116). -/
def v1_19 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Dalet, .Yod],
    [.Ayin, .Vav, .Resh, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Mem, .Vav, .Tav]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 26 ∧ verseTotal .Hebrew v1_19 = 1116 := ⟨rfl, rfl⟩

/-- Job 18:14 (Pym 30, 1851). -/
def v1_20 : VerseOf .Hebrew := [
    [.Yod, .Nun, .Tav, .Qof],
    [.Mem, .Alef, .He, .Lamed, .Vav],
    [.Mem, .Bet, .Tet, .Het, .Vav],
    [.Vav, .Tav, .Tsadi, .Ayin, .Dalet, .He, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Lamed, .He, .Vav, .Tav]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 30 ∧ verseTotal .Hebrew v1_20 = 1851 := ⟨rfl, rfl⟩

/-- Job 18:15 (Pym 31, 2020). -/
def v1_21 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Kaf, .Vav, .NunFinal],
    [.Bet, .Alef, .He, .Lamed, .Vav],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Lamed, .Vav],
    [.Yod, .Zayin, .Resh, .He],
    [.Ayin, .Lamed],
    [.Nun, .Vav, .He, .Vav],
    [.Gimel, .Pe, .Resh, .Yod, .Tav]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 31 ∧ verseTotal .Hebrew v1_21 = 2020 := ⟨rfl, rfl⟩

/-- Job 18:16 (Pym 26, 2654). -/
def v1_22 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Het, .Tav],
    [.Shin, .Resh, .Shin, .Yod, .Vav],
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Mem, .Mem, .Ayin, .Lamed],
    [.Yod, .Mem, .Lamed],
    [.Qof, .Tsadi, .Yod, .Resh, .Vav]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 26 ∧ verseTotal .Hebrew v1_22 = 2654 := ⟨rfl, rfl⟩

/-- Job 18:17 (Pym 28, 1388). -/
def v1_23 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Alef, .Bet, .Dalet],
    [.Mem, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .MemFinal],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Het, .Vav, .TsadiFinal]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 28 ∧ verseTotal .Hebrew v1_23 = 1388 := ⟨rfl, rfl⟩

/-- Job 18:18 (Pym 25, 1269). -/
def v1_24 : VerseOf .Hebrew := [
    [.Yod, .He, .Dalet, .Pe, .He, .Vav],
    [.Mem, .Alef, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Mem, .Tav, .Bet, .Lamed],
    [.Yod, .Nun, .Dalet, .He, .Vav]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 25 ∧ verseTotal .Hebrew v1_24 = 1269 := ⟨rfl, rfl⟩

/-- Job 18:19 (Pym 32, 1254). -/
def v1_25 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Kaf, .Dalet],
    [.Bet, .Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Bet, .Mem, .Gimel, .Vav, .Resh, .Yod, .Vav]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 32 ∧ verseTotal .Hebrew v1_25 = 1254 := ⟨rfl, rfl⟩

/-- Job 18:20 (Pym 30, 1709). -/
def v1_26 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Yod, .Vav, .Mem, .Vav],
    [.Nun, .Shin, .Mem, .Vav],
    [.Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Vav, .Qof, .Dalet, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Zayin, .Vav],
    [.Shin, .Ayin, .Resh]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 30 ∧ verseTotal .Hebrew v1_26 = 1709 := ⟨rfl, rfl⟩

/-- Job 18:21 (Pym 28, 1329). -/
def v1_27 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed],
    [.Vav, .Zayin, .He],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Lamed]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 28 ∧ verseTotal .Hebrew v1_27 = 1329 := ⟨rfl, rfl⟩

/-- Job 19:1 (Pym 13, 412). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 13 ∧ verseTotal .Hebrew v1_28 = 412 := ⟨rfl, rfl⟩

/-- Job 19:2 (Pym 29, 1714). -/
def v1_29 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Tav, .Vav, .Gimel, .Yod, .Vav, .NunFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Tav, .Dalet, .Kaf, .Alef, .Vav, .Nun, .Nun, .Yod],
    [.Bet, .Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 29 ∧ verseTotal .Hebrew v1_29 = 1714 := ⟨rfl, rfl⟩

/-- Job 19:3 (Pym 31, 2798). -/
def v1_30 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .Lamed, .Yod, .Mem, .Vav, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Shin, .Vav],
    [.Tav, .He, .Kaf, .Resh, .Vav],
    [.Lamed, .Yod]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 31 ∧ verseTotal .Hebrew v1_30 = 2798 := ⟨rfl, rfl⟩

/-- Job 19:4 (Pym 25, 2601). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Shin, .Gimel, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Yod],
    [.Tav, .Lamed, .Yod, .NunFinal],
    [.Mem, .Shin, .Vav, .Gimel, .Tav, .Yod]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 25 ∧ verseTotal .Hebrew v1_31 = 2601 := ⟨rfl, rfl⟩

/-- Job 19:5 (Pym 30, 1999). -/
def v1_32 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Tav, .Gimel, .Dalet, .Yod, .Lamed, .Vav],
    [.Vav, .Tav, .Vav, .Kaf, .Yod, .Het, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Het, .Resh, .Pe, .Tav, .Yod]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 30 ∧ verseTotal .Hebrew v1_32 = 1999 := ⟨rfl, rfl⟩

/-- Job 19:6 (Pym 30, 1232). -/
def v1_33 : VerseOf .Hebrew := [
    [.Dalet, .Ayin, .Vav],
    [.Alef, .Pe, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Vav, .He],
    [.Ayin, .Vav, .Tav, .Nun, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.He, .Qof, .Yod, .PeFinal]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 30 ∧ verseTotal .Hebrew v1_33 = 1232 := ⟨rfl, rfl⟩

/-- Job 19:7 (Pym 28, 1460). -/
def v1_34 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Tsadi, .Ayin, .Qof],
    [.Het, .Mem, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Ayin, .Nun, .He],
    [.Alef, .Shin, .Vav, .Ayin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 28 ∧ verseTotal .Hebrew v1_34 = 1460 := ⟨rfl, rfl⟩

/-- Job 19:8 (Pym 32, 2414). -/
def v1_35 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Het, .Yod],
    [.Gimel, .Dalet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Ayin, .Bet, .Vav, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Yod, .Shin, .Yod, .MemFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 32 ∧ verseTotal .Hebrew v1_35 = 2414 := ⟨rfl, rfl⟩

/-- Job 19:9 (Pym 26, 2062). -/
def v1_36 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Pe, .Shin, .Yod, .Tet],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Resh, .Alef, .Shin, .Yod]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 26 ∧ verseTotal .Hebrew v1_36 = 2062 := ⟨rfl, rfl⟩

/-- Job 19:10 (Pym 25, 1933). -/
def v1_37 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Tsadi, .Nun, .Yod],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Kaf, .Ayin, .TsadiFinal],
    [.Tav, .Qof, .Vav, .Tav, .Yod]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 25 ∧ verseTotal .Hebrew v1_37 = 1933 := ⟨rfl, rfl⟩

/-- Job 19:11 (Pym 24, 1169). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Pe, .Vav],
    [.Vav, .Yod, .Het, .Shin, .Bet, .Nun, .Yod],
    [.Lamed, .Vav],
    [.Kaf, .Tsadi, .Resh, .Yod, .Vav]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 24 ∧ verseTotal .Hebrew v1_38 = 1169 := ⟨rfl, rfl⟩

/-- Job 19:12 (Pym 39, 790). -/
def v1_39 : VerseOf .Hebrew := [
    [.Yod, .Het, .Dalet],
    [.Yod, .Bet, .Alef, .Vav],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Samekh, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef, .He, .Lamed, .Yod]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 39 ∧ verseTotal .Hebrew v1_39 = 790 := ⟨rfl, rfl⟩

/-- Job 19:13 (Pym 26, 966). -/
def v1_40 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Resh, .Het, .Yod, .Qof],
    [.Vav, .Yod, .Dalet, .Ayin, .Yod],
    [.Alef, .KafFinal],
    [.Zayin, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 26 ∧ verseTotal .Hebrew v1_40 = 966 := ⟨rfl, rfl⟩

/-- Job 19:14 (Pym 21, 900). -/
def v1_41 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Lamed, .Vav],
    [.Qof, .Resh, .Vav, .Bet, .Yod],
    [.Vav, .Mem, .Yod, .Dalet, .Ayin, .Yod],
    [.Shin, .Kaf, .Het, .Vav, .Nun, .Yod]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 21 ∧ verseTotal .Hebrew v1_41 = 900 := ⟨rfl, rfl⟩

/-- Job 19:15 (Pym 38, 3006). -/
def v1_42 : VerseOf .Hebrew := [
    [.Gimel, .Resh, .Yod],
    [.Bet, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .He, .Tav, .Yod],
    [.Lamed, .Zayin, .Resh],
    [.Tav, .Het, .Shin, .Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 38 ∧ verseTotal .Hebrew v1_42 = 3006 := ⟨rfl, rfl⟩

/-- Job 19:16 (Pym 29, 1682). -/
def v1_43 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Bet, .Mem, .Vav],
    [.Pe, .Yod],
    [.Alef, .Tav, .Het, .Nun, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 29 ∧ verseTotal .Hebrew v1_43 = 1682 := ⟨rfl, rfl⟩

/-- Job 19:17 (Pym 25, 1814). -/
def v1_44 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het, .Yod],
    [.Zayin, .Resh, .He],
    [.Lamed, .Alef, .Shin, .Tav, .Yod],
    [.Vav, .Het, .Nun, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Tet, .Nun, .Yod]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 25 ∧ verseTotal .Hebrew v1_44 = 1814 := ⟨rfl, rfl⟩

/-- Job 19:18 (Pym 27, 720). -/
def v1_45 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Ayin, .Vav, .Yod, .Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Bet, .Yod],
    [.Alef, .Qof, .Vav, .Mem, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Yod]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 27 ∧ verseTotal .Hebrew v1_45 = 720 := ⟨rfl, rfl⟩

/-- Job 19:19 (Pym 30, 1727). -/
def v1_46 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .Bet, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Tav, .Yod],
    [.Samekh, .Vav, .Dalet, .Yod],
    [.Vav, .Zayin, .He],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Nun, .He, .Pe, .Kaf, .Vav],
    [.Bet, .Yod]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 30 ∧ verseTotal .Hebrew v1_46 = 1727 := ⟨rfl, rfl⟩

/-- Job 19:20 (Pym 33, 2258). -/
def v1_47 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Vav, .Resh, .Yod],
    [.Vav, .Bet, .Bet, .Shin, .Resh, .Yod],
    [.Dalet, .Bet, .Qof, .He],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Vav, .Alef, .Tav, .Mem, .Lamed, .Tet, .He],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Shin, .Nun, .Yod]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 33 ∧ verseTotal .Hebrew v1_47 = 2258 := ⟨rfl, rfl⟩

/-- Job 19:21 (Pym 28, 1183). -/
def v1_48 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Yod],
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Ayin, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Dalet],
    [.Alef, .Lamed, .Vav, .He],
    [.Nun, .Gimel, .Ayin, .He],
    [.Bet, .Yod]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 28 ∧ verseTotal .Hebrew v1_48 = 1183 := ⟨rfl, rfl⟩

/-- Job 19:22 (Pym 27, 2283). -/
def v1_49 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Resh, .Dalet, .Pe, .Nun, .Yod],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Vav, .Mem, .Bet, .Shin, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 27 ∧ verseTotal .Hebrew v1_49 = 2283 := ⟨rfl, rfl⟩

/-- Job 19:23 (Pym 32, 2153). -/
def v1_50 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Vav, .Yod, .Kaf, .Tav, .Bet, .Vav, .NunFinal],
    [.Mem, .Lamed, .Yod],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Het, .Qof, .Vav]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 32 ∧ verseTotal .Hebrew v1_50 = 2153 := ⟨rfl, rfl⟩

/-- Job 19:24 (Pym 25, 1644). -/
def v1_51 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Ayin, .Pe, .Resh, .Tav],
    [.Lamed, .Ayin, .Dalet],
    [.Bet, .Tsadi, .Vav, .Resh],
    [.Yod, .Het, .Tsadi, .Bet, .Vav, .NunFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 25 ∧ verseTotal .Hebrew v1_51 = 1644 := ⟨rfl, rfl⟩

/-- Job 19:25 (Pym 30, 1500). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Gimel, .Alef, .Lamed, .Yod],
    [.Het, .Yod],
    [.Vav, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Yod, .Qof, .Vav, .MemFinal]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 30 ∧ verseTotal .Hebrew v1_52 = 1500 := ⟨rfl, rfl⟩

/-- Job 19:26 (Pym 29, 1766). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Nun, .Qof, .Pe, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Mem, .Bet, .Shin, .Resh, .Yod],
    [.Alef, .Het, .Zayin, .He],
    [.Alef, .Lamed, .Vav, .He]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 29 ∧ verseTotal .Hebrew v1_53 = 1766 := ⟨rfl, rfl⟩

/-- Job 19:27 (Pym 37, 1866). -/
def v1_54 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Alef, .Het, .Zayin, .He],
    [.Lamed, .Yod],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Resh],
    [.Kaf, .Lamed, .Vav],
    [.Kaf, .Lamed, .Yod, .Tav, .Yod],
    [.Bet, .Het, .Qof, .Yod]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 37 ∧ verseTotal .Hebrew v1_54 = 1866 := ⟨rfl, rfl⟩

/-- Job 19:28 (Pym 28, 2297). -/
def v1_55 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.Nun, .Resh, .Dalet, .PeFinal],
    [.Lamed, .Vav],
    [.Vav, .Shin, .Resh, .Shin],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 28 ∧ verseTotal .Hebrew v1_55 = 2297 := ⟨rfl, rfl⟩

/-- Job 19:29 (Pym 40, 2604). -/
def v1_56 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Het, .Mem, .He],
    [.Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Het, .Resh, .Bet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Shin, .Dalet, .Yod, .NunFinal]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 40 ∧ verseTotal .Hebrew v1_56 = 2604 := ⟨rfl, rfl⟩

/-- Job 20:1 (Pym 18, 1338). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Tsadi, .Pe, .Resh],
    [.He, .Nun, .Ayin, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 18 ∧ verseTotal .Hebrew v1_57 = 1338 := ⟨rfl, rfl⟩

/-- Job 20:2 (Pym 26, 1570). -/
def v1_58 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Ayin, .Pe, .Yod],
    [.Yod, .Shin, .Yod, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Het, .Vav, .Shin, .Yod],
    [.Bet, .Yod]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 26 ∧ verseTotal .Hebrew v1_58 = 1570 := ⟨rfl, rfl⟩

/-- Job 20:3 (Pym 28, 2139). -/
def v1_59 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Samekh, .Resh],
    [.Kaf, .Lamed, .Mem, .Tav, .Yod],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Vav, .Resh, .Vav, .Het],
    [.Mem, .Bet, .Yod, .Nun, .Tav, .Yod],
    [.Yod, .Ayin, .Nun, .Nun, .Yod]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 28 ∧ verseTotal .Hebrew v1_59 = 2139 := ⟨rfl, rfl⟩

/-- Job 20:4 (Pym 28, 1967). -/
def v1_60 : VerseOf .Hebrew := [
    [.He, .Zayin, .Alef, .Tav],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Mem, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 28 ∧ verseTotal .Hebrew v1_60 = 1967 := ⟨rfl, rfl⟩

/-- Job 20:5 (Pym 30, 2947). -/
def v1_61 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Nun, .Nun, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Qof, .Resh, .Vav, .Bet],
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Het, .Nun, .PeFinal],
    [.Ayin, .Dalet, .Yod],
    [.Resh, .Gimel, .Ayin]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 30 ∧ verseTotal .Hebrew v1_61 = 2947 := ⟨rfl, rfl⟩

/-- Job 20:6 (Pym 27, 1601). -/
def v1_62 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.Lamed, .Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .Yod, .Alef, .Vav],
    [.Vav, .Resh, .Alef, .Shin, .Vav],
    [.Lamed, .Ayin, .Bet],
    [.Yod, .Gimel, .Yod, .Ayin]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 27 ∧ verseTotal .Hebrew v1_62 = 1601 := ⟨rfl, rfl⟩

/-- Job 20:7 (Pym 25, 775). -/
def v1_63 : VerseOf .Hebrew := [
    [.Kaf, .Gimel, .Lamed, .Lamed, .Vav],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Yod, .Alef, .Bet, .Dalet],
    [.Resh, .Alef, .Yod, .Vav],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Vav]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 25 ∧ verseTotal .Hebrew v1_63 = 775 := ⟨rfl, rfl⟩

/-- Job 20:8 (Pym 33, 665). -/
def v1_64 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Lamed, .Vav, .MemFinal],
    [.Yod, .Ayin, .Vav, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav, .He, .Vav],
    [.Vav, .Yod, .Dalet, .Dalet],
    [.Kaf, .Het, .Zayin, .Yod, .Vav, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 33 ∧ verseTotal .Hebrew v1_64 = 665 := ⟨rfl, rfl⟩

/-- Job 20:9 (Pym 33, 2787). -/
def v1_65 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .NunFinal],
    [.Shin, .Zayin, .Pe, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Shin, .Vav, .Resh, .Nun, .Vav],
    [.Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 33 ∧ verseTotal .Hebrew v1_65 = 2787 := ⟨rfl, rfl⟩

/-- Job 20:10 (Pym 26, 1314). -/
def v1_66 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .Vav],
    [.Yod, .Resh, .Tsadi, .Vav],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Yod, .Vav],
    [.Tav, .Shin, .Bet, .Nun, .He],
    [.Alef, .Vav, .Nun, .Vav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 26 ∧ verseTotal .Hebrew v1_66 = 1314 := ⟨rfl, rfl⟩

/-- Job 20:11 (Pym 29, 2145). -/
def v1_67 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Ayin, .Lamed, .Vav, .Mem, .Vav],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Tav, .Shin, .Kaf, .Bet]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 29 ∧ verseTotal .Hebrew v1_67 = 2145 := ⟨rfl, rfl⟩

/-- Job 20:12 (Pym 29, 2671). -/
def v1_68 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Mem, .Tav, .Yod, .Qof],
    [.Bet, .Pe, .Yod, .Vav],
    [.Resh, .Ayin, .He],
    [.Yod, .Kaf, .Het, .Yod, .Dalet, .Nun, .He],
    [.Tav, .Het, .Tav],
    [.Lamed, .Shin, .Vav, .Nun, .Vav]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 29 ∧ verseTotal .Hebrew v1_68 = 2671 := ⟨rfl, rfl⟩

/-- Job 20:13 (Pym 31, 1077). -/
def v1_69 : VerseOf .Hebrew := [
    [.Yod, .Het, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet, .Nun, .He],
    [.Vav, .Yod, .Mem, .Nun, .Ayin, .Nun, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Het, .Kaf, .Vav]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 31 ∧ verseTotal .Hebrew v1_69 = 1077 := ⟨rfl, rfl⟩

/-- Job 20:14 (Pym 28, 2103). -/
def v1_70 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Mem, .Vav],
    [.Bet, .Mem, .Ayin, .Yod, .Vav],
    [.Nun, .He, .Pe, .KafFinal],
    [.Mem, .Resh, .Vav, .Resh, .Tav],
    [.Pe, .Tav, .Nun, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 28 ∧ verseTotal .Hebrew v1_70 = 2103 := ⟨rfl, rfl⟩

/-- Job 20:15 (Pym 25, 1033). -/
def v1_71 : VerseOf .Hebrew := [
    [.Het, .Yod, .Lamed],
    [.Bet, .Lamed, .Ayin],
    [.Vav, .Yod, .Qof, .Alef, .Nun, .Vav],
    [.Mem, .Bet, .Tet, .Nun, .Vav],
    [.Yod, .Vav, .Resh, .Shin, .Nun, .Vav],
    [.Alef, .Lamed]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 25 ∧ verseTotal .Hebrew v1_71 = 1033 := ⟨rfl, rfl⟩

/-- Job 20:16 (Pym 26, 2412). -/
def v1_72 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin],
    [.Pe, .Tav, .Nun, .Yod, .MemFinal],
    [.Yod, .Yod, .Nun, .Qof],
    [.Tav, .He, .Resh, .Gimel, .He, .Vav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Pe, .Ayin, .He]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 26 ∧ verseTotal .Hebrew v1_72 = 2412 := ⟨rfl, rfl⟩

/-- Job 20:17 (Pym 27, 1492). -/
def v1_73 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Resh, .Alef],
    [.Bet, .Pe, .Lamed, .Gimel, .Vav, .Tav],
    [.Nun, .He, .Resh, .Yod],
    [.Nun, .Het, .Lamed, .Yod],
    [.Dalet, .Bet, .Shin],
    [.Vav, .Het, .Mem, .Alef, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 27 ∧ verseTotal .Hebrew v1_73 = 1492 := ⟨rfl, rfl⟩

/-- Job 20:18 (Pym 31, 1911). -/
def v1_74 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Yod, .Bet],
    [.Yod, .Gimel, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Lamed, .Ayin],
    [.Kaf, .Het, .Yod, .Lamed],
    [.Tav, .Mem, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .Samekh]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 31 ∧ verseTotal .Hebrew v1_74 = 1911 := ⟨rfl, rfl⟩

/-- Job 20:19 (Pym 26, 1135). -/
def v1_75 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Tsadi, .TsadiFinal],
    [.Ayin, .Zayin, .Bet],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Gimel, .Zayin, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Nun, .He, .Vav]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 26 ∧ verseTotal .Hebrew v1_75 = 1135 := ⟨rfl, rfl⟩

/-- Job 20:20 (Pym 27, 736). -/
def v1_76 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Shin, .Lamed, .Vav],
    [.Bet, .Bet, .Tet, .Nun, .Vav],
    [.Bet, .Het, .Mem, .Vav, .Dalet, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 27 ∧ verseTotal .Hebrew v1_76 = 736 := ⟨rfl, rfl⟩

/-- Job 20:21 (Pym 26, 944). -/
def v1_77 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Lamed, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .Lamed],
    [.Tet, .Vav, .Bet, .Vav]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 26 ∧ verseTotal .Hebrew v1_77 = 944 := ⟨rfl, rfl⟩

/-- Job 20:22 (Pym 28, 1970). -/
def v1_78 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Shin, .Pe, .Qof, .Vav],
    [.Yod, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Dalet],
    [.Ayin, .Mem, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Nun, .Vav]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 28 ∧ verseTotal .Hebrew v1_78 = 1970 := ⟨rfl, rfl⟩

/-- Job 20:23 (Pym 40, 1413). -/
def v1_79 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Lamed, .Mem, .Lamed, .Alef],
    [.Bet, .Tet, .Nun, .Vav],
    [.Yod, .Shin, .Lamed, .Het],
    [.Bet, .Vav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Vav, .Yod, .Mem, .Tet, .Resh],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Bet, .Lamed, .Het, .Vav, .Mem, .Vav]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 40 ∧ verseTotal .Hebrew v1_79 = 1413 := ⟨rfl, rfl⟩

/-- Job 20:24 (Pym 26, 2647). -/
def v1_80 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Resh, .Het],
    [.Mem, .Nun, .Shin, .Qof],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Tav, .Het, .Lamed, .Pe, .He, .Vav],
    [.Qof, .Shin, .Tav],
    [.Nun, .Het, .Vav, .Shin, .He]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 26 ∧ verseTotal .Hebrew v1_80 = 2647 := ⟨rfl, rfl⟩

/-- Job 20:25 (Pym 33, 2037). -/
def v1_81 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .PeFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Gimel, .Vav, .He],
    [.Vav, .Bet, .Resh, .Qof],
    [.Mem, .Mem, .Resh, .Resh, .Tav, .Vav],
    [.Yod, .He, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 33 ∧ verseTotal .Hebrew v1_81 = 2037 := ⟨rfl, rfl⟩

/-- Job 20:26 (Pym 41, 2525). -/
def v1_82 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Het, .Shin, .KafFinal],
    [.Tet, .Mem, .Vav, .NunFinal],
    [.Lamed, .Tsadi, .Pe, .Vav, .Nun, .Yod, .Vav],
    [.Tav, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Alef, .Shin],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Het],
    [.Yod, .Resh, .Ayin],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Bet, .Alef, .He, .Lamed, .Vav]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 41 ∧ verseTotal .Hebrew v1_82 = 2525 := ⟨rfl, rfl⟩

/-- Job 20:27 (Pym 25, 1535). -/
def v1_83 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Lamed, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Vav, .Nun, .Vav],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Qof, .Vav, .Mem, .Mem, .He],
    [.Lamed, .Vav]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 25 ∧ verseTotal .Hebrew v1_83 = 1535 := ⟨rfl, rfl⟩

/-- Job 20:28 (Pym 23, 1313). -/
def v1_84 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Lamed],
    [.Yod, .Bet, .Vav, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Nun, .Gimel, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 23 ∧ verseTotal .Hebrew v1_84 = 1313 := ⟨rfl, rfl⟩

/-- Job 20:29 (Pym 29, 1703). -/
def v1_85 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Het, .Lamed, .Qof],
    [.Alef, .Dalet, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Lamed, .Tav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Mem, .Alef, .Lamed]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 29 ∧ verseTotal .Hebrew v1_85 = 1703 := ⟨rfl, rfl⟩

/-- Job 21:1 (Pym 13, 412). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 13 ∧ verseTotal .Hebrew v1_86 = 412 := ⟨rfl, rfl⟩

/-- Job 21:2 (Pym 28, 3115). -/
def v1_87 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Mem, .Lamed, .Tav, .Yod],
    [.Vav, .Tav, .He, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Nun, .Het, .Vav, .Mem, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 28 ∧ verseTotal .Hebrew v1_87 = 3115 := ⟨rfl, rfl⟩

/-- Job 21:3 (Pym 27, 1605). -/
def v1_88 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Het, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Tav, .Lamed, .Ayin, .Yod, .Gimel]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 27 ∧ verseTotal .Hebrew v1_88 = 1605 := ⟨rfl, rfl⟩

/-- Job 21:4 (Pym 30, 1701). -/
def v1_89 : VerseOf .Hebrew := [
    [.He, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .Het, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Tsadi, .Resh],
    [.Resh, .Vav, .Het, .Yod]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 30 ∧ verseTotal .Hebrew v1_89 = 1701 := ⟨rfl, rfl⟩

/-- Job 21:5 (Pym 22, 1095). -/
def v1_90 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .He, .Shin, .Mem, .Vav],
    [.Vav, .Shin, .Yod, .Mem, .Vav],
    [.Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .He]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 22 ∧ verseTotal .Hebrew v1_90 = 1095 := ⟨rfl, rfl⟩

/-- Job 21:6 (Pym 28, 2327). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .Nun, .Bet, .He, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Het, .Zayin],
    [.Bet, .Shin, .Resh, .Yod],
    [.Pe, .Lamed, .Tsadi, .Vav, .Tav]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 28 ∧ verseTotal .Hebrew v1_91 = 2327 := ⟨rfl, rfl⟩

/-- Job 21:7 (Pym 26, 1652). -/
def v1_92 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Het, .Yod, .Vav],
    [.Ayin, .Tav, .Qof, .Vav],
    [.Gimel, .MemFinal],
    [.Gimel, .Bet, .Resh, .Vav],
    [.Het, .Yod, .Lamed]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 26 ∧ verseTotal .Hebrew v1_92 = 1652 := ⟨rfl, rfl⟩

/-- Job 21:8 (Pym 32, 1266). -/
def v1_93 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin, .MemFinal],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod, .He, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 32 ∧ verseTotal .Hebrew v1_93 = 1266 := ⟨rfl, rfl⟩

/-- Job 21:9 (Pym 28, 1510). -/
def v1_94 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Pe, .Het, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Tet],
    [.Alef, .Lamed, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 28 ∧ verseTotal .Hebrew v1_94 = 1510 := ⟨rfl, rfl⟩

/-- Job 21:10 (Pym 29, 2926). -/
def v1_95 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Resh, .Vav],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Ayin, .Lamed],
    [.Tav, .Pe, .Lamed, .Tet],
    [.Pe, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Lamed]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 29 ∧ verseTotal .Hebrew v1_95 = 2926 := ⟨rfl, rfl⟩

/-- Job 21:11 (Pym 29, 1161). -/
def v1_96 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Vav, .Yod, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Lamed, .Dalet, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Qof, .Dalet, .Vav, .NunFinal]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 29 ∧ verseTotal .Hebrew v1_96 = 1161 := ⟨rfl, rfl⟩

/-- Job 21:12 (Pym 26, 1716). -/
def v1_97 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef, .Vav],
    [.Kaf, .Tav, .PeFinal],
    [.Vav, .Kaf, .Nun, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Ayin, .Vav, .Gimel, .Bet]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 26 ∧ verseTotal .Hebrew v1_97 = 1716 := ⟨rfl, rfl⟩

/-- Job 21:13 (Pym 26, 1214). -/
def v1_98 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Lamed, .Vav],
    [.Bet, .Tet, .Vav, .Bet],
    [.Yod, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Resh, .Gimel, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Yod, .Het, .Tav, .Vav]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 26 ∧ verseTotal .Hebrew v1_98 = 1214 := ⟨rfl, rfl⟩

/-- Job 21:14 (Pym 32, 1725). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Nun, .Vav]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 32 ∧ verseTotal .Hebrew v1_99 = 1725 := ⟨rfl, rfl⟩

/-- Job 21:15 (Pym 29, 1029). -/
def v1_100 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Shin, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Bet, .Dalet, .Nun, .Vav],
    [.Vav, .Mem, .He],
    [.Nun, .Vav, .Ayin, .Yod, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Gimel, .Ayin],
    [.Bet, .Vav]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 29 ∧ verseTotal .Hebrew v1_100 = 1029 := ⟨rfl, rfl⟩

/-- Job 21:16 (Pym 27, 1792). -/
def v1_101 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Lamed, .Alef],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Tet, .Vav, .Bet, .MemFinal],
    [.Ayin, .Tsadi, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Resh, .Het, .Qof, .He],
    [.Mem, .Nun, .Yod]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 27 ∧ verseTotal .Hebrew v1_101 = 1792 := ⟨rfl, rfl⟩

/-- Job 21:17 (Pym 40, 1596). -/
def v1_102 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .He],
    [.Nun, .Resh],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .KafFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Alef, .Yod, .Dalet, .MemFinal],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Het, .Lamed, .Qof],
    [.Bet, .Alef, .Pe, .Vav]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 40 ∧ verseTotal .Hebrew v1_102 = 1596 := ⟨rfl, rfl⟩

/-- Job 21:18 (Pym 28, 1655). -/
def v1_103 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Tav, .Bet, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Vav, .Het],
    [.Vav, .Kaf, .Mem, .TsadiFinal],
    [.Gimel, .Nun, .Bet, .Tav, .Vav],
    [.Samekh, .Vav, .Pe, .He]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 28 ∧ verseTotal .Hebrew v1_103 = 1655 := ⟨rfl, rfl⟩

/-- Job 21:19 (Pym 29, 950). -/
def v1_104 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .He],
    [.Yod, .Tsadi, .Pe, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Vav, .Nun, .Vav],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 29 ∧ verseTotal .Hebrew v1_104 = 950 := ⟨rfl, rfl⟩

/-- Job 21:20 (Pym 24, 1916). -/
def v1_105 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Vav],
    [.Kaf, .Yod, .Dalet, .Vav],
    [.Vav, .Mem, .Het, .Mem, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Shin, .Tav, .He]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 24 ∧ verseTotal .Hebrew v1_105 = 1916 := ⟨rfl, rfl⟩

/-- Job 21:21 (Pym 32, 1812). -/
def v1_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Het, .Pe, .Tsadi, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Mem, .Samekh, .Pe, .Resh],
    [.Het, .Dalet, .Shin, .Yod, .Vav],
    [.Het, .Tsadi, .Tsadi, .Vav]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 32 ∧ verseTotal .Hebrew v1_106 = 1812 := ⟨rfl, rfl⟩

/-- Job 21:22 (Pym 24, 1337). -/
def v1_107 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef, .Lamed],
    [.Yod, .Lamed, .Mem, .Dalet],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Resh, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Pe, .Vav, .Tet]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 24 ∧ verseTotal .Hebrew v1_107 = 1337 := ⟨rfl, rfl⟩

/-- Job 21:23 (Pym 26, 1955). -/
def v1_108 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.Tav, .Mem, .Vav],
    [.Kaf, .Lamed, .Vav],
    [.Shin, .Lamed, .Alef, .Nun, .NunFinal],
    [.Vav, .Shin, .Lamed, .Yod, .Vav]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 26 ∧ verseTotal .Hebrew v1_108 = 1955 := ⟨rfl, rfl⟩

/-- Job 21:24 (Pym 27, 1363). -/
def v1_109 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .Yod, .Nun, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Mem, .Het],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Vav],
    [.Yod, .Shin, .Qof, .He]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 27 ∧ verseTotal .Hebrew v1_109 = 1363 := ⟨rfl, rfl⟩

/-- Job 21:25 (Pym 25, 1263). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Pe, .Shin],
    [.Mem, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Tet, .Vav, .Bet, .He]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 25 ∧ verseTotal .Hebrew v1_110 = 1263 := ⟨rfl, rfl⟩

/-- Job 21:26 (Pym 26, 1701). -/
def v1_111 : VerseOf .Hebrew := [
    [.Yod, .Het, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Resh, .Mem, .He],
    [.Tav, .Kaf, .Samekh, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 26 ∧ verseTotal .Hebrew v1_111 = 1701 := ⟨rfl, rfl⟩

/-- Job 21:27 (Pym 30, 2498). -/
def v1_112 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Tav, .Het, .Mem, .Samekh, .Vav]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 30 ∧ verseTotal .Hebrew v1_112 = 2498 := ⟨rfl, rfl⟩

/-- Job 21:28 (Pym 35, 2665). -/
def v1_113 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .He],
    [.Bet, .Yod, .Tav],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Vav, .Alef, .Yod, .He],
    [.Alef, .He, .Lamed],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 35 ∧ verseTotal .Hebrew v1_113 = 2665 := ⟨rfl, rfl⟩

/-- Job 21:29 (Pym 28, 2873). -/
def v1_114 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Vav, .Bet, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Vav, .Alef, .Tav, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Kaf, .Resh, .Vav]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 28 ∧ verseTotal .Hebrew v1_114 = 2873 := ⟨rfl, rfl⟩

/-- Job 21:30 (Pym 29, 1557). -/
def v1_115 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet],
    [.Yod, .Het, .Shin, .KafFinal],
    [.Resh, .Ayin],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav, .Tav],
    [.Yod, .Vav, .Bet, .Lamed, .Vav]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 29 ∧ verseTotal .Hebrew v1_115 = 1557 := ⟨rfl, rfl⟩

/-- Job 21:31 (Pym 31, 1412). -/
def v1_116 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Mem, .Yod],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 31 ∧ verseTotal .Hebrew v1_116 = 1412 := ⟨rfl, rfl⟩

/-- Job 21:32 (Pym 26, 1647). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Qof, .Bet, .Resh, .Vav, .Tav],
    [.Yod, .Vav, .Bet, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Dalet, .Yod, .Shin],
    [.Yod, .Shin, .Qof, .Vav, .Dalet]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 26 ∧ verseTotal .Hebrew v1_117 = 1647 := ⟨rfl, rfl⟩

/-- Job 21:33 (Pym 42, 2210). -/
def v1_118 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Qof, .Vav],
    [.Lamed, .Vav],
    [.Resh, .Gimel, .Bet, .Yod],
    [.Nun, .Het, .Lamed],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Mem, .Shin, .Vav, .KafFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 42 ∧ verseTotal .Hebrew v1_118 = 2210 := ⟨rfl, rfl⟩

/-- Job 21:34 (Pym 30, 2513). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Tav, .Nun, .Het, .Mem, .Vav, .Nun, .Yod],
    [.He, .Bet, .Lamed],
    [.Vav, .Tav, .Shin, .Vav, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Nun, .Shin, .Alef, .Resh],
    [.Mem, .Ayin, .Lamed]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 30 ∧ verseTotal .Hebrew v1_119 = 2513 := ⟨rfl, rfl⟩

/-- Job 22:1 (Pym 19, 1026). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.He, .Tav, .Mem, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 19 ∧ verseTotal .Hebrew v1_120 = 1026 := ⟨rfl, rfl⟩

/-- Job 22:2 (Pym 27, 1137). -/
def v1_121 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef, .Lamed],
    [.Yod, .Samekh, .Kaf, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Kaf, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 27 ∧ verseTotal .Hebrew v1_121 = 1137 := ⟨rfl, rfl⟩

/-- Job 22:3 (Pym 30, 2484). -/
def v1_122 : VerseOf .Hebrew := [
    [.He, .Het, .Pe, .TsadiFinal],
    [.Lamed, .Shin, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Dalet, .Qof],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Tsadi, .Ayin],
    [.Kaf, .Yod],
    [.Tav, .Tav, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 30 ∧ verseTotal .Hebrew v1_122 = 2484 := ⟨rfl, rfl⟩

/-- Job 22:4 (Pym 24, 1324). -/
def v1_123 : VerseOf .Hebrew := [
    [.He, .Mem, .Yod, .Resh, .Alef, .Tav, .KafFinal],
    [.Yod, .Kaf, .Yod, .Het, .KafFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 24 ∧ verseTotal .Hebrew v1_123 = 1324 := ⟨rfl, rfl⟩

/-- Job 22:5 (Pym 23, 1776). -/
def v1_124 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Resh, .Bet, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .TsadiFinal],
    [.Lamed, .Ayin, .Vav, .Nun, .Tav, .Yod, .KafFinal]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 23 ∧ verseTotal .Hebrew v1_124 = 1776 := ⟨rfl, rfl⟩

/-- Job 22:6 (Pym 29, 1797). -/
def v1_125 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Het, .Bet, .Lamed],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Het, .Nun, .MemFinal],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod],
    [.Ayin, .Resh, .Vav, .Mem, .Yod, .MemFinal],
    [.Tav, .Pe, .Shin, .Yod, .Tet]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 29 ∧ verseTotal .Hebrew v1_125 = 1797 := ⟨rfl, rfl⟩

/-- Job 22:7 (Pym 24, 2042). -/
def v1_126 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Yod, .PeFinal],
    [.Tav, .Shin, .Qof, .He],
    [.Vav, .Mem, .Resh, .Ayin, .Bet],
    [.Tav, .Mem, .Nun, .Ayin],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 24 ∧ verseTotal .Hebrew v1_126 = 2042 := ⟨rfl, rfl⟩

/-- Job 22:8 (Pym 28, 1794). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Lamed, .Vav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Shin, .Vav, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 28 ∧ verseTotal .Hebrew v1_127 = 1794 := ⟨rfl, rfl⟩

/-- Job 22:9 (Pym 29, 2839). -/
def v1_128 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Shin, .Lamed, .Het, .Tav],
    [.Resh, .Yod, .Qof, .MemFinal],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav, .Tav],
    [.Yod, .Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .Dalet, .Kaf, .Alef]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 29 ∧ verseTotal .Hebrew v1_128 = 2839 := ⟨rfl, rfl⟩

/-- Job 22:10 (Pym 29, 1504). -/
def v1_129 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Pe, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .He, .Lamed, .KafFinal],
    [.Pe, .Het, .Dalet],
    [.Pe, .Tav, .Alef, .MemFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 29 ∧ verseTotal .Hebrew v1_129 = 1504 := ⟨rfl, rfl⟩

/-- Job 22:11 (Pym 23, 2418). -/
def v1_130 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Het, .Shin, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Vav, .Shin, .Pe, .Ayin, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .Samekh, .KafFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 23 ∧ verseTotal .Hebrew v1_130 = 2418 := ⟨rfl, rfl⟩

/-- Job 22:12 (Pym 32, 1565). -/
def v1_131 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Lamed, .Vav, .He],
    [.Gimel, .Bet, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Resh, .Alef, .Shin],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Mem, .Vav]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 32 ∧ verseTotal .Hebrew v1_131 = 1565 := ⟨rfl, rfl⟩

/-- Job 22:13 (Pym 25, 1673). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Mem, .He],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Lamed],
    [.He, .Bet, .Ayin, .Dalet],
    [.Ayin, .Resh, .Pe, .Lamed],
    [.Yod, .Shin, .Pe, .Vav, .Tet]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 25 ∧ verseTotal .Hebrew v1_132 = 1673 := ⟨rfl, rfl⟩

/-- Job 22:14 (Pym 29, 1949). -/
def v1_133 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Yod, .MemFinal],
    [.Samekh, .Tav, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Het, .Vav, .Gimel],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .He, .Lamed, .KafFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 29 ∧ verseTotal .Hebrew v1_133 = 1949 := ⟨rfl, rfl⟩

/-- Job 22:15 (Pym 25, 2538). -/
def v1_134 : VerseOf .Hebrew := [
    [.He, .Alef, .Resh, .Het],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Shin, .Mem, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Mem, .Tav, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 25 ∧ verseTotal .Hebrew v1_134 = 2538 := ⟨rfl, rfl⟩

/-- Job 22:16 (Pym 24, 1744). -/
def v1_135 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Qof, .Mem, .Tet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tav],
    [.Nun, .He, .Resh],
    [.Yod, .Vav, .Tsadi, .Qof],
    [.Yod, .Samekh, .Vav, .Dalet, .MemFinal]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 24 ∧ verseTotal .Hebrew v1_135 = 1744 := ⟨rfl, rfl⟩

/-- Job 22:17 (Pym 29, 1390). -/
def v1_136 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Mem, .He],
    [.Yod, .Pe, .Ayin, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 29 ∧ verseTotal .Hebrew v1_136 = 1390 := ⟨rfl, rfl⟩

/-- Job 22:18 (Pym 31, 2162). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Lamed, .Alef],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Ayin, .Tsadi, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Resh, .Het, .Qof, .He],
    [.Mem, .Nun, .Yod]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 31 ∧ verseTotal .Hebrew v1_137 = 2162 := ⟨rfl, rfl⟩

/-- Job 22:19 (Pym 27, 1196). -/
def v1_138 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Vav, .Nun, .Qof, .Yod],
    [.Yod, .Lamed, .Ayin, .Gimel],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 27 ∧ verseTotal .Hebrew v1_138 = 1196 := ⟨rfl, rfl⟩

/-- Job 22:20 (Pym 24, 1373). -/
def v1_139 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Het, .Dalet],
    [.Qof, .Yod, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .Resh, .MemFinal],
    [.Alef, .Kaf, .Lamed, .He],
    [.Alef, .Shin]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 24 ∧ verseTotal .Hebrew v1_139 = 1373 := ⟨rfl, rfl⟩

/-- Job 22:21 (Pym 26, 1576). -/
def v1_140 : VerseOf .Hebrew := [
    [.He, .Samekh, .Kaf, .NunFinal],
    [.Nun, .Alef],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .KafFinal],
    [.Tet, .Vav, .Bet, .He]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 26 ∧ verseTotal .Hebrew v1_140 = 1576 := ⟨rfl, rfl⟩

/-- Job 22:22 (Pym 26, 1575). -/
def v1_141 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Mem, .Pe, .Yod, .Vav],
    [.Tav, .Vav, .Resh, .He],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .Vav],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 26 ∧ verseTotal .Hebrew v1_141 = 1575 := ⟨rfl, rfl⟩

/-- Job 22:23 (Pym 29, 2519). -/
def v1_142 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Vav, .Bet],
    [.Ayin, .Dalet],
    [.Shin, .Dalet, .Yod],
    [.Tav, .Bet, .Nun, .He],
    [.Tav, .Resh, .Het, .Yod, .Qof],
    [.Ayin, .Vav, .Lamed, .He],
    [.Mem, .Alef, .He, .Lamed, .KafFinal]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 29 ∧ verseTotal .Hebrew v1_142 = 2519 := ⟨rfl, rfl⟩

/-- Job 22:24 (Pym 27, 2197). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Bet, .Tsadi, .Resh],
    [.Vav, .Bet, .Tsadi, .Vav, .Resh],
    [.Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Pe, .Yod, .Resh]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 27 ∧ verseTotal .Hebrew v1_143 = 2197 := ⟨rfl, rfl⟩

/-- Job 22:25 (Pym 24, 1840). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Shin, .Dalet, .Yod],
    [.Bet, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Tav, .Vav, .Ayin, .Pe, .Vav, .Tav],
    [.Lamed, .KafFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 24 ∧ verseTotal .Hebrew v1_144 = 1840 := ⟨rfl, rfl⟩

/-- Job 22:26 (Pym 28, 2315). -/
def v1_145 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Tav, .Tav, .Ayin, .Nun, .Gimel],
    [.Vav, .Tav, .Shin, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 28 ∧ verseTotal .Hebrew v1_145 = 2315 := ⟨rfl, rfl⟩

/-- Job 22:27 (Pym 25, 2633). -/
def v1_146 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .Tav, .Yod, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .KafFinal],
    [.Vav, .Nun, .Dalet, .Resh, .Yod, .KafFinal],
    [.Tav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 25 ∧ verseTotal .Hebrew v1_146 = 2633 := ⟨rfl, rfl⟩

/-- Job 22:28 (Pym 29, 1694). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Zayin, .Resh],
    [.Alef, .Vav, .Mem, .Resh],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Nun, .Gimel, .He],
    [.Alef, .Vav, .Resh]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 29 ∧ verseTotal .Hebrew v1_147 = 1694 := ⟨rfl, rfl⟩

/-- Job 22:29 (Pym 28, 2002). -/
def v1_148 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Shin, .Pe, .Yod, .Lamed, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Gimel, .Vav, .He],
    [.Vav, .Shin, .Het],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Yod, .Vav, .Shin, .Ayin]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 28 ∧ verseTotal .Hebrew v1_148 = 2002 := ⟨rfl, rfl⟩

/-- Job 22:30 (Pym 21, 729). -/
def v1_149 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Lamed, .Tet],
    [.Alef, .Yod],
    [.Nun, .Qof, .Yod],
    [.Vav, .Nun, .Mem, .Lamed, .Tet],
    [.Bet, .Bet, .Resh],
    [.Kaf, .Pe, .Yod, .KafFinal]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 21 ∧ verseTotal .Hebrew v1_149 = 729 := ⟨rfl, rfl⟩

/-- Job 23:1 (Pym 13, 412). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 13 ∧ verseTotal .Hebrew v1_150 = 412 := ⟨rfl, rfl⟩

/-- Job 23:2 (Pym 26, 1296). -/
def v1_151 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Resh, .Yod],
    [.Shin, .Het, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Bet, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Het, .Tav, .Yod]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 26 ∧ verseTotal .Hebrew v1_151 = 1296 := ⟨rfl, rfl⟩

/-- Job 23:3 (Pym 29, 2119). -/
def v1_152 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Alef, .Bet, .Vav, .Alef],
    [.Ayin, .Dalet],
    [.Tav, .Kaf, .Vav, .Nun, .Tav, .Vav]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 29 ∧ verseTotal .Hebrew v1_152 = 2119 := ⟨rfl, rfl⟩

/-- Job 23:4 (Pym 27, 1909). -/
def v1_153 : VerseOf .Hebrew := [
    [.Alef, .Ayin, .Resh, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Pe, .Yod],
    [.Alef, .Mem, .Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Het, .Vav, .Tav]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 27 ∧ verseTotal .Hebrew v1_153 = 1909 := ⟨rfl, rfl⟩

/-- Job 23:5 (Pym 27, 800). -/
def v1_154 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Ayin, .He],
    [.Mem, .Lamed, .Yod, .MemFinal],
    [.Yod, .Ayin, .Nun, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Nun, .He],
    [.Mem, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 27 ∧ verseTotal .Hebrew v1_154 = 800 := ⟨rfl, rfl⟩

/-- Job 23:6 (Pym 26, 1009). -/
def v1_155 : VerseOf .Hebrew := [
    [.He, .Bet, .Resh, .Bet],
    [.Kaf, .Het],
    [.Yod, .Resh, .Yod, .Bet],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .MemFinal],
    [.Bet, .Yod]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 26 ∧ verseTotal .Hebrew v1_155 = 1009 := ⟨rfl, rfl⟩

/-- Job 23:7 (Pym 27, 1798). -/
def v1_156 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Yod, .Shin, .Resh],
    [.Nun, .Vav, .Kaf, .Het],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Pe, .Lamed, .Tet, .He],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Mem, .Shin, .Pe, .Tet, .Yod]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 27 ∧ verseTotal .Hebrew v1_156 = 1798 := ⟨rfl, rfl⟩

/-- Job 23:8 (Pym 29, 735). -/
def v1_157 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Alef, .He, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 29 ∧ verseTotal .Hebrew v1_157 = 735 := ⟨rfl, rfl⟩

/-- Job 23:9 (Pym 31, 1731). -/
def v1_158 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Bet, .Ayin, .Shin, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Zayin],
    [.Yod, .Ayin, .Tet, .PeFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Alef, .He]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 31 ∧ verseTotal .Hebrew v1_158 = 1731 := ⟨rfl, rfl⟩

/-- Job 23:10 (Pym 24, 708). -/
def v1_159 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Bet, .Het, .Nun, .Nun, .Yod],
    [.Kaf, .Zayin, .He, .Bet],
    [.Alef, .Tsadi, .Alef]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 24 ∧ verseTotal .Hebrew v1_159 = 708 := ⟨rfl, rfl⟩

/-- Job 23:11 (Pym 27, 2000). -/
def v1_160 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Shin, .Resh, .Vav],
    [.Alef, .Het, .Zayin, .He],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Shin, .Mem, .Resh, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tet]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 27 ∧ verseTotal .Hebrew v1_160 = 2000 := ⟨rfl, rfl⟩

/-- Job 23:12 (Pym 32, 2855). -/
def v1_161 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Yod, .Shin],
    [.Mem, .Het, .Qof, .Yod],
    [.Tsadi, .Pe, .Nun, .Tav, .Yod],
    [.Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod, .Vav]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 32 ∧ verseTotal .Hebrew v1_161 = 2855 := ⟨rfl, rfl⟩

/-- Job 23:13 (Pym 30, 1707). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Alef, .Het, .Dalet],
    [.Vav, .Mem, .Yod],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Yod, .Ayin, .Shin]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 30 ∧ verseTotal .Hebrew v1_162 = 1707 := ⟨rfl, rfl⟩

/-- Job 23:14 (Pym 22, 1348). -/
def v1_163 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Lamed, .Yod, .MemFinal],
    [.Het, .Qof, .Yod],
    [.Vav, .Kaf, .He, .Nun, .He],
    [.Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 22 ∧ verseTotal .Hebrew v1_163 = 1348 := ⟨rfl, rfl⟩

/-- Job 23:15 (Pym 28, 1138). -/
def v1_164 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Bet, .He, .Lamed],
    [.Alef, .Tav, .Bet, .Vav, .Nun, .NunFinal],
    [.Vav, .Alef, .Pe, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 28 ∧ verseTotal .Hebrew v1_164 = 1138 := ⟨rfl, rfl⟩

/-- Job 23:16 (Pym 20, 736). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Resh, .KafFinal],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Shin, .Dalet, .Yod],
    [.He, .Bet, .He, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 20 ∧ verseTotal .Hebrew v1_165 = 736 := ⟨rfl, rfl⟩

/-- Job 23:17 (Pym 27, 1541). -/
def v1_166 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tsadi, .Mem, .Tav, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Kaf, .Samekh, .He],
    [.Alef, .Pe, .Lamed]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 27 ∧ verseTotal .Hebrew v1_166 = 1541 := ⟨rfl, rfl⟩

/-- Job 24:1 (Pym 33, 1515). -/
def v1_167 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Mem, .Shin, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tsadi, .Pe, .Nun, .Vav],
    [.Ayin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Lamed, .Alef],
    [.Het, .Zayin, .Vav],
    [.Yod, .Mem, .Yod, .Vav]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 33 ∧ verseTotal .Hebrew v1_167 = 1515 := ⟨rfl, rfl⟩

/-- Job 24:2 (Pym 22, 1382). -/
def v1_168 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Lamed, .Vav, .Tav],
    [.Yod, .Shin, .Yod, .Gimel, .Vav],
    [.Ayin, .Dalet, .Resh],
    [.Gimel, .Zayin, .Lamed, .Vav],
    [.Vav, .Yod, .Resh, .Ayin, .Vav]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 22 ∧ verseTotal .Hebrew v1_168 = 1382 := ⟨rfl, rfl⟩

/-- Job 24:3 (Pym 28, 1522). -/
def v1_169 : VerseOf .Hebrew := [
    [.Het, .Mem, .Vav, .Resh],
    [.Yod, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Nun, .He, .Gimel, .Vav],
    [.Yod, .Het, .Bet, .Lamed, .Vav],
    [.Shin, .Vav, .Resh],
    [.Alef, .Lamed, .Mem, .Nun, .He]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 28 ∧ verseTotal .Hebrew v1_169 = 1522 := ⟨rfl, rfl⟩

/-- Job 24:4 (Pym 28, 878). -/
def v1_170 : VerseOf .Hebrew := [
    [.Yod, .Tet, .Vav],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Yod, .Het, .Dalet],
    [.Het, .Bet, .Alef, .Vav],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 28 ∧ verseTotal .Hebrew v1_170 = 878 := ⟨rfl, rfl⟩

/-- Job 24:5 (Pym 45, 2631). -/
def v1_171 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Pe, .Resh, .Alef, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Pe, .Ayin, .Lamed, .MemFinal],
    [.Mem, .Shin, .Het, .Resh, .Yod],
    [.Lamed, .Tet, .Resh, .PeFinal],
    [.Ayin, .Resh, .Bet, .He],
    [.Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Nun, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 45 ∧ verseTotal .Hebrew v1_171 = 2631 := ⟨rfl, rfl⟩

/-- Job 24:6 (Pym 27, 2087). -/
def v1_172 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .Vav],
    [.Yod, .Qof, .Tsadi, .Yod, .Resh, .Vav],
    [.Vav, .Kaf, .Resh, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Yod, .Lamed, .Qof, .Shin, .Vav]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 27 ∧ verseTotal .Hebrew v1_172 = 2087 := ⟨rfl, rfl⟩

/-- Job 24:7 (Pym 29, 1702). -/
def v1_173 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Samekh, .Vav, .Tav],
    [.Bet, .Qof, .Resh, .He]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 29 ∧ verseTotal .Hebrew v1_173 = 1702 := ⟨rfl, rfl⟩

/-- Job 24:8 (Pym 29, 1382). -/
def v1_174 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Resh, .MemFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Tet, .Bet, .Vav],
    [.Vav, .Mem, .Bet, .Lamed, .Yod],
    [.Mem, .Het, .Samekh, .He],
    [.Het, .Bet, .Qof, .Vav],
    [.Tsadi, .Vav, .Resh]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 29 ∧ verseTotal .Hebrew v1_174 = 1382 := ⟨rfl, rfl⟩

/-- Job 24:9 (Pym 23, 1148). -/
def v1_175 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Zayin, .Lamed, .Vav],
    [.Mem, .Shin, .Dalet],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Nun, .Yod],
    [.Yod, .Het, .Bet, .Lamed, .Vav]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 23 ∧ verseTotal .Hebrew v1_175 = 1148 := ⟨rfl, rfl⟩

/-- Job 24:10 (Pym 28, 1752). -/
def v1_176 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Lamed, .Yod],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Vav, .Resh, .Ayin, .Bet, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Vav],
    [.Ayin, .Mem, .Resh]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 28 ∧ verseTotal .Hebrew v1_176 = 1752 := ⟨rfl, rfl⟩

/-- Job 24:11 (Pym 29, 1874). -/
def v1_177 : VerseOf .Hebrew := [
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Vav, .Resh, .Tav, .MemFinal],
    [.Yod, .Tsadi, .He, .Yod, .Resh, .Vav],
    [.Yod, .Qof, .Bet, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Yod, .Tsadi, .Mem, .Alef, .Vav]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 29 ∧ verseTotal .Hebrew v1_177 = 1874 := ⟨rfl, rfl⟩

/-- Job 24:12 (Pym 41, 3261). -/
def v1_178 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Yod, .Resh],
    [.Mem, .Tav, .Yod, .MemFinal],
    [.Yod, .Nun, .Alef, .Qof, .Vav],
    [.Vav, .Nun, .Pe, .Shin],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Tav, .Shin, .Vav, .Ayin],
    [.Vav, .Alef, .Lamed, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Tav, .Pe, .Lamed, .He]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 41 ∧ verseTotal .Hebrew v1_178 = 3261 := ⟨rfl, rfl⟩

/-- Job 24:13 (Pym 41, 2281). -/
def v1_179 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Mem, .Resh, .Dalet, .Yod],
    [.Alef, .Vav, .Resh],
    [.Lamed, .Alef],
    [.He, .Kaf, .Yod, .Resh, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Tav, .Yod, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 41 ∧ verseTotal .Hebrew v1_179 = 2281 := ⟨rfl, rfl⟩

/-- Job 24:14 (Pym 38, 1234). -/
def v1_180 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Vav, .Resh],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Resh, .Vav, .Tsadi, .Het],
    [.Yod, .Qof, .Tet, .Lamed],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Vav, .Bet, .Lamed, .Yod, .Lamed, .He],
    [.Yod, .He, .Yod],
    [.Kaf, .Gimel, .Nun, .Bet]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 38 ∧ verseTotal .Hebrew v1_180 = 1234 := ⟨rfl, rfl⟩

/-- Job 24:15 (Pym 41, 3846). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Nun, .Alef, .PeFinal],
    [.Shin, .Mem, .Resh, .He],
    [.Nun, .Shin, .PeFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Resh, .Nun, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Vav, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Yod, .MemFinal]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 41 ∧ verseTotal .Hebrew v1_181 = 3846 := ⟨rfl, rfl⟩

/-- Job 24:16 (Pym 31, 2344). -/
def v1_182 : VerseOf .Hebrew := [
    [.Het, .Tav, .Resh],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Het, .Tav, .Mem, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Vav, .Resh]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 31 ∧ verseTotal .Hebrew v1_182 = 2344 := ⟨rfl, rfl⟩

/-- Job 24:17 (Pym 33, 2281). -/
def v1_183 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Het, .Dalet, .Vav],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Mem, .Vav],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Kaf, .Yod, .Resh],
    [.Bet, .Lamed, .He, .Vav, .Tav],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 33 ∧ verseTotal .Hebrew v1_183 = 2281 := ⟨rfl, rfl⟩

/-- Job 24:18 (Pym 40, 2613). -/
def v1_184 : VerseOf .Hebrew := [
    [.Qof, .Lamed],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Qof, .Lamed, .Lamed],
    [.Het, .Lamed, .Qof, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Nun, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 40 ∧ verseTotal .Hebrew v1_184 = 2613 := ⟨rfl, rfl⟩

/-- Job 24:19 (Pym 27, 1046). -/
def v1_185 : VerseOf .Hebrew := [
    [.Tsadi, .Yod, .He],
    [.Gimel, .MemFinal],
    [.Het, .MemFinal],
    [.Yod, .Gimel, .Zayin, .Lamed, .Vav],
    [.Mem, .Yod, .Mem, .Yod],
    [.Shin, .Lamed, .Gimel],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Het, .Tet, .Alef, .Vav]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 27 ∧ verseTotal .Hebrew v1_185 = 1046 := ⟨rfl, rfl⟩

/-- Job 24:20 (Pym 37, 2935). -/
def v1_186 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Kaf, .Het, .He, .Vav],
    [.Resh, .Het, .MemFinal],
    [.Mem, .Tav, .Qof, .Vav],
    [.Resh, .Mem, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Vav, .Tav, .Shin, .Bet, .Resh],
    [.Kaf, .Ayin, .TsadiFinal],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 37 ∧ verseTotal .Hebrew v1_186 = 2935 := ⟨rfl, rfl⟩

/-- Job 24:21 (Pym 25, 1319). -/
def v1_187 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .He],
    [.Ayin, .Qof, .Resh, .He],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Dalet],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Tet, .Yod, .Bet]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 25 ∧ verseTotal .Hebrew v1_187 = 1319 := ⟨rfl, rfl⟩

/-- Job 24:22 (Pym 31, 1049). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .KafFinal],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Het, .Vav],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .NunFinal],
    [.Bet, .Het, .Yod, .Yod, .NunFinal]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 31 ∧ verseTotal .Hebrew v1_188 = 1049 := ⟨rfl, rfl⟩

/-- Job 24:23 (Pym 29, 1517). -/
def v1_189 : VerseOf .Hebrew := [
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Yod, .Shin, .Ayin, .NunFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 29 ∧ verseTotal .Hebrew v1_189 = 1517 := ⟨rfl, rfl⟩

/-- Job 24:24 (Pym 40, 2322). -/
def v1_190 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .Vav],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .He, .Mem, .Kaf, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Yod, .Qof, .Pe, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Kaf, .Resh, .Alef, .Shin],
    [.Shin, .Bet, .Lamed, .Tav],
    [.Yod, .Mem, .Lamed, .Vav]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 40 ∧ verseTotal .Hebrew v1_190 = 2322 := ⟨rfl, rfl⟩

/-- Job 24:25 (Pym 28, 1221). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Vav],
    [.Mem, .Yod],
    [.Yod, .Kaf, .Zayin, .Yod, .Bet, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .Alef, .Lamed],
    [.Mem, .Lamed, .Tav, .Yod]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 28 ∧ verseTotal .Hebrew v1_191 = 1221 := ⟨rfl, rfl⟩

/-- Job 25:1 (Pym 17, 756). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Bet, .Lamed, .Dalet, .Dalet],
    [.He, .Shin, .Het, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 17 ∧ verseTotal .Hebrew v1_192 = 756 := ⟨rfl, rfl⟩

/-- Job 25:2 (Pym 25, 1644). -/
def v1_193 : VerseOf .Hebrew := [
    [.He, .Mem, .Shin, .Lamed],
    [.Vav, .Pe, .Het, .Dalet],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Mem, .Resh, .Vav, .Mem, .Yod, .Vav]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 25 ∧ verseTotal .Hebrew v1_193 = 1644 := ⟨rfl, rfl⟩

/-- Job 25:3 (Pym 30, 1319). -/
def v1_194 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Lamed, .Gimel, .Dalet, .Vav, .Dalet, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Vav, .Resh, .He, .Vav]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 30 ∧ verseTotal .Hebrew v1_194 = 1319 := ⟨rfl, rfl⟩

/-- Job 25:4 (Pym 29, 1202). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Yod, .Tsadi, .Dalet, .Qof],
    [.Alef, .Nun, .Vav, .Shin],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Vav, .Mem, .He],
    [.Yod, .Zayin, .Kaf, .He],
    [.Yod, .Lamed, .Vav, .Dalet],
    [.Alef, .Shin, .He]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 29 ∧ verseTotal .Hebrew v1_195 = 1202 := ⟨rfl, rfl⟩

/-- Job 25:5 (Pym 33, 756). -/
def v1_196 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Ayin, .Dalet],
    [.Yod, .Resh, .Het],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .He, .Yod, .Lamed],
    [.Vav, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 33 ∧ verseTotal .Hebrew v1_196 = 756 := ⟨rfl, rfl⟩

/-- Job 25:6 (Pym 22, 1327). -/
def v1_197 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Resh, .Mem, .He],
    [.Vav, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Vav, .Lamed, .Ayin, .He]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 22 ∧ verseTotal .Hebrew v1_197 = 1327 := ⟨rfl, rfl⟩

/-- Job 26:1 (Pym 13, 412). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 13 ∧ verseTotal .Hebrew v1_198 = 412 := ⟨rfl, rfl⟩

/-- Job 26:2 (Pym 24, 1983). -/
def v1_199 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Ayin, .Zayin, .Resh, .Tav],
    [.Lamed, .Lamed, .Alef],
    [.Kaf, .Het],
    [.He, .Vav, .Shin, .Ayin, .Tav],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Ayin, .Zayin]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 24 ∧ verseTotal .Hebrew v1_199 = 1983 := ⟨rfl, rfl⟩

/-- Job 26:3 (Pym 27, 2193). -/
def v1_200 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Ayin, .Tsadi, .Tav],
    [.Lamed, .Lamed, .Alef],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Tav, .Vav, .Shin, .Yod, .He],
    [.Lamed, .Resh, .Bet],
    [.He, .Vav, .Dalet, .Ayin, .Tav]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 27 ∧ verseTotal .Hebrew v1_200 = 2193 := ⟨rfl, rfl⟩

/-- Job 26:4 (Pym 26, 2045). -/
def v1_201 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Gimel, .Dalet, .Tav],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Vav, .Nun, .Shin, .Mem, .Tav],
    [.Mem, .Yod],
    [.Yod, .Tsadi, .Alef, .He],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 26 ∧ verseTotal .Hebrew v1_201 = 2045 := ⟨rfl, rfl⟩

/-- Job 26:5 (Pym 26, 1795). -/
def v1_202 : VerseOf .Hebrew := [
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Yod, .Het, .Vav, .Lamed, .Lamed, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Kaf, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 26 ∧ verseTotal .Hebrew v1_202 = 1795 := ⟨rfl, rfl⟩

/-- Job 26:6 (Pym 26, 1362). -/
def v1_203 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Samekh, .Vav, .Tav],
    [.Lamed, .Alef, .Bet, .Dalet, .Vav, .NunFinal]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 26 ∧ verseTotal .Hebrew v1_203 = 1362 := ⟨rfl, rfl⟩

/-- Job 26:7 (Pym 25, 1714). -/
def v1_204 : VerseOf .Hebrew := [
    [.Nun, .Tet, .He],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Tav, .He, .Vav],
    [.Tav, .Lamed, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Bet, .Lamed, .Yod],
    [.Mem, .He]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 25 ∧ verseTotal .Hebrew v1_204 = 1714 := ⟨rfl, rfl⟩

/-- Job 26:8 (Pym 25, 1947). -/
def v1_205 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Ayin, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Bet, .Qof, .Ayin],
    [.Ayin, .Nun, .NunFinal],
    [.Tav, .Het, .Tav, .MemFinal]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 25 ∧ verseTotal .Hebrew v1_205 = 1947 := ⟨rfl, rfl⟩

/-- Job 26:9 (Pym 22, 1160). -/
def v1_206 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Het, .Zayin],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Samekh, .He],
    [.Pe, .Resh, .Shin, .Zayin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Nun, .Nun, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 22 ∧ verseTotal .Hebrew v1_206 = 1160 := ⟨rfl, rfl⟩

/-- Job 26:10 (Pym 27, 2028). -/
def v1_207 : VerseOf .Hebrew := [
    [.Het, .Qof],
    [.Het, .Gimel],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Tav, .Kaf, .Lamed, .Yod, .Tav],
    [.Alef, .Vav, .Resh],
    [.Ayin, .MemFinal],
    [.Het, .Shin, .KafFinal]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 27 ∧ verseTotal .Hebrew v1_207 = 2028 := ⟨rfl, rfl⟩

/-- Job 26:11 (Pym 27, 2088). -/
def v1_208 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Vav, .Pe, .Pe, .Vav],
    [.Vav, .Yod, .Tav, .Mem, .He, .Vav],
    [.Mem, .Gimel, .Ayin, .Resh, .Tav, .Vav]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 27 ∧ verseTotal .Hebrew v1_208 = 2088 := ⟨rfl, rfl⟩

/-- Job 26:12 (Pym 24, 1581). -/
def v1_209 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Het, .Vav],
    [.Resh, .Gimel, .Ayin],
    [.He, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Vav, .Bet, .Nun, .Tav, .Vav],
    [.Mem, .Het, .TsadiFinal],
    [.Resh, .He, .Bet]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 24 ∧ verseTotal .Hebrew v1_209 = 1581 := ⟨rfl, rfl⟩

/-- Job 26:13 (Pym 27, 1868). -/
def v1_210 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .Het, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .Pe, .Resh, .He],
    [.Het, .Lamed, .Lamed, .He],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Het, .Shin],
    [.Bet, .Resh, .Yod, .Het]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 27 ∧ verseTotal .Hebrew v1_210 = 1868 := ⟨rfl, rfl⟩

/-- Job 26:14 (Pym 46, 3573). -/
def v1_211 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Mem, .He],
    [.Shin, .Mem, .TsadiFinal],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Resh, .Ayin, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Mem, .Yod],
    [.Yod, .Tav, .Bet, .Vav, .Nun, .NunFinal]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 46 ∧ verseTotal .Hebrew v1_211 = 3573 := ⟨rfl, rfl⟩

/-- Job 27:1 (Pym 20, 1509). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Shin, .Alef, .Tav],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 20 ∧ verseTotal .Hebrew v1_212 = 1509 := ⟨rfl, rfl⟩

/-- Job 27:2 (Pym 24, 1768). -/
def v1_213 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Lamed],
    [.He, .Samekh, .Yod, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Vav, .Shin, .Dalet, .Yod],
    [.He, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 24 ∧ verseTotal .Hebrew v1_213 = 1768 := ⟨rfl, rfl⟩

/-- Job 27:3 (Pym 26, 1327). -/
def v1_214 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Shin, .Mem, .Tav, .Yod],
    [.Bet, .Yod],
    [.Vav, .Resh, .Vav, .Het],
    [.Alef, .Lamed, .Vav, .He],
    [.Bet, .Alef, .Pe, .Yod]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 26 ∧ verseTotal .Hebrew v1_214 = 1327 := ⟨rfl, rfl⟩

/-- Job 27:4 (Pym 32, 2324). -/
def v1_215 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Dalet, .Bet, .Resh, .Nun, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .He, .Gimel, .He],
    [.Resh, .Mem, .Yod, .He]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 32 ∧ verseTotal .Hebrew v1_215 = 2324 := ⟨rfl, rfl⟩

/-- Job 27:5 (Pym 38, 2276). -/
def v1_216 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Gimel, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Tav, .Mem, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 38 ∧ verseTotal .Hebrew v1_216 = 2276 := ⟨rfl, rfl⟩

/-- Job 27:6 (Pym 33, 1932). -/
def v1_217 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.He, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.Yod, .Het, .Resh, .PeFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Mem, .Yod, .Mem, .Yod]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 33 ∧ verseTotal .Hebrew v1_217 = 1932 := ⟨rfl, rfl⟩

/-- Job 27:7 (Pym 23, 1406). -/
def v1_218 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Kaf, .Resh, .Shin, .Ayin],
    [.Alef, .Yod, .Bet, .Yod],
    [.Vav, .Mem, .Tav, .Qof, .Vav, .Mem, .Mem, .Yod],
    [.Kaf, .Ayin, .Vav, .Lamed]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 23 ∧ verseTotal .Hebrew v1_218 = 1406 := ⟨rfl, rfl⟩

/-- Job 27:8 (Pym 30, 2169). -/
def v1_219 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Tav, .Qof, .Vav, .Tav],
    [.Het, .Nun, .PeFinal],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Tsadi, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 30 ∧ verseTotal .Hebrew v1_219 = 2169 := ⟨rfl, rfl⟩

/-- Job 27:9 (Pym 25, 1972). -/
def v1_220 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Ayin, .Qof, .Tav, .Vav],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tsadi, .Resh, .He]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 25 ∧ verseTotal .Hebrew v1_220 = 1972 := ⟨rfl, rfl⟩

/-- Job 27:10 (Pym 25, 1863). -/
def v1_221 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Tav, .Ayin, .Nun, .Gimel],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 25 ∧ verseTotal .Hebrew v1_221 = 1863 := ⟨rfl, rfl⟩

/-- Job 27:11 (Pym 27, 1709). -/
def v1_222 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .MemFinal],
    [.Shin, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Het, .Dalet]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 27 ∧ verseTotal .Hebrew v1_222 = 1709 := ⟨rfl, rfl⟩

/-- Job 27:12 (Pym 28, 1644). -/
def v1_223 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Het, .Zayin, .Yod, .Tav, .MemFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Tav, .He, .Bet, .Lamed, .Vav]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 28 ∧ verseTotal .Hebrew v1_223 = 1644 := ⟨rfl, rfl⟩

/-- Job 27:13 (Pym 34, 2298). -/
def v1_224 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Het, .Lamed, .Qof],
    [.Alef, .Dalet, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Vav, .Nun, .Het, .Lamed, .Tav],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Shin, .Dalet, .Yod],
    [.Yod, .Qof, .Het, .Vav]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 34 ∧ verseTotal .Hebrew v1_224 = 2298 := ⟨rfl, rfl⟩

/-- Job 27:14 (Pym 33, 1314). -/
def v1_225 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Resh, .Bet, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Het, .Resh, .Bet],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 33 ∧ verseTotal .Hebrew v1_225 = 1314 := ⟨rfl, rfl⟩

/-- Job 27:15 (Pym 30, 2347). -/
def v1_226 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .Dalet, .Vav],
    [.Bet, .Mem, .Vav, .Tav],
    [.Yod, .Qof, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Kaf, .Yod, .Nun, .He]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 30 ∧ verseTotal .Hebrew v1_226 = 2347 := ⟨rfl, rfl⟩

/-- Job 27:16 (Pym 27, 1615). -/
def v1_227 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Tsadi, .Bet, .Resh],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Het, .Mem, .Resh],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Mem, .Lamed, .Bet, .Vav, .Shin]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 27 ∧ verseTotal .Hebrew v1_227 = 1615 := ⟨rfl, rfl⟩

/-- Job 27:17 (Pym 24, 1116). -/
def v1_228 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Lamed, .Bet, .Shin],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Nun, .Qof, .Yod],
    [.Yod, .Het, .Lamed, .Qof]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 24 ∧ verseTotal .Hebrew v1_228 = 1116 := ⟨rfl, rfl⟩

/-- Job 27:18 (Pym 21, 1691). -/
def v1_229 : VerseOf .Hebrew := [
    [.Bet, .Nun, .He],
    [.Kaf, .Ayin, .Shin],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Kaf, .Samekh, .Kaf, .He],
    [.Ayin, .Shin, .He],
    [.Nun, .Tsadi, .Resh]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 21 ∧ verseTotal .Hebrew v1_229 = 1691 := ⟨rfl, rfl⟩

/-- Job 27:19 (Pym 29, 1557). -/
def v1_230 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Yod, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Pe, .Qof, .Het],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 29 ∧ verseTotal .Hebrew v1_230 = 1557 := ⟨rfl, rfl⟩

/-- Job 27:20 (Pym 28, 1964). -/
def v1_231 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Yod, .Gimel, .He, .Vav],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Bet, .Lamed, .He, .Vav, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Gimel, .Nun, .Bet, .Tav, .Vav],
    [.Samekh, .Vav, .Pe, .He]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 28 ∧ verseTotal .Hebrew v1_231 = 1964 := ⟨rfl, rfl⟩

/-- Job 27:21 (Pym 25, 1365). -/
def v1_232 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef, .He, .Vav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Ayin, .Resh, .He, .Vav],
    [.Mem, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 25 ∧ verseTotal .Hebrew v1_232 = 1365 := ⟨rfl, rfl⟩

/-- Job 27:22 (Pym 28, 1103). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Mem, .Lamed],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Bet, .Resh, .Vav, .Het],
    [.Yod, .Bet, .Resh, .Het]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 28 ∧ verseTotal .Hebrew v1_233 = 1103 := ⟨rfl, rfl⟩

/-- Job 27:23 (Pym 28, 1760). -/
def v1_234 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Pe, .Qof],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Kaf, .Pe, .Yod, .Mem, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 28 ∧ verseTotal .Hebrew v1_234 = 1760 := ⟨rfl, rfl⟩

/-- Job 28:1 (Pym 25, 1026). -/
def v1_235 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Vav, .Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Zayin, .He, .Bet],
    [.Yod, .Zayin, .Qof, .Vav]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 25 ∧ verseTotal .Hebrew v1_235 = 1026 := ⟨rfl, rfl⟩

/-- Job 28:2 (Pym 24, 1381). -/
def v1_236 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Mem, .Ayin, .Pe, .Resh],
    [.Yod, .Qof, .Het],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Tsadi, .Vav, .Qof],
    [.Nun, .Het, .Vav, .Shin, .He]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 24 ∧ verseTotal .Hebrew v1_236 = 1381 := ⟨rfl, rfl⟩

/-- Job 28:3 (Pym 36, 2896). -/
def v1_237 : VerseOf .Hebrew := [
    [.Qof, .TsadiFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Het, .Shin, .KafFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Tav, .Kaf, .Lamed, .Yod, .Tav],
    [.He, .Vav, .Alef],
    [.Het, .Vav, .Qof, .Resh],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Pe, .Lamed],
    [.Vav, .Tsadi, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 36 ∧ verseTotal .Hebrew v1_237 = 2896 := ⟨rfl, rfl⟩

/-- Job 28:4 (Pym 35, 2140). -/
def v1_238 : VerseOf .Hebrew := [
    [.Pe, .Resh, .TsadiFinal],
    [.Nun, .Het, .Lamed],
    [.Mem, .Ayin, .MemFinal],
    [.Gimel, .Resh],
    [.He, .Nun, .Shin, .Kaf, .Het, .Yod, .MemFinal],
    [.Mem, .Nun, .Yod],
    [.Resh, .Gimel, .Lamed],
    [.Dalet, .Lamed, .Vav],
    [.Mem, .Alef, .Nun, .Vav, .Shin],
    [.Nun, .Ayin, .Vav]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 35 ∧ verseTotal .Hebrew v1_238 = 2140 := ⟨rfl, rfl⟩

/-- Job 28:5 (Pym 28, 1956). -/
def v1_239 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Tav, .Het, .Tav, .Yod, .He],
    [.Nun, .He, .Pe, .KafFinal],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Shin]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 28 ∧ verseTotal .Hebrew v1_239 = 1956 := ⟨rfl, rfl⟩

/-- Job 28:6 (Pym 23, 1410). -/
def v1_240 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Samekh, .Pe, .Yod, .Resh],
    [.Alef, .Bet, .Nun, .Yod, .He],
    [.Vav, .Ayin, .Pe, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Lamed, .Vav]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 23 ∧ verseTotal .Hebrew v1_240 = 1410 := ⟨rfl, rfl⟩

/-- Job 28:7 (Pym 27, 1648). -/
def v1_241 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Yod, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Ayin, .Yod, .Tet],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Zayin, .Pe, .Tav, .Vav],
    [.Ayin, .Yod, .NunFinal],
    [.Alef, .Yod, .He]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 27 ∧ verseTotal .Hebrew v1_241 = 1648 := ⟨rfl, rfl⟩

/-- Job 28:8 (Pym 27, 1305). -/
def v1_242 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Dalet, .Resh, .Yod, .Kaf, .He, .Vav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Het, .TsadiFinal],
    [.Lamed, .Alef],
    [.Ayin, .Dalet, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Het, .Lamed]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 27 ∧ verseTotal .Hebrew v1_242 = 1305 := ⟨rfl, rfl⟩

/-- Job 28:9 (Pym 23, 1948). -/
def v1_243 : VerseOf .Hebrew := [
    [.Bet, .Het, .Lamed, .Mem, .Yod, .Shin],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.He, .Pe, .KafFinal],
    [.Mem, .Shin, .Resh, .Shin],
    [.He, .Resh, .Yod, .MemFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 23 ∧ verseTotal .Hebrew v1_243 = 1948 := ⟨rfl, rfl⟩

/-- Job 28:10 (Pym 28, 2245). -/
def v1_244 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Vav, .Resh, .Vav, .Tav],
    [.Yod, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Qof, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Qof, .Resh],
    [.Resh, .Alef, .Tav, .He],
    [.Ayin, .Yod, .Nun, .Vav]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 28 ∧ verseTotal .Hebrew v1_244 = 2245 := ⟨rfl, rfl⟩

/-- Job 28:11 (Pym 24, 1902). -/
def v1_245 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Kaf, .Yod],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Het, .Bet, .Shin],
    [.Vav, .Tav, .Ayin, .Lamed, .Mem, .He],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Vav, .Resh]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 24 ∧ verseTotal .Hebrew v1_245 = 1902 := ⟨rfl, rfl⟩

/-- Job 28:12 (Pym 27, 998). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Kaf, .Mem, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Vav, .Alef, .Yod],
    [.Zayin, .He],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 27 ∧ verseTotal .Hebrew v1_246 = 998 := ⟨rfl, rfl⟩

/-- Job 28:13 (Pym 29, 1701). -/
def v1_247 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Nun, .Vav, .Shin],
    [.Ayin, .Resh, .Kaf, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 29 ∧ verseTotal .Hebrew v1_247 = 1701 := ⟨rfl, rfl⟩

/-- Job 28:14 (Pym 27, 1233). -/
def v1_248 : VerseOf .Hebrew := [
    [.Tav, .He, .Vav, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Yod],
    [.He, .Yod, .Alef],
    [.Vav, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 27 ∧ verseTotal .Hebrew v1_248 = 1233 := ⟨rfl, rfl⟩

/-- Job 28:15 (Pym 29, 2483). -/
def v1_249 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Qof, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Het, .Yod, .Resh, .He]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 29 ∧ verseTotal .Hebrew v1_249 = 2483 := ⟨rfl, rfl⟩

/-- Job 28:16 (Pym 27, 2298). -/
def v1_250 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Lamed, .He],
    [.Bet, .Kaf, .Tav, .MemFinal],
    [.Alef, .Vav, .Pe, .Yod, .Resh],
    [.Bet, .Shin, .He, .MemFinal],
    [.Yod, .Qof, .Resh],
    [.Vav, .Samekh, .Pe, .Yod, .Resh]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 27 ∧ verseTotal .Hebrew v1_250 = 2298 := ⟨rfl, rfl⟩

/-- Job 28:17 (Pym 30, 2073). -/
def v1_251 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Resh, .Kaf, .Nun, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Zayin, .Kaf, .Vav, .Kaf, .Yod, .Tav],
    [.Vav, .Tav, .Mem, .Vav, .Resh, .Tav, .He],
    [.Kaf, .Lamed, .Yod],
    [.Pe, .Zayin]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 30 ∧ verseTotal .Hebrew v1_251 = 2073 := ⟨rfl, rfl⟩

/-- Job 28:18 (Pym 31, 1955). -/
def v1_252 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Mem, .Vav, .Tav],
    [.Vav, .Gimel, .Bet, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Vav, .Mem, .Shin, .KafFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 31 ∧ verseTotal .Hebrew v1_252 = 1955 := ⟨rfl, rfl⟩

/-- Job 28:19 (Pym 29, 2413). -/
def v1_253 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Resh, .Kaf, .Nun, .He],
    [.Pe, .Tet, .Dalet, .Tav],
    [.Kaf, .Vav, .Shin],
    [.Bet, .Kaf, .Tav, .MemFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Lamed, .He]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 29 ∧ verseTotal .Hebrew v1_253 = 2413 := ⟨rfl, rfl⟩

/-- Job 28:20 (Pym 27, 876). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Kaf, .Mem, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Alef, .Yod],
    [.Zayin, .He],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 27 ∧ verseTotal .Hebrew v1_254 = 876 := ⟨rfl, rfl⟩

/-- Job 28:21 (Pym 30, 1761). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Lamed, .Mem, .He],
    [.Mem, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Yod],
    [.Vav, .Mem, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Samekh, .Tav, .Resh, .He]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 30 ∧ verseTotal .Hebrew v1_255 = 1761 := ⟨rfl, rfl⟩

/-- Job 28:22 (Pym 29, 1769). -/
def v1_256 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Mem, .Vav, .Tav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .He]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 29 ∧ verseTotal .Hebrew v1_256 = 1769 := ⟨rfl, rfl⟩

/-- Job 28:23 (Pym 27, 1076). -/
def v1_257 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .NunFinal],
    [.Dalet, .Resh, .Kaf, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Mem, .Qof, .Vav, .Mem, .He]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 27 ∧ verseTotal .Hebrew v1_257 = 1076 := ⟨rfl, rfl⟩

/-- Job 28:24 (Pym 32, 2464). -/
def v1_258 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Lamed, .Qof, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Bet, .Yod, .Tet],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef, .He]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 32 ∧ verseTotal .Hebrew v1_258 = 2464 := ⟨rfl, rfl⟩

/-- Job 28:25 (Pym 24, 2137). -/
def v1_259 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Resh, .Vav, .Het],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .NunFinal],
    [.Bet, .Mem, .Dalet, .He]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 24 ∧ verseTotal .Hebrew v1_259 = 2137 := ⟨rfl, rfl⟩

/-- Job 28:26 (Pym 24, 1993). -/
def v1_260 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Shin, .Tav, .Vav],
    [.Lamed, .Mem, .Tet, .Resh],
    [.Het, .Qof],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Het, .Zayin, .Yod, .Zayin],
    [.Qof, .Lamed, .Vav, .Tav]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 24 ∧ verseTotal .Hebrew v1_260 = 1993 := ⟨rfl, rfl⟩

/-- Job 28:27 (Pym 23, 1027). -/
def v1_261 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Resh, .Alef, .He],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .He],
    [.He, .Kaf, .Yod, .Nun, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Het, .Qof, .Resh, .He]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 23 ∧ verseTotal .Hebrew v1_261 = 1027 := ⟨rfl, rfl⟩

/-- Job 28:28 (Pym 37, 1801). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.He, .NunFinal],
    [.Yod, .Resh, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Yod, .Alef],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Samekh, .Vav, .Resh],
    [.Mem, .Resh, .Ayin],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 37 ∧ verseTotal .Hebrew v1_262 = 1801 := ⟨rfl, rfl⟩

/-- Job 29:1 (Pym 20, 1509). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Shin, .Alef, .Tav],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 20 ∧ verseTotal .Hebrew v1_263 = 1509 := ⟨rfl, rfl⟩

/-- Job 29:2 (Pym 29, 1694). -/
def v1_264 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .Nun, .Nun, .Yod],
    [.Kaf, .Yod, .Resh, .Het, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Alef, .Lamed, .Vav, .He],
    [.Yod, .Shin, .Mem, .Resh, .Nun, .Yod]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 29 ∧ verseTotal .Hebrew v1_264 = 1694 := ⟨rfl, rfl⟩

/-- Job 29:3 (Pym 25, 1542). -/
def v1_265 : VerseOf .Hebrew := [
    [.Bet, .He, .Lamed, .Vav],
    [.Nun, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.Lamed, .Alef, .Vav, .Resh, .Vav],
    [.Alef, .Lamed, .KafFinal],
    [.Het, .Shin, .KafFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 25 ∧ verseTotal .Hebrew v1_265 = 1542 := ⟨rfl, rfl⟩

/-- Job 29:4 (Pym 32, 1586). -/
def v1_266 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Het, .Resh, .Pe, .Yod],
    [.Bet, .Samekh, .Vav, .Dalet],
    [.Alef, .Lamed, .Vav, .He],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .He, .Lamed, .Yod]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 32 ∧ verseTotal .Hebrew v1_266 = 1586 := ⟨rfl, rfl⟩

/-- Job 29:5 (Pym 22, 1340). -/
def v1_267 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Dalet, .Yod],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod],
    [.Nun, .Ayin, .Resh, .Yod]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 22 ∧ verseTotal .Hebrew v1_267 = 1340 := ⟨rfl, rfl⟩

/-- Job 29:6 (Pym 32, 1575). -/
def v1_268 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Het, .TsadiFinal],
    [.He, .Lamed, .Yod, .Kaf, .Yod],
    [.Bet, .Het, .Mem, .He],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Yod, .Tsadi, .Vav, .Qof],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Pe, .Lamed, .Gimel, .Yod],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 32 ∧ verseTotal .Hebrew v1_268 = 1575 := ⟨rfl, rfl⟩

/-- Job 29:7 (Pym 28, 2540). -/
def v1_269 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Alef, .Tav, .Yod],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Qof, .Resh, .Tav],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.Alef, .Kaf, .Yod, .NunFinal],
    [.Mem, .Vav, .Shin, .Bet, .Yod]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 28 ∧ verseTotal .Hebrew v1_269 = 2540 := ⟨rfl, rfl⟩

/-- Job 29:8 (Pym 30, 1652). -/
def v1_270 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav, .Nun, .Yod],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Shin, .Yod, .MemFinal],
    [.Qof, .Mem, .Vav],
    [.Ayin, .Mem, .Dalet, .Vav]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 30 ∧ verseTotal .Hebrew v1_270 = 1652 := ⟨rfl, rfl⟩

/-- Job 29:9 (Pym 26, 1675). -/
def v1_271 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Resh, .Vav],
    [.Bet, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .PeFinal],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 26 ∧ verseTotal .Hebrew v1_271 = 1675 := ⟨rfl, rfl⟩

/-- Job 29:10 (Pym 28, 961). -/
def v1_272 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Nun, .Gimel, .Yod, .Dalet, .Yod, .MemFinal],
    [.Nun, .Het, .Bet, .Alef, .Vav],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Lamed, .Het, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Qof, .He]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 28 ∧ verseTotal .Hebrew v1_272 = 961 := ⟨rfl, rfl⟩

/-- Job 29:11 (Pym 31, 2762). -/
def v1_273 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Zayin, .NunFinal],
    [.Shin, .Mem, .Ayin, .He],
    [.Vav, .Tav, .Alef, .Shin, .Resh, .Nun, .Yod],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Resh, .Alef, .Tav, .He],
    [.Vav, .Tav, .Ayin, .Yod, .Dalet, .Nun, .Yod]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 31 ∧ verseTotal .Hebrew v1_273 = 2762 := ⟨rfl, rfl⟩

/-- Job 29:12 (Pym 26, 1468). -/
def v1_274 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Lamed, .Tet],
    [.Ayin, .Nun, .Yod],
    [.Mem, .Shin, .Vav, .Ayin],
    [.Vav, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Zayin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 26 ∧ verseTotal .Hebrew v1_274 = 1468 := ⟨rfl, rfl⟩

/-- Job 29:13 (Pym 25, 1607). -/
def v1_275 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Tav],
    [.Alef, .Bet, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Tav, .Bet, .Alef],
    [.Vav, .Lamed, .Bet],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Resh, .Nun, .NunFinal]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 25 ∧ verseTotal .Hebrew v1_275 = 1607 := ⟨rfl, rfl⟩

/-- Job 29:14 (Pym 30, 2189). -/
def v1_276 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof],
    [.Lamed, .Bet, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Lamed, .Bet, .Shin, .Nun, .Yod],
    [.Kaf, .Mem, .Ayin, .Yod, .Lamed],
    [.Vav, .Tsadi, .Nun, .Yod, .PeFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 30 ∧ verseTotal .Hebrew v1_276 = 2189 := ⟨rfl, rfl⟩

/-- Job 29:15 (Pym 27, 1449). -/
def v1_277 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Ayin, .Vav, .Resh],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Samekh, .Het],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 27 ∧ verseTotal .Hebrew v1_277 = 1449 := ⟨rfl, rfl⟩

/-- Job 29:16 (Pym 30, 1286). -/
def v1_278 : VerseOf .Hebrew := [
    [.Alef, .Bet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Het, .Qof, .Resh, .He, .Vav]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 30 ∧ verseTotal .Hebrew v1_278 = 1286 := ⟨rfl, rfl⟩

/-- Job 29:17 (Pym 29, 2628). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Bet, .Resh, .He],
    [.Mem, .Tav, .Lamed, .Ayin, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed],
    [.Vav, .Mem, .Shin, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Lamed, .Yod, .KafFinal],
    [.Tet, .Resh, .PeFinal]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 29 ∧ verseTotal .Hebrew v1_279 = 2628 := ⟨rfl, rfl⟩

/-- Job 29:18 (Pym 26, 975). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Ayin, .MemFinal],
    [.Qof, .Nun, .Yod],
    [.Alef, .Gimel, .Vav, .Ayin],
    [.Vav, .Kaf, .Het, .Vav, .Lamed],
    [.Alef, .Resh, .Bet, .He],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 26 ∧ verseTotal .Hebrew v1_280 = 975 := ⟨rfl, rfl⟩

/-- Job 29:19 (Pym 27, 1992). -/
def v1_281 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Shin, .Yod],
    [.Pe, .Tav, .Vav, .Het],
    [.Alef, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Lamed],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Bet, .Qof, .Tsadi, .Yod, .Resh, .Yod]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 27 ∧ verseTotal .Hebrew v1_281 = 1992 := ⟨rfl, rfl⟩

/-- Job 29:20 (Pym 26, 1848). -/
def v1_282 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Het, .Dalet, .Shin],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Qof, .Shin, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Tav, .Het, .Lamed, .Yod, .PeFinal]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 26 ∧ verseTotal .Hebrew v1_282 = 1848 := ⟨rfl, rfl⟩

/-- Job 29:21 (Pym 23, 1228). -/
def v1_283 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Het, .Lamed, .Vav],
    [.Vav, .Yod, .Dalet, .Mem, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Ayin, .Tsadi, .Tav, .Yod]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 23 ∧ verseTotal .Hebrew v1_283 = 1228 := ⟨rfl, rfl⟩

/-- Job 29:22 (Pym 27, 1963). -/
def v1_284 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Tav, .Tet, .PeFinal],
    [.Mem, .Lamed, .Tav, .Yod]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 27 ∧ verseTotal .Hebrew v1_284 = 1963 := ⟨rfl, rfl⟩

/-- Job 29:23 (Pym 26, 1372). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Vav],
    [.Kaf, .Mem, .Tet, .Resh],
    [.Lamed, .Yod],
    [.Vav, .Pe, .Yod, .He, .MemFinal],
    [.Pe, .Ayin, .Resh, .Vav],
    [.Lamed, .Mem, .Lamed, .Qof, .Vav, .Shin]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 26 ∧ verseTotal .Hebrew v1_285 = 1372 := ⟨rfl, rfl⟩

/-- Job 29:24 (Pym 31, 1203). -/
def v1_286 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Het, .Qof],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Vav, .Resh],
    [.Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Yod, .Lamed, .Vav, .NunFinal]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 31 ∧ verseTotal .Hebrew v1_286 = 1203 := ⟨rfl, rfl⟩

/-- Job 29:25 (Pym 43, 2509). -/
def v1_287 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Het, .Resh],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin, .Bet],
    [.Resh, .Alef, .Shin],
    [.Vav, .Alef, .Shin, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Mem, .Lamed, .KafFinal],
    [.Bet, .Gimel, .Dalet, .Vav, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Bet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Nun, .Het, .MemFinal]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 43 ∧ verseTotal .Hebrew v1_287 = 2509 := ⟨rfl, rfl⟩

/-- Job 30:1 (Pym 53, 4219). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Het, .Qof, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Tsadi, .Ayin, .Yod, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Alef, .Samekh, .Tav, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Shin, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed, .Bet, .Yod],
    [.Tsadi, .Alef, .Nun, .Yod]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 53 ∧ verseTotal .Hebrew v1_288 = 4219 := ⟨rfl, rfl⟩

/-- Job 30:2 (Pym 25, 476). -/
def v1_289 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Het],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Lamed, .Yod],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Alef, .Bet, .Dalet],
    [.Kaf, .Lamed, .Het]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 25 ∧ verseTotal .Hebrew v1_289 = 476 := ⟨rfl, rfl⟩

/-- Job 30:3 (Pym 35, 2046). -/
def v1_290 : VerseOf .Hebrew := [
    [.Bet, .Het, .Samekh, .Resh],
    [.Vav, .Bet, .Kaf, .Pe, .NunFinal],
    [.Gimel, .Lamed, .Mem, .Vav, .Dalet],
    [.He, .Ayin, .Resh, .Qof, .Yod, .MemFinal],
    [.Tsadi, .Yod, .He],
    [.Alef, .Mem, .Shin],
    [.Shin, .Vav, .Alef, .He],
    [.Vav, .Mem, .Shin, .Alef, .He]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 35 ∧ verseTotal .Hebrew v1_290 = 2046 := ⟨rfl, rfl⟩

/-- Job 30:4 (Pym 29, 2370). -/
def v1_291 : VerseOf .Hebrew := [
    [.He, .Qof, .Tet, .Pe, .Yod, .MemFinal],
    [.Mem, .Lamed, .Vav, .Het],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .Yod, .Het],
    [.Vav, .Shin, .Resh, .Shin],
    [.Resh, .Tav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .Mem, .MemFinal]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 29 ∧ verseTotal .Hebrew v1_291 = 2370 := ⟨rfl, rfl⟩

/-- Job 30:5 (Pym 23, 1145). -/
def v1_292 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Gimel, .Vav],
    [.Yod, .Gimel, .Resh, .Shin, .Vav],
    [.Yod, .Resh, .Yod, .Ayin, .Vav],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Kaf, .Gimel, .Nun, .Bet]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 23 ∧ verseTotal .Hebrew v1_292 = 1145 := ⟨rfl, rfl⟩

/-- Job 30:6 (Pym 25, 1630). -/
def v1_293 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Resh, .Vav, .TsadiFinal],
    [.Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Het, .Resh, .Yod],
    [.Ayin, .Pe, .Resh],
    [.Vav, .Kaf, .Pe, .Yod, .MemFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 25 ∧ verseTotal .Hebrew v1_293 = 1630 := ⟨rfl, rfl⟩

/-- Job 30:7 (Pym 25, 1817). -/
def v1_294 : VerseOf .Hebrew := [
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Yod, .Het, .Yod, .MemFinal],
    [.Yod, .Nun, .He, .Qof, .Vav],
    [.Tav, .Het, .Tav],
    [.Het, .Resh, .Vav, .Lamed],
    [.Yod, .Samekh, .Pe, .Het, .Vav]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 25 ∧ verseTotal .Hebrew v1_294 = 1817 := ⟨rfl, rfl⟩

/-- Job 30:8 (Pym 26, 1094). -/
def v1_295 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Bet, .Lamed],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod],
    [.Shin, .MemFinal],
    [.Nun, .Kaf, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 26 ∧ verseTotal .Hebrew v1_295 = 1094 := ⟨rfl, rfl⟩

/-- Job 30:9 (Pym 26, 1671). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Nun, .Gimel, .Yod, .Nun, .Tav, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .He]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 26 ∧ verseTotal .Hebrew v1_296 = 1671 := ⟨rfl, rfl⟩

/-- Job 30:10 (Pym 26, 1803). -/
def v1_297 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .Bet, .Vav, .Nun, .Yod],
    [.Resh, .Het, .Qof, .Vav],
    [.Mem, .Nun, .Yod],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Het, .Shin, .Kaf, .Vav],
    [.Resh, .Qof]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 26 ∧ verseTotal .Hebrew v1_297 = 1803 := ⟨rfl, rfl⟩

/-- Job 30:11 (Pym 27, 2170). -/
def v1_298 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tav, .Resh, .Vav],
    [.Pe, .Tav, .Het],
    [.Vav, .Yod, .Ayin, .Nun, .Nun, .Yod],
    [.Vav, .Resh, .Samekh, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Het, .Vav]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 27 ∧ verseTotal .Hebrew v1_298 = 2170 := ⟨rfl, rfl⟩

/-- Job 30:12 (Pym 40, 2147). -/
def v1_299 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Pe, .Resh, .Het, .Het],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Samekh, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Alef, .Yod, .Dalet, .MemFinal]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 40 ∧ verseTotal .Hebrew v1_299 = 2147 := ⟨rfl, rfl⟩

/-- Job 30:13 (Pym 28, 2349). -/
def v1_300 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Samekh, .Vav],
    [.Nun, .Tav, .Yod, .Bet, .Tav, .Yod],
    [.Lamed, .He, .Vav, .Tav, .Yod],
    [.Yod, .Ayin, .Yod, .Lamed, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Resh],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 28 ∧ verseTotal .Hebrew v1_300 = 2349 := ⟨rfl, rfl⟩

/-- Job 30:14 (Pym 25, 2618). -/
def v1_301 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Resh, .TsadiFinal],
    [.Resh, .Het, .Bet],
    [.Yod, .Alef, .Tav, .Yod, .Vav],
    [.Tav, .Het, .Tav],
    [.Shin, .Alef, .He],
    [.He, .Tav, .Gimel, .Lamed, .Gimel, .Lamed, .Vav]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 25 ∧ verseTotal .Hebrew v1_301 = 2618 := ⟨rfl, rfl⟩

/-- Job 30:15 (Pym 38, 3212). -/
def v1_302 : VerseOf .Hebrew := [
    [.He, .He, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Lamed, .He, .Vav, .Tav],
    [.Tav, .Resh, .Dalet, .PeFinal],
    [.Kaf, .Resh, .Vav, .Het],
    [.Nun, .Dalet, .Bet, .Tav, .Yod],
    [.Vav, .Kaf, .Ayin, .Bet],
    [.Ayin, .Bet, .Resh, .He],
    [.Yod, .Shin, .Ayin, .Tav, .Yod]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 38 ∧ verseTotal .Hebrew v1_302 = 3212 := ⟨rfl, rfl⟩

/-- Job 30:16 (Pym 29, 2513). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Ayin, .Lamed, .Yod],
    [.Tav, .Shin, .Tav, .Pe, .KafFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Alef, .Het, .Zayin, .Vav, .Nun, .Yod],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Nun, .Yod]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 29 ∧ verseTotal .Hebrew v1_303 = 2513 := ⟨rfl, rfl⟩

/-- Job 30:17 (Pym 28, 1590). -/
def v1_304 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Nun, .Qof, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Ayin, .Resh, .Qof, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Kaf, .Bet, .Vav, .NunFinal]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 28 ∧ verseTotal .Hebrew v1_304 = 1590 := ⟨rfl, rfl⟩

/-- Job 30:18 (Pym 29, 2646). -/
def v1_305 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet],
    [.Kaf, .Het],
    [.Yod, .Tav, .Het, .Pe, .Shin],
    [.Lamed, .Bet, .Vav, .Shin, .Yod],
    [.Kaf, .Pe, .Yod],
    [.Kaf, .Tav, .Nun, .Tav, .Yod],
    [.Yod, .Alef, .Zayin, .Resh, .Nun, .Yod]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 29 ∧ verseTotal .Hebrew v1_305 = 2646 := ⟨rfl, rfl⟩

/-- Job 30:19 (Pym 22, 1977). -/
def v1_306 : VerseOf .Hebrew := [
    [.He, .Resh, .Nun, .Yod],
    [.Lamed, .Het, .Mem, .Resh],
    [.Vav, .Alef, .Tav, .Mem, .Shin, .Lamed],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Vav, .Alef, .Pe, .Resh]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 22 ∧ verseTotal .Hebrew v1_306 = 1977 := ⟨rfl, rfl⟩

/-- Job 30:20 (Pym 29, 2499). -/
def v1_307 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Vav, .Ayin],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .Nun, .Yod],
    [.Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Vav, .Tav, .Tav, .Bet, .Nun, .NunFinal],
    [.Bet, .Yod]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 29 ∧ verseTotal .Hebrew v1_307 = 2499 := ⟨rfl, rfl⟩

/-- Job 30:21 (Pym 24, 1848). -/
def v1_308 : VerseOf .Hebrew := [
    [.Tav, .He, .Pe, .KafFinal],
    [.Lamed, .Alef, .Kaf, .Zayin, .Resh],
    [.Lamed, .Yod],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Tav, .Shin, .Tet, .Mem, .Nun, .Yod]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 24 ∧ verseTotal .Hebrew v1_308 = 1848 := ⟨rfl, rfl⟩

/-- Job 30:22 (Pym 28, 2921). -/
def v1_309 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Resh, .Vav, .Het],
    [.Tav, .Resh, .Kaf, .Yod, .Bet, .Nun, .Yod],
    [.Vav, .Tav, .Mem, .Gimel, .Gimel, .Nun, .Yod],
    [.Tav, .Shin, .Vav, .He]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 28 ∧ verseTotal .Hebrew v1_309 = 2921 := ⟨rfl, rfl⟩

/-- Job 30:23 (Pym 29, 2378). -/
def v1_310 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Tav],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Yod]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 29 ∧ verseTotal .Hebrew v1_310 = 2378 := ⟨rfl, rfl⟩

/-- Job 30:24 (Pym 26, 1100). -/
def v1_311 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Bet, .Ayin, .Yod],
    [.Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet],
    [.Alef, .MemFinal],
    [.Bet, .Pe, .Yod, .Dalet, .Vav],
    [.Lamed, .He, .NunFinal],
    [.Shin, .Vav, .Ayin]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 26 ∧ verseTotal .Hebrew v1_311 = 1100 := ⟨rfl, rfl⟩

/-- Job 30:25 (Pym 30, 1662). -/
def v1_312 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Kaf, .Yod, .Tav, .Yod],
    [.Lamed, .Qof, .Shin, .He],
    [.Yod, .Vav, .MemFinal],
    [.Ayin, .Gimel, .Mem, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 30 ∧ verseTotal .Hebrew v1_312 = 1662 := ⟨rfl, rfl⟩

/-- Job 30:26 (Pym 33, 1289). -/
def v1_313 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Qof, .Vav, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.Resh, .Ayin],
    [.Vav, .Alef, .Yod, .Het, .Lamed, .He],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Pe, .Lamed]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 33 ∧ verseTotal .Hebrew v1_313 = 1289 := ⟨rfl, rfl⟩

/-- Job 30:27 (Pym 24, 1215). -/
def v1_314 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Yod],
    [.Resh, .Tav, .Het, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Mem, .Vav],
    [.Qof, .Dalet, .Mem, .Nun, .Yod],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Nun, .Yod]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 24 ∧ verseTotal .Hebrew v1_314 = 1215 := ⟨rfl, rfl⟩

/-- Job 30:28 (Pym 26, 1919). -/
def v1_315 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Resh],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Bet, .Lamed, .Alef],
    [.Het, .Mem, .He],
    [.Qof, .Mem, .Tav, .Yod],
    [.Bet, .Qof, .He, .Lamed],
    [.Alef, .Shin, .Vav, .Ayin]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 26 ∧ verseTotal .Hebrew v1_315 = 1919 := ⟨rfl, rfl⟩

/-- Job 30:29 (Pym 24, 1873). -/
def v1_316 : VerseOf .Hebrew := [
    [.Alef, .Het],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Resh, .Ayin],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 24 ∧ verseTotal .Hebrew v1_316 = 1873 := ⟨rfl, rfl⟩

/-- Job 30:30 (Pym 25, 1683). -/
def v1_317 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .Yod],
    [.Shin, .Het, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Ayin, .Tsadi, .Mem, .Yod],
    [.Het, .Resh, .He],
    [.Mem, .Nun, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 25 ∧ verseTotal .Hebrew v1_317 = 1683 := ⟨rfl, rfl⟩

/-- Job 30:31 (Pym 25, 703). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Alef, .Bet, .Lamed],
    [.Kaf, .Nun, .Resh, .Yod],
    [.Vav, .Ayin, .Gimel, .Bet, .Yod],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Bet, .Kaf, .Yod, .MemFinal]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 25 ∧ verseTotal .Hebrew v1_318 = 703 := ⟨rfl, rfl⟩

/-- Job 31:1 (Pym 29, 2515). -/
def v1_319 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Yod, .Tav],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Mem, .He],
    [.Alef, .Tav, .Bet, .Vav, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Tav, .Vav, .Lamed, .He]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 29 ∧ verseTotal .Hebrew v1_319 = 2515 := ⟨rfl, rfl⟩

/-- Job 31:2 (Pym 28, 1589). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Het, .Lamed, .Qof],
    [.Alef, .Lamed, .Vav, .He],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Nun, .Het, .Lamed, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Mem, .Mem, .Resh, .Mem, .Yod, .MemFinal]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 28 ∧ verseTotal .Hebrew v1_320 = 1589 := ⟨rfl, rfl⟩

/-- Job 31:3 (Pym 22, 740). -/
def v1_321 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Yod, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed],
    [.Vav, .Nun, .Kaf, .Resh],
    [.Lamed, .Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 22 ∧ verseTotal .Hebrew v1_321 = 740 := ⟨rfl, rfl⟩

/-- Job 31:4 (Pym 26, 1084). -/
def v1_322 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Vav, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Ayin, .Dalet, .Yod],
    [.Yod, .Samekh, .Pe, .Vav, .Resh]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 26 ∧ verseTotal .Hebrew v1_322 = 1084 := ⟨rfl, rfl⟩

/-- Job 31:5 (Pym 26, 2265). -/
def v1_323 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Shin, .Vav, .Alef],
    [.Vav, .Tav, .Het, .Shin],
    [.Ayin, .Lamed],
    [.Mem, .Resh, .Mem, .He],
    [.Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 26 ∧ verseTotal .Hebrew v1_323 = 2265 := ⟨rfl, rfl⟩

/-- Job 31:6 (Pym 27, 1786). -/
def v1_324 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Qof, .Lamed, .Nun, .Yod],
    [.Bet, .Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Lamed, .Vav, .He],
    [.Tav, .Mem, .Tav, .Yod]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 27 ∧ verseTotal .Hebrew v1_324 = 1786 := ⟨rfl, rfl⟩

/-- Job 31:7 (Pym 42, 2058). -/
def v1_325 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Tet, .He],
    [.Alef, .Shin, .Resh, .Yod],
    [.Mem, .Nun, .Yod],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Bet, .Kaf, .Pe, .Yod],
    [.Dalet, .Bet, .Qof],
    [.Mem, .Alef, .Vav, .MemFinal]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 42 ∧ verseTotal .Hebrew v1_325 = 2058 := ⟨rfl, rfl⟩

/-- Job 31:8 (Pym 24, 1573). -/
def v1_326 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Shin, .Vav]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 24 ∧ verseTotal .Hebrew v1_326 = 1573 := ⟨rfl, rfl⟩

/-- Job 31:9 (Pym 28, 2511). -/
def v1_327 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Nun, .Pe, .Tav, .He],
    [.Lamed, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Tav, .Het],
    [.Resh, .Ayin, .Yod],
    [.Alef, .Resh, .Bet, .Tav, .Yod]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 28 ∧ verseTotal .Hebrew v1_327 = 2511 := ⟨rfl, rfl⟩

/-- Job 31:10 (Pym 28, 2163). -/
def v1_328 : VerseOf .Hebrew := [
    [.Tav, .Tet, .Het, .NunFinal],
    [.Lamed, .Alef, .Het, .Resh],
    [.Alef, .Shin, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed, .Yod, .He],
    [.Yod, .Kaf, .Resh, .Ayin, .Vav, .NunFinal],
    [.Alef, .Het, .Resh, .Yod, .NunFinal]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 28 ∧ verseTotal .Hebrew v1_328 = 2163 := ⟨rfl, rfl⟩

/-- Job 31:11 (Pym 21, 442). -/
def v1_329 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Zayin, .Mem, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Ayin, .Vav, .NunFinal],
    [.Pe, .Lamed, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 21 ∧ verseTotal .Hebrew v1_329 = 442 := ⟨rfl, rfl⟩

/-- Job 31:12 (Pym 32, 3012). -/
def v1_330 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.He, .Yod, .Alef],
    [.Ayin, .Dalet],
    [.Alef, .Bet, .Dalet, .Vav, .NunFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .Yod],
    [.Tav, .Shin, .Resh, .Shin]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 32 ∧ verseTotal .Hebrew v1_330 = 3012 := ⟨rfl, rfl⟩

/-- Job 31:13 (Pym 27, 1483). -/
def v1_331 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Alef, .Samekh],
    [.Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Alef, .Mem, .Tav, .Yod],
    [.Bet, .Resh, .Bet, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 27 ∧ verseTotal .Hebrew v1_331 = 1483 := ⟨rfl, rfl⟩

/-- Job 31:14 (Pym 30, 1288). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Mem, .He],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 30 ∧ verseTotal .Hebrew v1_332 = 1288 := ⟨rfl, rfl⟩

/-- Job 31:15 (Pym 28, 1315). -/
def v1_333 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Bet, .Bet, .Tet, .NunFinal],
    [.Ayin, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Yod, .Kaf, .Nun, .Nun, .Vav],
    [.Bet, .Resh, .Het, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 28 ∧ verseTotal .Hebrew v1_333 = 1315 := ⟨rfl, rfl⟩

/-- Job 31:16 (Pym 28, 832). -/
def v1_334 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Nun, .Ayin],
    [.Mem, .Het, .Pe, .TsadiFinal],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Kaf, .Lamed, .He]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 28 ∧ verseTotal .Hebrew v1_334 = 832 := ⟨rfl, rfl⟩

/-- Job 31:17 (Pym 25, 1272). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Pe, .Tav, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 25 ∧ verseTotal .Hebrew v1_335 = 1272 := ⟨rfl, rfl⟩

/-- Job 31:18 (Pym 29, 798). -/
def v1_336 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod],
    [.Gimel, .Dalet, .Lamed, .Nun, .Yod],
    [.Kaf, .Alef, .Bet],
    [.Vav, .Mem, .Bet, .Tet, .NunFinal],
    [.Alef, .Mem, .Yod],
    [.Alef, .Nun, .Het, .Nun, .He]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 29 ∧ verseTotal .Hebrew v1_336 = 798 := ⟨rfl, rfl⟩

/-- Job 31:19 (Pym 32, 1333). -/
def v1_337 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Resh, .Alef, .He],
    [.Alef, .Vav, .Bet, .Dalet],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Samekh, .Vav, .Tav],
    [.Lamed, .Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 32 ∧ verseTotal .Hebrew v1_337 = 1333 := ⟨rfl, rfl⟩

/-- Job 31:20 (Pym 27, 1380). -/
def v1_338 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Resh, .Kaf, .Vav, .Nun, .Yod],
    [.Het, .Lamed, .Tsadi, .Vav],
    [.Vav, .Mem, .Gimel, .Zayin],
    [.Kaf, .Bet, .Shin, .Yod],
    [.Yod, .Tav, .Het, .Mem, .MemFinal]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 27 ∧ verseTotal .Hebrew v1_338 = 1380 := ⟨rfl, rfl⟩

/-- Job 31:21 (Pym 33, 2678). -/
def v1_339 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.He, .Nun, .Yod, .Pe, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Alef, .He],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 33 ∧ verseTotal .Hebrew v1_339 = 2678 := ⟨rfl, rfl⟩

/-- Job 31:22 (Pym 27, 2822). -/
def v1_340 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Pe, .Yod],
    [.Mem, .Shin, .Kaf, .Mem, .He],
    [.Tav, .Pe, .Vav, .Lamed],
    [.Vav, .Alef, .Zayin, .Resh, .Ayin, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.Tav, .Shin, .Bet, .Resh]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 27 ∧ verseTotal .Hebrew v1_340 = 2822 := ⟨rfl, rfl⟩

/-- Job 31:23 (Pym 25, 1050). -/
def v1_341 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Het, .Dalet],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Vav, .Mem, .Shin, .Alef, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 25 ∧ verseTotal .Hebrew v1_341 = 1050 := ⟨rfl, rfl⟩

/-- Job 31:24 (Pym 28, 2141). -/
def v1_342 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Tav, .Yod],
    [.Zayin, .He, .Bet],
    [.Kaf, .Samekh, .Lamed, .Yod],
    [.Vav, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Mem, .Bet, .Tet, .Het, .Yod]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 28 ∧ verseTotal .Hebrew v1_342 = 2141 := ⟨rfl, rfl⟩

/-- Job 31:25 (Pym 28, 1108). -/
def v1_343 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Shin, .Mem, .Het],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.Het, .Yod, .Lamed, .Yod],
    [.Vav, .Kaf, .Yod],
    [.Kaf, .Bet, .Yod, .Resh],
    [.Mem, .Tsadi, .Alef, .He],
    [.Yod, .Dalet, .Yod]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 28 ∧ verseTotal .Hebrew v1_343 = 1108 := ⟨rfl, rfl⟩

/-- Job 31:26 (Pym 24, 1119). -/
def v1_344 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Resh, .Alef, .He],
    [.Alef, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Yod, .He, .Lamed],
    [.Vav, .Yod, .Resh, .Het],
    [.Yod, .Qof, .Resh],
    [.He, .Lamed, .KafFinal]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 24 ∧ verseTotal .Hebrew v1_344 = 1119 := ⟨rfl, rfl⟩

/-- Job 31:27 (Pym 21, 2150). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Tav, .Shin, .Qof],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Pe, .Yod]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 21 ∧ verseTotal .Hebrew v1_345 = 2150 := ⟨rfl, rfl⟩

/-- Job 31:28 (Pym 27, 1350). -/
def v1_346 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Vav, .NunFinal],
    [.Pe, .Lamed, .Yod, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Kaf, .Het, .Shin, .Tav, .Yod],
    [.Lamed, .Alef, .Lamed],
    [.Mem, .Mem, .Ayin, .Lamed]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 27 ∧ verseTotal .Hebrew v1_346 = 1350 := ⟨rfl, rfl⟩

/-- Job 31:29 (Pym 31, 2615). -/
def v1_347 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Shin, .Mem, .Het],
    [.Bet, .Pe, .Yod, .Dalet],
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Vav, .He, .Tav, .Ayin, .Resh, .Resh, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Resh, .Ayin]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 31 ∧ verseTotal .Hebrew v1_347 = 2615 := ⟨rfl, rfl⟩

/-- Job 31:30 (Pym 26, 1818). -/
def v1_348 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Het, .Tet, .Alef],
    [.Het, .Kaf, .Yod],
    [.Lamed, .Shin, .Alef, .Lamed],
    [.Bet, .Alef, .Lamed, .He],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 26 ∧ verseTotal .Hebrew v1_348 = 1818 := ⟨rfl, rfl⟩

/-- Job 31:31 (Pym 31, 2326). -/
def v1_349 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.Mem, .Tav, .Yod],
    [.Alef, .He, .Lamed, .Yod],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Bet, .Shin, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Bet, .Ayin]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 31 ∧ verseTotal .Hebrew v1_349 = 2326 := ⟨rfl, rfl⟩

/-- Job 31:32 (Pym 24, 1612). -/
def v1_350 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Gimel, .Resh],
    [.Dalet, .Lamed, .Tav, .Yod],
    [.Lamed, .Alef, .Resh, .Het],
    [.Alef, .Pe, .Tav, .Het]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 24 ∧ verseTotal .Hebrew v1_350 = 1612 := ⟨rfl, rfl⟩

/-- Job 31:33 (Pym 28, 1359). -/
def v1_351 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Samekh, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Dalet, .MemFinal],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Lamed, .Tet, .Mem, .Vav, .NunFinal],
    [.Bet, .Het, .Bet, .Yod],
    [.Ayin, .Vav, .Nun, .Yod]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 28 ∧ verseTotal .Hebrew v1_351 = 1359 := ⟨rfl, rfl⟩

/-- Job 31:34 (Pym 41, 2700). -/
def v1_352 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Resh, .Vav, .TsadiFinal],
    [.He, .Mem, .Vav, .NunFinal],
    [.Resh, .Bet, .He],
    [.Vav, .Bet, .Vav, .Zayin],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Yod, .Het, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Tsadi, .Alef],
    [.Pe, .Tav, .Het]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 41 ∧ verseTotal .Hebrew v1_352 = 2700 := ⟨rfl, rfl⟩

/-- Job 31:35 (Pym 39, 3276). -/
def v1_353 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.He, .NunFinal],
    [.Tav, .Vav, .Yod],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Ayin, .Nun, .Nun, .Yod],
    [.Vav, .Samekh, .Pe, .Resh],
    [.Kaf, .Tav, .Bet],
    [.Alef, .Yod, .Shin],
    [.Resh, .Yod, .Bet, .Yod]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 39 ∧ verseTotal .Hebrew v1_353 = 3276 := ⟨rfl, rfl⟩

/-- Job 31:36 (Pym 28, 1806). -/
def v1_354 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .Yod],
    [.Alef, .Shin, .Alef, .Nun, .Vav],
    [.Alef, .Ayin, .Nun, .Dalet, .Nun, .Vav],
    [.Ayin, .Tet, .Resh, .Vav, .Tav],
    [.Lamed, .Yod]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 28 ∧ verseTotal .Hebrew v1_354 = 1806 := ⟨rfl, rfl⟩

/-- Job 31:37 (Pym 27, 1120). -/
def v1_355 : VerseOf .Hebrew := [
    [.Mem, .Samekh, .Pe, .Resh],
    [.Tsadi, .Ayin, .Dalet, .Yod],
    [.Alef, .Gimel, .Yod, .Dalet, .Nun, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Alef, .Qof, .Resh, .Bet, .Nun, .Vav]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 27 ∧ verseTotal .Hebrew v1_355 = 1120 := ⟨rfl, rfl⟩

/-- Job 31:38 (Pym 29, 1794). -/
def v1_356 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .Yod],
    [.Tav, .Zayin, .Ayin, .Qof],
    [.Vav, .Yod, .Het, .Dalet],
    [.Tav, .Lamed, .Mem, .Yod, .He],
    [.Yod, .Bet, .Kaf, .Yod, .Vav, .NunFinal]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 29 ∧ verseTotal .Hebrew v1_356 = 1794 := ⟨rfl, rfl⟩

/-- Job 31:39 (Pym 30, 1793). -/
def v1_357 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Het, .He],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Bet, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Pe, .Shin],
    [.Bet, .Ayin, .Lamed, .Yod, .He],
    [.He, .Pe, .Het, .Tav, .Yod]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 30 ∧ verseTotal .Hebrew v1_357 = 1793 := ⟨rfl, rfl⟩

/-- Job 31:40 (Pym 35, 3331). -/
def v1_358 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Het, .Tet, .He],
    [.Yod, .Tsadi, .Alef],
    [.Het, .Vav, .Het],
    [.Vav, .Tav, .Het, .Tav],
    [.Shin, .Ayin, .Resh, .He],
    [.Bet, .Alef, .Shin, .He],
    [.Tav, .Mem, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Yod, .Vav, .Bet]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 35 ∧ verseTotal .Hebrew v1_358 = 3331 := ⟨rfl, rfl⟩

/-- Job 32:1 (Pym 46, 3581). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Ayin, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 46 ∧ verseTotal .Hebrew v1_359 = 3581 := ⟨rfl, rfl⟩

/-- Job 32:2 (Pym 59, 2984). -/
def v1_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Alef, .Lamed],
    [.He, .Bet, .Vav, .Zayin, .Yod],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Resh, .MemFinal],
    [.Bet, .Alef, .Yod, .Vav, .Bet],
    [.Het, .Resh, .He],
    [.Alef, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Vav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 59 ∧ verseTotal .Hebrew v1_360 = 2984 := ⟨rfl, rfl⟩

/-- Job 32:3 (Pym 44, 3580). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Lamed, .Shin, .Tav],
    [.Resh, .Ayin, .Yod, .Vav],
    [.Het, .Resh, .He],
    [.Alef, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Ayin, .Nun, .He],
    [.Vav, .Yod, .Resh, .Shin, .Yod, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 44 ∧ verseTotal .Hebrew v1_361 = 3580 := ⟨rfl, rfl⟩

/-- Job 32:4 (Pym 40, 1322). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .He, .Vav],
    [.Het, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 40 ∧ verseTotal .Hebrew v1_362 = 1322 := ⟨rfl, rfl⟩

/-- Job 32:5 (Pym 39, 2365). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Ayin, .Nun, .He],
    [.Bet, .Pe, .Yod],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .Vav]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 39 ∧ verseTotal .Hebrew v1_363 = 2365 := ⟨rfl, rfl⟩

/-- Job 32:6 (Pym 74, 4301). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Alef, .Lamed],
    [.He, .Bet, .Vav, .Zayin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Ayin, .Yod, .Resh],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Yod, .Shin, .Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Zayin, .Het, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Yod, .Resh, .Alef],
    [.Mem, .Het, .Vav, .Tav],
    [.Dalet, .Ayin, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 74 ∧ verseTotal .Hebrew v1_364 = 4301 := ⟨rfl, rfl⟩

/-- Job 32:7 (Pym 30, 1754). -/
def v1_365 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Vav, .Resh, .Bet],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Dalet, .Yod, .Ayin, .Vav],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 30 ∧ verseTotal .Hebrew v1_365 = 1754 := ⟨rfl, rfl⟩

/-- Job 32:8 (Pym 27, 2272). -/
def v1_366 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .NunFinal],
    [.Resh, .Vav, .Het],
    [.He, .Yod, .Alef],
    [.Bet, .Alef, .Nun, .Vav, .Shin],
    [.Vav, .Nun, .Shin, .Mem, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Tav, .Bet, .Yod, .Nun, .MemFinal]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 27 ∧ verseTotal .Hebrew v1_366 = 2272 := ⟨rfl, rfl⟩

/-- Job 32:9 (Pym 26, 1087). -/
def v1_367 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Het, .Kaf, .Mem, .Vav],
    [.Vav, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 26 ∧ verseTotal .Hebrew v1_367 = 1087 := ⟨rfl, rfl⟩

/-- Job 32:10 (Pym 26, 1452). -/
def v1_368 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Shin, .Mem, .Ayin, .He],
    [.Lamed, .Yod],
    [.Alef, .Het, .Vav, .He],
    [.Dalet, .Ayin, .Yod],
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 26 ∧ verseTotal .Hebrew v1_368 = 1452 := ⟨rfl, rfl⟩

/-- Job 32:11 (Pym 41, 2858). -/
def v1_369 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.He, .Vav, .Het, .Lamed, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Zayin, .Yod, .NunFinal],
    [.Ayin, .Dalet],
    [.Tav, .Bet, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Tav, .Het, .Qof, .Resh, .Vav, .NunFinal],
    [.Mem, .Lamed, .Yod, .NunFinal]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 41 ∧ verseTotal .Hebrew v1_369 = 2858 := ⟨rfl, rfl⟩

/-- Job 32:12 (Pym 41, 1407). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Bet, .Vav, .Nun, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Vav, .Bet],
    [.Mem, .Vav, .Kaf, .Yod, .Het],
    [.Ayin, .Vav, .Nun, .He],
    [.Alef, .Mem, .Resh, .Yod, .Vav],
    [.Mem, .Kaf, .MemFinal]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 41 ∧ verseTotal .Hebrew v1_370 = 1407 := ⟨rfl, rfl⟩

/-- Job 32:13 (Pym 28, 1560). -/
def v1_371 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Het, .Kaf, .Mem, .He],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Pe, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 28 ∧ verseTotal .Hebrew v1_371 = 1560 := ⟨rfl, rfl⟩

/-- Job 32:14 (Pym 29, 1217). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Resh, .KafFinal],
    [.Alef, .Lamed, .Yod],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Vav, .Bet, .Alef, .Mem, .Resh, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 29 ∧ verseTotal .Hebrew v1_372 = 1217 := ⟨rfl, rfl⟩

/-- Job 32:15 (Pym 24, 1447). -/
def v1_373 : VerseOf .Hebrew := [
    [.Het, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .Tav, .Yod, .Qof, .Vav],
    [.Mem, .He, .MemFinal],
    [.Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 24 ∧ verseTotal .Hebrew v1_373 = 1447 := ⟨rfl, rfl⟩

/-- Job 32:16 (Pym 30, 1135). -/
def v1_374 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Het, .Lamed, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 30 ∧ verseTotal .Hebrew v1_374 = 1135 := ⟨rfl, rfl⟩

/-- Job 32:17 (Pym 25, 662). -/
def v1_375 : VerseOf .Hebrew := [
    [.Alef, .Ayin, .Nun, .He],
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Het, .Lamed, .Qof, .Yod],
    [.Alef, .Het, .Vav, .He],
    [.Dalet, .Ayin, .Yod],
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 25 ∧ verseTotal .Hebrew v1_375 = 662 := ⟨rfl, rfl⟩

/-- Job 32:18 (Pym 24, 1580). -/
def v1_376 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Tav, .Yod],
    [.Mem, .Lamed, .Yod, .MemFinal],
    [.He, .Tsadi, .Yod, .Qof, .Tav, .Nun, .Yod],
    [.Resh, .Vav, .Het],
    [.Bet, .Tet, .Nun, .Yod]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 24 ∧ verseTotal .Hebrew v1_376 = 1580 := ⟨rfl, rfl⟩

/-- Job 32:19 (Pym 31, 1723). -/
def v1_377 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Bet, .Tet, .Nun, .Yod],
    [.Kaf, .Yod, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.Kaf, .Alef, .Bet, .Vav, .Tav],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Yod, .Bet, .Qof, .Ayin]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 31 ∧ verseTotal .Hebrew v1_377 = 1723 := ⟨rfl, rfl⟩

/-- Job 32:20 (Pym 25, 1893). -/
def v1_378 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Yod, .Resh, .Vav, .Het],
    [.Lamed, .Yod],
    [.Alef, .Pe, .Tav, .Het],
    [.Shin, .Pe, .Tav, .Yod],
    [.Vav, .Alef, .Ayin, .Nun, .He]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 25 ∧ verseTotal .Hebrew v1_378 = 1893 := ⟨rfl, rfl⟩

/-- Job 32:21 (Pym 25, 1024). -/
def v1_379 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Alef, .Shin, .Alef],
    [.Pe, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Nun, .He]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 25 ∧ verseTotal .Hebrew v1_379 = 1024 := ⟨rfl, rfl⟩

/-- Job 32:22 (Pym 26, 1571). -/
def v1_380 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Kaf, .Nun, .He],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Yod, .Shin, .Alef, .Nun, .Yod],
    [.Ayin, .Shin, .Nun, .Yod]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 26 ∧ verseTotal .Hebrew v1_380 = 1571 := ⟨rfl, rfl⟩

/-- Job 33:1 (Pym 30, 993). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Alef, .Yod, .Vav, .Bet],
    [.Mem, .Lamed, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 30 ∧ verseTotal .Hebrew v1_381 = 993 := ⟨rfl, rfl⟩

/-- Job 33:2 (Pym 25, 1746). -/
def v1_382 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Pe, .Tav, .Het, .Tav, .Yod],
    [.Pe, .Yod],
    [.Dalet, .Bet, .Resh, .He],
    [.Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Bet, .Het, .Kaf, .Yod]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 25 ∧ verseTotal .Hebrew v1_382 = 1746 := ⟨rfl, rfl⟩

/-- Job 33:3 (Pym 26, 2587). -/
def v1_383 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Resh],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Mem, .Resh, .Yod],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Shin, .Pe, .Tav, .Yod],
    [.Bet, .Resh, .Vav, .Resh],
    [.Mem, .Lamed, .Lamed, .Vav]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 26 ∧ verseTotal .Hebrew v1_383 = 2587 := ⟨rfl, rfl⟩

/-- Job 33:4 (Pym 23, 2663). -/
def v1_384 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .Tav, .Nun, .Yod],
    [.Vav, .Nun, .Shin, .Mem, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Tav, .Het, .Yod, .Nun, .Yod]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 23 ∧ verseTotal .Hebrew v1_384 = 2663 := ⟨rfl, rfl⟩

/-- Job 33:5 (Pym 26, 1851). -/
def v1_385 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.He, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Ayin, .Resh, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Tav, .Yod, .Tsadi, .Bet, .He]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 26 ∧ verseTotal .Hebrew v1_385 = 1851 := ⟨rfl, rfl⟩

/-- Job 33:6 (Pym 26, 1499). -/
def v1_386 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Pe, .Yod, .KafFinal],
    [.Lamed, .Alef, .Lamed],
    [.Mem, .Het, .Mem, .Resh],
    [.Qof, .Resh, .Tsadi, .Tav, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 26 ∧ verseTotal .Hebrew v1_386 = 1499 := ⟨rfl, rfl⟩

/-- Job 33:7 (Pym 29, 1748). -/
def v1_387 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Mem, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Ayin, .Tav, .KafFinal],
    [.Vav, .Alef, .Kaf, .Pe, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Bet, .Dalet]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 29 ∧ verseTotal .Hebrew v1_387 = 1748 := ⟨rfl, rfl⟩

/-- Job 33:8 (Pym 23, 1415). -/
def v1_388 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Alef, .Shin, .Mem, .Ayin]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 23 ∧ verseTotal .Hebrew v1_388 = 1415 := ⟨rfl, rfl⟩

/-- Job 33:9 (Pym 25, 952). -/
def v1_389 : VerseOf .Hebrew := [
    [.Zayin, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Bet, .Lamed, .Yod],
    [.Pe, .Shin, .Ayin],
    [.Het, .PeFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Vav, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 25 ∧ verseTotal .Hebrew v1_389 = 952 := ⟨rfl, rfl⟩

/-- Job 33:10 (Pym 28, 1634). -/
def v1_390 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Tav, .Nun, .Vav, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Yod, .Het, .Shin, .Bet, .Nun, .Yod],
    [.Lamed, .Alef, .Vav, .Yod, .Bet],
    [.Lamed, .Vav]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 28 ∧ verseTotal .Hebrew v1_390 = 1634 := ⟨rfl, rfl⟩

/-- Job 33:11 (Pym 21, 1878). -/
def v1_391 : VerseOf .Hebrew := [
    [.Yod, .Shin, .MemFinal],
    [.Bet, .Samekh, .Dalet],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Yod, .Shin, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Het, .Tav, .Yod]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 21 ∧ verseTotal .Hebrew v1_391 = 1878 := ⟨rfl, rfl⟩

/-- Job 33:12 (Pym 30, 1915). -/
def v1_392 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.Alef, .Ayin, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Bet, .He],
    [.Alef, .Lamed, .Vav, .He],
    [.Mem, .Alef, .Nun, .Vav, .Shin]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 30 ∧ verseTotal .Hebrew v1_392 = 1915 := ⟨rfl, rfl⟩

/-- Job 33:13 (Pym 28, 1253). -/
def v1_393 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Resh, .Yod, .Bet, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 28 ∧ verseTotal .Hebrew v1_393 = 1253 := ⟨rfl, rfl⟩

/-- Job 33:14 (Pym 26, 2048). -/
def v1_394 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef, .Het, .Tav],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Vav, .Bet, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Resh, .Nun, .He]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 26 ∧ verseTotal .Hebrew v1_394 = 2048 := ⟨rfl, rfl⟩

/-- Job 33:15 (Pym 44, 2930). -/
def v1_395 : VerseOf .Hebrew := [
    [.Bet, .Het, .Lamed, .Vav, .MemFinal],
    [.Het, .Zayin, .Yod, .Vav, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Bet, .Nun, .Pe, .Lamed],
    [.Tav, .Resh, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Tav, .Nun, .Vav, .Mem, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Shin, .Kaf, .Bet]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 44 ∧ verseTotal .Hebrew v1_395 = 2930 := ⟨rfl, rfl⟩

/-- Job 33:16 (Pym 24, 1321). -/
def v1_396 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Gimel, .Lamed, .He],
    [.Alef, .Zayin, .NunFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Samekh, .Resh, .MemFinal],
    [.Yod, .Het, .Tav, .MemFinal]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 24 ∧ verseTotal .Hebrew v1_396 = 1321 := ⟨rfl, rfl⟩

/-- Job 33:17 (Pym 24, 1125). -/
def v1_397 : VerseOf .Hebrew := [
    [.Lamed, .He, .Samekh, .Yod, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Vav, .Gimel, .Vav, .He],
    [.Mem, .Gimel, .Bet, .Resh],
    [.Yod, .Kaf, .Samekh, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 24 ∧ verseTotal .Hebrew v1_397 = 1125 := ⟨rfl, rfl⟩

/-- Job 33:18 (Pym 27, 2664). -/
def v1_398 : VerseOf .Hebrew := [
    [.Yod, .Het, .Shin, .KafFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Nun, .Yod],
    [.Shin, .Het, .Tav],
    [.Vav, .Het, .Yod, .Tav, .Vav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Bet, .Shin, .Lamed, .Het]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 27 ∧ verseTotal .Hebrew v1_398 = 2664 := ⟨rfl, rfl⟩

/-- Job 33:19 (Pym 30, 1469). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Kaf, .Het],
    [.Bet, .Mem, .Kaf, .Alef, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Resh, .Yod, .Bet],
    [.Ayin, .Tsadi, .Mem, .Yod, .Vav],
    [.Alef, .Tav, .NunFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 30 ∧ verseTotal .Hebrew v1_399 = 1469 := ⟨rfl, rfl⟩
