/-!
# The Tapestry — Tanakh 12-Isa, part 1 of 4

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


/-- Isaiah 1:1 (Pym 68, 2812). -/
def v0_0 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Alef, .Het, .Zayin],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 68 ∧ verseTotal .Hebrew v0_0 = 2812 := ⟨rfl, rfl⟩

/-- Isaiah 1:2 (Pym 52, 3218). -/
def v0_1 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Zayin, .Yod, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Vav, .Resh, .Vav, .Mem, .Mem, .Tav, .Yod],
    [.Vav, .He, .MemFinal],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Bet, .Yod]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 52 ∧ verseTotal .Hebrew v0_1 = 3218 := ⟨rfl, rfl⟩

/-- Isaiah 1:3 (Pym 45, 2518). -/
def v0_2 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin],
    [.Shin, .Vav, .Resh],
    [.Qof, .Nun, .He, .Vav],
    [.Vav, .Het, .Mem, .Vav, .Resh],
    [.Alef, .Bet, .Vav, .Samekh],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.He, .Tav, .Bet, .Vav, .Nun, .NunFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 45 ∧ verseTotal .Hebrew v0_2 = 2518 := ⟨rfl, rfl⟩

/-- Isaiah 1:4 (Pym 69, 4356). -/
def v0_3 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Het, .Tet, .Alef],
    [.Ayin, .MemFinal],
    [.Kaf, .Bet, .Dalet],
    [.Ayin, .Vav, .NunFinal],
    [.Zayin, .Resh, .Ayin],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Het, .Yod, .Tav, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Alef, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Alef, .Het, .Vav, .Resh]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 69 ∧ verseTotal .Hebrew v0_3 = 4356 := ⟨rfl, rfl⟩

/-- Isaiah 1:5 (Pym 37, 2217). -/
def v0_4 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Tav, .Kaf, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.Samekh, .Resh, .He],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Lamed, .Het, .Lamed, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet],
    [.Dalet, .Vav, .Yod]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 37 ∧ verseTotal .Hebrew v0_4 = 2217 := ⟨rfl, rfl⟩

/-- Isaiah 1:6 (Pym 60, 3536). -/
def v0_5 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Resh, .Alef, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Vav],
    [.Mem, .Tav, .MemFinal],
    [.Pe, .Tsadi, .Ayin],
    [.Vav, .Het, .Bet, .Vav, .Resh, .He],
    [.Vav, .Mem, .Kaf, .He],
    [.Tet, .Resh, .Yod, .He],
    [.Lamed, .Alef],
    [.Zayin, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Het, .Bet, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Kaf, .Kaf, .He],
    [.Bet, .Shin, .Mem, .NunFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 60 ∧ verseTotal .Hebrew v0_5 = 3536 := ⟨rfl, rfl⟩

/-- Isaiah 1:7 (Pym 60, 4992). -/
def v0_6 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Shin, .Resh, .Pe, .Vav, .Tav],
    [.Alef, .Shin],
    [.Alef, .Dalet, .Mem, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Nun, .Gimel, .Dalet, .Kaf, .MemFinal],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Shin, .Mem, .Mem, .He],
    [.Kaf, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Zayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 60 ∧ verseTotal .Hebrew v0_6 = 4992 := ⟨rfl, rfl⟩

/-- Isaiah 1:8 (Pym 40, 2841). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Vav, .Tav, .Resh, .He],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Samekh, .Kaf, .He],
    [.Bet, .Kaf, .Resh, .MemFinal],
    [.Kaf, .Mem, .Lamed, .Vav, .Nun, .He],
    [.Bet, .Mem, .Qof, .Shin, .He],
    [.Kaf, .Ayin, .Yod, .Resh],
    [.Nun, .Tsadi, .Vav, .Resh, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 40 ∧ verseTotal .Hebrew v0_7 = 2841 := ⟨rfl, rfl⟩

/-- Isaiah 1:9 (Pym 48, 2621). -/
def v0_8 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Vav, .Tav, .Yod, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Kaf, .Samekh, .Dalet, .MemFinal],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Mem, .Resh, .He],
    [.Dalet, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 48 ∧ verseTotal .Hebrew v0_8 = 2621 := ⟨rfl, rfl⟩

/-- Isaiah 1:10 (Pym 41, 2624). -/
def v0_9 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Tsadi, .Yod, .Nun, .Yod],
    [.Samekh, .Dalet, .MemFinal],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .MemFinal],
    [.Ayin, .Mem, .Resh, .He]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 41 ∧ verseTotal .Hebrew v0_9 = 2624 := ⟨rfl, rfl⟩

/-- Isaiah 1:11 (Pym 72, 4320). -/
def v0_10 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Lamed, .Yod],
    [.Resh, .Bet],
    [.Zayin, .Bet, .Het, .Yod, .Kaf, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Het, .Lamed, .Bet],
    [.Mem, .Resh, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Dalet, .MemFinal],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav, .Yod]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 72 ∧ verseTotal .Hebrew v0_10 = 4320 := ⟨rfl, rfl⟩

/-- Isaiah 1:12 (Pym 34, 2798). -/
def v0_11 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Pe, .Nun, .Yod],
    [.Mem, .Yod],
    [.Bet, .Qof, .Shin],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Resh, .Mem, .Samekh],
    [.Het, .Tsadi, .Resh, .Yod]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 34 ∧ verseTotal .Hebrew v0_11 = 2798 := ⟨rfl, rfl⟩

/-- Isaiah 1:13 (Pym 61, 4842). -/
def v0_12 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.He, .Bet, .Yod, .Alef],
    [.Mem, .Nun, .Het, .Tav],
    [.Shin, .Vav, .Alef],
    [.Qof, .Tet, .Resh, .Tav],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Yod],
    [.Het, .Dalet, .Shin],
    [.Vav, .Shin, .Bet, .Tav],
    [.Qof, .Resh, .Alef],
    [.Mem, .Qof, .Resh, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Ayin, .Tsadi, .Resh, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 61 ∧ verseTotal .Hebrew v0_12 = 4842 := ⟨rfl, rfl⟩

/-- Isaiah 1:14 (Pym 41, 2604). -/
def v0_13 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Vav, .Ayin, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Shin, .Nun, .Alef, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Tet, .Resh, .Het],
    [.Nun, .Lamed, .Alef, .Yod, .Tav, .Yod],
    [.Nun, .Shin, .Alef]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 41 ∧ verseTotal .Hebrew v0_13 = 2604 := ⟨rfl, rfl⟩

/-- Isaiah 1:15 (Pym 57, 3191). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Kaf, .MemFinal],
    [.Kaf, .Pe, .Yod, .Kaf, .MemFinal],
    [.Alef, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Kaf, .MemFinal],
    [.Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Bet, .Vav],
    [.Tav, .Pe, .Lamed, .He],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Vav]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 57 ∧ verseTotal .Hebrew v0_14 = 3191 := ⟨rfl, rfl⟩

/-- Isaiah 1:16 (Pym 37, 1693). -/
def v0_15 : VerseOf .Hebrew := [
    [.Resh, .Het, .Tsadi, .Vav],
    [.He, .Zayin, .Kaf, .Vav],
    [.He, .Samekh, .Yod, .Resh, .Vav],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Het, .Dalet, .Lamed, .Vav],
    [.He, .Resh, .Ayin]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 37 ∧ verseTotal .Hebrew v0_15 = 1693 := ⟨rfl, rfl⟩

/-- Isaiah 1:17 (Pym 41, 2891). -/
def v0_16 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Dalet, .Vav],
    [.He, .Yod, .Tet, .Bet],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Shin, .Resh, .Vav],
    [.Het, .Mem, .Vav, .TsadiFinal],
    [.Shin, .Pe, .Tet, .Vav],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Resh, .Yod, .Bet, .Vav],
    [.Alef, .Lamed, .Mem, .Nun, .He]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 41 ∧ verseTotal .Hebrew v0_16 = 2891 := ⟨rfl, rfl⟩

/-- Isaiah 1:18 (Pym 67, 2539). -/
def v0_17 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Nun, .Alef],
    [.Vav, .Nun, .Vav, .Kaf, .Het, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Het, .Tet, .Alef, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Shin, .Lamed, .Gimel],
    [.Yod, .Lamed, .Bet, .Yod, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Alef, .Dalet, .Yod, .Mem, .Vav],
    [.Kaf, .Tav, .Vav, .Lamed, .Ayin],
    [.Kaf, .Tsadi, .Mem, .Resh],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 67 ∧ verseTotal .Hebrew v0_17 = 2539 := ⟨rfl, rfl⟩

/-- Isaiah 1:19 (Pym 24, 2076). -/
def v0_18 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Alef, .Bet, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 24 ∧ verseTotal .Hebrew v0_18 = 2076 := ⟨rfl, rfl⟩

/-- Isaiah 1:20 (Pym 33, 2259). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Mem, .Alef, .Nun, .Vav],
    [.Vav, .Mem, .Resh, .Yod, .Tav, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 33 ∧ verseTotal .Hebrew v0_19 = 2259 := ⟨rfl, rfl⟩

/-- Isaiah 1:21 (Pym 50, 3095). -/
def v0_20 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Kaf, .He],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Zayin, .Vav, .Nun, .He],
    [.Qof, .Resh, .Yod, .He],
    [.Nun, .Alef, .Mem, .Nun, .He],
    [.Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Tsadi, .Dalet, .Qof],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Bet, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .Resh, .Tsadi, .Het, .Yod, .MemFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 50 ∧ verseTotal .Hebrew v0_20 = 3095 := ⟨rfl, rfl⟩

/-- Isaiah 1:22 (Pym 25, 609). -/
def v0_21 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .Pe, .KafFinal],
    [.He, .Yod, .He],
    [.Lamed, .Samekh, .Yod, .Gimel, .Yod, .MemFinal],
    [.Samekh, .Bet, .Alef, .KafFinal],
    [.Mem, .He, .Vav, .Lamed],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 25 ∧ verseTotal .Hebrew v0_21 = 609 := ⟨rfl, rfl⟩

/-- Isaiah 1:23 (Pym 70, 3885). -/
def v0_22 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .KafFinal],
    [.Samekh, .Vav, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Bet, .Resh, .Yod],
    [.Gimel, .Nun, .Bet, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Alef, .He, .Bet],
    [.Shin, .Het, .Dalet],
    [.Vav, .Resh, .Dalet, .PeFinal],
    [.Shin, .Lamed, .Mem, .Nun, .Yod, .MemFinal],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Pe, .Tet, .Vav],
    [.Vav, .Resh, .Yod, .Bet],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 70 ∧ verseTotal .Hebrew v0_22 = 3885 := ⟨rfl, rfl⟩

/-- Isaiah 1:24 (Pym 52, 2267). -/
def v0_23 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Nun, .Alef, .MemFinal],
    [.He, .Alef, .Dalet, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Yod],
    [.Alef, .Nun, .Het, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Vav, .Alef, .Nun, .Qof, .Mem, .He],
    [.Mem, .Alef, .Vav, .Yod, .Bet, .Yod]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 52 ∧ verseTotal .Hebrew v0_23 = 2267 := ⟨rfl, rfl⟩

/-- Isaiah 1:25 (Pym 40, 1588). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Yod, .Bet, .He],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .PeFinal],
    [.Kaf, .Bet, .Resh],
    [.Samekh, .Yod, .Gimel, .Yod, .KafFinal],
    [.Vav, .Alef, .Samekh, .Yod, .Resh, .He],
    [.Kaf, .Lamed],
    [.Bet, .Dalet, .Yod, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 40 ∧ verseTotal .Hebrew v0_24 = 1588 := ⟨rfl, rfl⟩

/-- Isaiah 1:26 (Pym 58, 3582). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Yod, .Bet, .He],
    [.Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Kaf, .Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Tsadi, .Yod, .KafFinal],
    [.Kaf, .Bet, .Tav, .Het, .Lamed, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Ayin, .Yod, .Resh],
    [.He, .Tsadi, .Dalet, .Qof],
    [.Qof, .Resh, .Yod, .He],
    [.Nun, .Alef, .Mem, .Nun, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 58 ∧ verseTotal .Hebrew v0_25 = 3582 := ⟨rfl, rfl⟩

/-- Isaiah 1:27 (Pym 23, 1600). -/
def v0_26 : VerseOf .Hebrew := [
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Tav, .Pe, .Dalet, .He],
    [.Vav, .Shin, .Bet, .Yod, .He],
    [.Bet, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 23 ∧ verseTotal .Hebrew v0_26 = 1600 := ⟨rfl, rfl⟩

/-- Isaiah 1:28 (Pym 32, 1297). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Resh],
    [.Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Ayin, .Zayin, .Bet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Kaf, .Lamed, .Vav]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 32 ∧ verseTotal .Hebrew v0_27 = 1297 := ⟨rfl, rfl⟩

/-- Isaiah 1:29 (Pym 40, 3827). -/
def v0_28 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Bet, .Shin, .Vav],
    [.Mem, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Mem, .Dalet, .Tav, .MemFinal],
    [.Vav, .Tav, .Het, .Pe, .Resh, .Vav],
    [.Mem, .He, .Gimel, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .MemFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 40 ∧ verseTotal .Hebrew v0_28 = 3827 := ⟨rfl, rfl⟩

/-- Isaiah 1:30 (Pym 33, 1865). -/
def v0_29 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Lamed, .He],
    [.Nun, .Bet, .Lamed, .Tav],
    [.Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Gimel, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 33 ∧ verseTotal .Hebrew v0_29 = 1865 := ⟨rfl, rfl⟩

/-- Isaiah 1:31 (Pym 46, 2218). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Het, .Samekh, .NunFinal],
    [.Lamed, .Nun, .Ayin, .Resh, .Tav],
    [.Vav, .Pe, .Ayin, .Lamed, .Vav],
    [.Lamed, .Nun, .Yod, .Tsadi, .Vav, .TsadiFinal],
    [.Vav, .Bet, .Ayin, .Resh, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Kaf, .Bet, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 46 ∧ verseTotal .Hebrew v0_30 = 2218 := ⟨rfl, rfl⟩

/-- Isaiah 2:1 (Pym 36, 2044). -/
def v0_31 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Het, .Zayin, .He],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 36 ∧ verseTotal .Hebrew v0_31 = 2044 := ⟨rfl, rfl⟩

/-- Isaiah 2:2 (Pym 67, 3620). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Mem, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Nun, .He, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 67 ∧ verseTotal .Hebrew v0_32 = 3620 := ⟨rfl, rfl⟩

/-- Isaiah 2:3 (Pym 99, 5364). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Resh, .Nun, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Bet, .Alef, .Resh, .Het, .Tav, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Tav, .Tsadi, .Alef],
    [.Tav, .Vav, .Resh, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 99 ∧ verseTotal .Hebrew v0_33 = 5364 := ⟨rfl, rfl⟩

/-- Isaiah 2:4 (Pym 92, 5596). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Tet],
    [.Bet, .Yod, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Kaf, .Yod, .Het],
    [.Lamed, .Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Kaf, .Tav, .Tav, .Vav],
    [.Het, .Resh, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Nun, .Yod, .Tav, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 92 ∧ verseTotal .Hebrew v0_34 = 5596 := ⟨rfl, rfl⟩

/-- Isaiah 2:5 (Pym 23, 996). -/
def v0_35 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Bet, .Alef, .Vav, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 23 ∧ verseTotal .Hebrew v0_35 = 996 := ⟨rfl, rfl⟩

/-- Isaiah 2:6 (Pym 57, 3803). -/
def v0_36 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Tet, .Shin, .Tav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Nun, .Nun, .Yod, .MemFinal],
    [.Kaf, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Lamed, .Dalet, .Yod],
    [.Nun, .Kaf, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Pe, .Yod, .Qof, .Vav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 57 ∧ verseTotal .Hebrew v0_36 = 3803 := ⟨rfl, rfl⟩

/-- Isaiah 2:7 (Pym 59, 3873). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Tsadi, .He],
    [.Lamed, .Alef, .Tsadi, .Resh, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Tsadi, .He],
    [.Lamed, .Mem, .Resh, .Kaf, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 59 ∧ verseTotal .Hebrew v0_37 = 3873 := ⟨rfl, rfl⟩

/-- Isaiah 2:8 (Pym 44, 3586). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tsadi, .Bet, .Ayin, .Tav, .Yod, .Vav]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 44 ∧ verseTotal .Hebrew v0_38 = 3586 := ⟨rfl, rfl⟩

/-- Isaiah 2:9 (Pym 24, 1919). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Alef],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 24 ∧ verseTotal .Hebrew v0_39 = 1919 := ⟨rfl, rfl⟩

/-- Isaiah 2:10 (Pym 36, 1382). -/
def v0_40 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Alef],
    [.Bet, .Tsadi, .Vav, .Resh],
    [.Vav, .He, .Tet, .Mem, .NunFinal],
    [.Bet, .Ayin, .Pe, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Het, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Dalet, .Resh],
    [.Gimel, .Alef, .Nun, .Vav]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 36 ∧ verseTotal .Hebrew v0_40 = 1382 := ⟨rfl, rfl⟩

/-- Isaiah 2:11 (Pym 47, 2476). -/
def v0_41 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Gimel, .Bet, .He, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Pe, .Lamed],
    [.Vav, .Shin, .Het],
    [.Resh, .Vav, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Gimel, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 47 ∧ verseTotal .Hebrew v0_41 = 2476 := ⟨rfl, rfl⟩

/-- Isaiah 2:12 (Pym 37, 1969). -/
def v0_42 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Alef, .He],
    [.Vav, .Resh, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Alef],
    [.Vav, .Shin, .Pe, .Lamed]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 37 ∧ verseTotal .Hebrew v0_42 = 1969 := ⟨rfl, rfl⟩

/-- Isaiah 2:13 (Pym 41, 1834). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Zayin, .Yod],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.He, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .Vav, .Nun, .Yod],
    [.He, .Bet, .Shin, .NunFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 41 ∧ verseTotal .Hebrew v0_43 = 1834 := ⟨rfl, rfl⟩

/-- Isaiah 2:14 (Pym 32, 2115). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.He, .Nun, .Shin, .Alef, .Vav, .Tav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 32 ∧ verseTotal .Hebrew v0_44 = 2115 := ⟨rfl, rfl⟩

/-- Isaiah 2:15 (Pym 26, 761). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Gimel, .Bet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Mem, .He],
    [.Bet, .Tsadi, .Vav, .Resh, .He]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 26 ∧ verseTotal .Hebrew v0_45 = 761 := ⟨rfl, rfl⟩

/-- Isaiah 2:16 (Pym 30, 2787). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Kaf, .Yod, .Vav, .Tav],
    [.He, .Het, .Mem, .Dalet, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 30 ∧ verseTotal .Hebrew v0_46 = 2787 := ⟨rfl, rfl⟩

/-- Isaiah 2:17 (Pym 45, 2347). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het],
    [.Gimel, .Bet, .He, .Vav, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Shin, .Pe, .Lamed],
    [.Resh, .Vav, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Gimel, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 45 ∧ verseTotal .Hebrew v0_47 = 2347 := ⟨rfl, rfl⟩

/-- Isaiah 2:18 (Pym 16, 350). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Yod, .Het, .Lamed, .PeFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 16 ∧ verseTotal .Hebrew v0_48 = 350 := ⟨rfl, rfl⟩

/-- Isaiah 2:19 (Pym 58, 3374). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .Mem, .Ayin, .Resh, .Vav, .Tav],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Het, .Lamed, .Vav, .Tav],
    [.Ayin, .Pe, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Het, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Dalet, .Resh],
    [.Gimel, .Alef, .Vav, .Nun, .Vav],
    [.Bet, .Qof, .Vav, .Mem, .Vav],
    [.Lamed, .Ayin, .Resh, .TsadiFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 58 ∧ verseTotal .Hebrew v0_49 = 3374 := ⟨rfl, rfl⟩

/-- Isaiah 2:20 (Pym 71, 4992). -/
def v0_50 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Shin, .Lamed, .Yod, .KafFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod],
    [.Zayin, .He, .Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Het, .Pe, .Resh],
    [.Pe, .Resh, .Vav, .Tav],
    [.Vav, .Lamed, .Ayin, .Tet, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 71 ∧ verseTotal .Hebrew v0_50 = 4992 := ⟨rfl, rfl⟩

/-- Isaiah 2:21 (Pym 61, 3044). -/
def v0_51 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Nun, .Qof, .Resh, .Vav, .Tav],
    [.He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Samekh, .Ayin, .Pe, .Yod],
    [.He, .Samekh, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Het, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Dalet, .Resh],
    [.Gimel, .Alef, .Vav, .Nun, .Vav],
    [.Bet, .Qof, .Vav, .Mem, .Vav],
    [.Lamed, .Ayin, .Resh, .TsadiFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 61 ∧ verseTotal .Hebrew v0_51 = 3044 := ⟨rfl, rfl⟩

/-- Isaiah 2:22 (Pym 36, 1712). -/
def v0_52 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Lamed, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Mem, .He],
    [.Bet, .Alef, .Pe, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Mem, .He],
    [.Nun, .Het, .Shin, .Bet],
    [.He, .Vav, .Alef]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 36 ∧ verseTotal .Hebrew v0_52 = 1712 := ⟨rfl, rfl⟩

/-- Isaiah 3:1 (Pym 66, 3818). -/
def v0_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Alef, .Dalet, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Samekh, .Yod, .Resh],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Shin, .Ayin, .NunFinal],
    [.Vav, .Mem, .Shin, .Ayin, .Nun, .He],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Ayin, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Shin, .Ayin, .NunFinal],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 66 ∧ verseTotal .Hebrew v0_53 = 3818 := ⟨rfl, rfl⟩

/-- Isaiah 3:2 (Pym 30, 1484). -/
def v0_54 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Vav, .Resh],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Shin, .Vav, .Pe, .Tet],
    [.Vav, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Qof, .Samekh, .MemFinal],
    [.Vav, .Zayin, .Qof, .NunFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 30 ∧ verseTotal .Hebrew v0_54 = 1484 := ⟨rfl, rfl⟩

/-- Isaiah 3:3 (Pym 38, 2707). -/
def v0_55 : VerseOf .Hebrew := [
    [.Shin, .Resh],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Vav, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Vav, .Het, .Kaf, .MemFinal],
    [.Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Bet, .Vav, .NunFinal],
    [.Lamed, .Het, .Shin]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 38 ∧ verseTotal .Hebrew v0_55 = 2707 := ⟨rfl, rfl⟩

/-- Isaiah 3:4 (Pym 30, 2811). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .Ayin, .Lamed, .Vav, .Lamed, .Yod, .MemFinal],
    [.Yod, .Mem, .Shin, .Lamed, .Vav],
    [.Bet, .MemFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 30 ∧ verseTotal .Hebrew v0_56 = 2811 := ⟨rfl, rfl⟩

/-- Isaiah 3:5 (Pym 47, 2679). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .Shin],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Yod, .Shin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Yod, .Resh, .He, .Bet, .Vav],
    [.He, .Nun, .Ayin, .Resh],
    [.Bet, .Zayin, .Qof, .NunFinal],
    [.Vav, .He, .Nun, .Qof, .Lamed, .He],
    [.Bet, .Nun, .Kaf, .Bet, .Dalet]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 47 ∧ verseTotal .Hebrew v0_57 = 2679 := ⟨rfl, rfl⟩

/-- Isaiah 3:6 (Pym 56, 4436). -/
def v0_58 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tav, .Pe, .Shin],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Shin, .Mem, .Lamed, .He],
    [.Lamed, .Kaf, .He],
    [.Qof, .Tsadi, .Yod, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .He, .Mem, .Kaf, .Shin, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 56 ∧ verseTotal .Hebrew v0_58 = 4436 := ⟨rfl, rfl⟩

/-- Isaiah 3:7 (Pym 58, 3231). -/
def v0_59 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .He, .Yod, .He],
    [.Het, .Bet, .Shin],
    [.Vav, .Bet, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Mem, .Lamed, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Mem, .Nun, .Yod],
    [.Qof, .Tsadi, .Yod, .NunFinal],
    [.Ayin, .MemFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 58 ∧ verseTotal .Hebrew v0_59 = 3231 := ⟨rfl, rfl⟩

/-- Isaiah 3:8 (Pym 55, 2755). -/
def v0_60 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Shin, .Lamed, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Pe, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Resh, .Vav, .Tav],
    [.Ayin, .Nun, .Yod],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 55 ∧ verseTotal .Hebrew v0_60 = 2755 := ⟨rfl, rfl⟩

/-- Isaiah 3:9 (Pym 56, 3038). -/
def v0_61 : VerseOf .Hebrew := [
    [.He, .Kaf, .Resh, .Tav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Nun, .Tav, .He],
    [.Bet, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Kaf, .Samekh, .Dalet, .MemFinal],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .Het, .Dalet, .Vav],
    [.Alef, .Vav, .Yod],
    [.Lamed, .Nun, .Pe, .Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Gimel, .Mem, .Lamed, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 56 ∧ verseTotal .Hebrew v0_61 = 3038 := ⟨rfl, rfl⟩

/-- Isaiah 3:10 (Pym 30, 1110). -/
def v0_62 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Pe, .Resh, .Yod],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 30 ∧ verseTotal .Hebrew v0_62 = 1110 := ⟨rfl, rfl⟩

/-- Isaiah 3:11 (Pym 25, 1447). -/
def v0_63 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Resh, .Ayin],
    [.Kaf, .Yod],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 25 ∧ verseTotal .Hebrew v0_63 = 1447 := ⟨rfl, rfl⟩

/-- Isaiah 3:12 (Pym 52, 3683). -/
def v0_64 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Yod],
    [.Nun, .Gimel, .Shin, .Yod, .Vav],
    [.Mem, .Ayin, .Vav, .Lamed, .Lamed],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Bet, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Alef, .Shin, .Resh, .Yod, .KafFinal],
    [.Mem, .Tav, .Ayin, .Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Alef, .Resh, .Het, .Tav, .Yod, .KafFinal],
    [.Bet, .Lamed, .Ayin, .Vav]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 52 ∧ verseTotal .Hebrew v0_64 = 3683 := ⟨rfl, rfl⟩

/-- Isaiah 3:13 (Pym 23, 784). -/
def v0_65 : VerseOf .Hebrew := [
    [.Nun, .Tsadi, .Bet],
    [.Lamed, .Resh, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Lamed, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 23 ∧ verseTotal .Hebrew v0_65 = 784 := ⟨rfl, rfl⟩

/-- Isaiah 3:14 (Pym 54, 3864). -/
def v0_66 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Bet, .Ayin, .Resh, .Tav, .MemFinal],
    [.He, .Kaf, .Resh, .MemFinal],
    [.Gimel, .Zayin, .Lamed, .Tav],
    [.He, .Ayin, .Nun, .Yod],
    [.Bet, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 54 ∧ verseTotal .Hebrew v0_66 = 3864 := ⟨rfl, rfl⟩

/-- Isaiah 3:15 (Pym 42, 2161). -/
def v0_67 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Tav, .Dalet, .Kaf, .Alef, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Pe, .Nun, .Yod],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Tav, .Tet, .Het, .Nun, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 42 ∧ verseTotal .Hebrew v0_67 = 2161 := ⟨rfl, rfl⟩

/-- Isaiah 3:16 (Pym 80, 5188). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .He, .Vav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Lamed, .Kaf, .Nun, .He],
    [.Nun, .Tet, .Vav, .Vav, .Tav],
    [.Gimel, .Resh, .Vav, .NunFinal],
    [.Vav, .Mem, .Shin, .Qof, .Resh, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Tet, .Pe, .PeFinal],
    [.Tav, .Lamed, .Kaf, .Nun, .He],
    [.Vav, .Bet, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Ayin, .Kaf, .Samekh, .Nun, .He]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 80 ∧ verseTotal .Hebrew v0_68 = 5188 := ⟨rfl, rfl⟩

/-- Isaiah 3:17 (Pym 33, 2133). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Qof, .Dalet, .Qof, .Dalet],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Pe, .Tav, .He, .NunFinal],
    [.Yod, .Ayin, .Resh, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 33 ∧ verseTotal .Hebrew v0_69 = 2133 := ⟨rfl, rfl⟩

/-- Isaiah 3:18 (Pym 45, 3156). -/
def v0_70 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Samekh, .Yod, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.He, .Ayin, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Yod, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .He, .Resh, .Nun, .Yod, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 45 ∧ verseTotal .Hebrew v0_70 = 3156 := ⟨rfl, rfl⟩

/-- Isaiah 3:19 (Pym 21, 2204). -/
def v0_71 : VerseOf .Hebrew := [
    [.He, .Nun, .Tet, .Yod, .Pe, .Vav, .Tav],
    [.Vav, .He, .Shin, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .He, .Resh, .Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 21 ∧ verseTotal .Hebrew v0_71 = 2204 := ⟨rfl, rfl⟩

/-- Isaiah 3:20 (Pym 35, 2830). -/
def v0_72 : VerseOf .Hebrew := [
    [.He, .Pe, .Alef, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .He, .Qof, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Yod],
    [.He, .Nun, .Pe, .Shin],
    [.Vav, .He, .Lamed, .Het, .Shin, .Yod, .MemFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 35 ∧ verseTotal .Hebrew v0_72 = 2830 := ⟨rfl, rfl⟩

/-- Isaiah 3:21 (Pym 14, 691). -/
def v0_73 : VerseOf .Hebrew := [
    [.He, .Tet, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Nun, .Zayin, .Mem, .Yod],
    [.He, .Alef, .PeFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 14 ∧ verseTotal .Hebrew v0_73 = 691 := ⟨rfl, rfl⟩

/-- Isaiah 3:22 (Pym 31, 2037). -/
def v0_74 : VerseOf .Hebrew := [
    [.He, .Mem, .Het, .Lamed, .Tsadi, .Vav, .Tav],
    [.Vav, .He, .Mem, .Ayin, .Tet, .Pe, .Vav, .Tav],
    [.Vav, .He, .Mem, .Tet, .Pe, .Het, .Vav, .Tav],
    [.Vav, .He, .Het, .Resh, .Yod, .Tet, .Yod, .MemFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 31 ∧ verseTotal .Hebrew v0_74 = 2037 := ⟨rfl, rfl⟩

/-- Isaiah 3:23 (Pym 32, 1265). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Lamed, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Nun, .Yod, .Pe, .Vav, .Tav],
    [.Vav, .He, .Resh, .Dalet, .Yod, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 32 ∧ verseTotal .Hebrew v0_75 = 1265 := ⟨rfl, rfl⟩

/-- Isaiah 3:24 (Pym 70, 7940). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Tav, .Het, .Tav],
    [.Bet, .Shin, .MemFinal],
    [.Mem, .Qof],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Tav, .Het, .Tav],
    [.Het, .Gimel, .Vav, .Resh, .He],
    [.Nun, .Qof, .Pe, .He],
    [.Vav, .Tav, .Het, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Mem, .Qof, .Shin, .He],
    [.Qof, .Resh, .Het, .He],
    [.Vav, .Tav, .Het, .Tav],
    [.Pe, .Tav, .Yod, .Gimel, .Yod, .Lamed],
    [.Mem, .Het, .Gimel, .Resh, .Tav],
    [.Shin, .Qof],
    [.Kaf, .Yod],
    [.Tav, .Het, .Tav],
    [.Yod, .Pe, .Yod]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 70 ∧ verseTotal .Hebrew v0_76 = 7940 := ⟨rfl, rfl⟩

/-- Isaiah 3:25 (Pym 25, 1570). -/
def v0_77 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Yod, .KafFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 25 ∧ verseTotal .Hebrew v0_77 = 1570 := ⟨rfl, rfl⟩

/-- Isaiah 3:26 (Pym 26, 2195). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Lamed, .Vav],
    [.Pe, .Tav, .Het, .Yod, .He],
    [.Vav, .Nun, .Qof, .Tav, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Shin, .Bet]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 26 ∧ verseTotal .Hebrew v0_78 = 2195 := ⟨rfl, rfl⟩

/-- Isaiah 4:1 (Pym 76, 5057). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Het, .Mem, .Nun, .Vav],
    [.Nun, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Mem, .Lamed, .Tav, .Nun, .Vav],
    [.Nun, .Lamed, .Bet, .Shin],
    [.Resh, .Qof],
    [.Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Samekh, .PeFinal],
    [.Het, .Resh, .Pe, .Tav, .Nun, .Vav]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 76 ∧ verseTotal .Hebrew v0_79 = 5057 := ⟨rfl, rfl⟩

/-- Isaiah 4:2 (Pym 60, 3368). -/
def v0_80 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Tsadi, .Mem, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tsadi, .Bet, .Yod],
    [.Vav, .Lamed, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Pe, .Resh, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Gimel, .Alef, .Vav, .NunFinal],
    [.Vav, .Lamed, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Lamed, .Pe, .Lamed, .Yod, .Tet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 60 ∧ verseTotal .Hebrew v0_80 = 3368 := ⟨rfl, rfl⟩

/-- Isaiah 4:3 (Pym 56, 3861). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Nun, .Shin, .Alef, .Resh],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Lamed, .Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 56 ∧ verseTotal .Hebrew v0_81 = 3861 := ⟨rfl, rfl⟩

/-- Isaiah 4:4 (Pym 59, 4475). -/
def v0_82 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Resh, .Het, .TsadiFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Mem, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Dalet, .Yod, .Het],
    [.Mem, .Qof, .Resh, .Bet, .He],
    [.Bet, .Resh, .Vav, .Het],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Bet, .Resh, .Vav, .Het],
    [.Bet, .Ayin, .Resh]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 59 ∧ verseTotal .Hebrew v0_82 = 4475 := ⟨rfl, rfl⟩

/-- Isaiah 4:5 (Pym 68, 2793). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Qof, .Resh, .Alef, .He],
    [.Ayin, .Nun, .NunFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Ayin, .Shin, .NunFinal],
    [.Vav, .Nun, .Gimel, .He],
    [.Alef, .Shin],
    [.Lamed, .He, .Bet, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Het, .Pe, .He]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 68 ∧ verseTotal .Hebrew v0_83 = 2793 := ⟨rfl, rfl⟩

/-- Isaiah 4:6 (Pym 41, 2480). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Kaf, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Tsadi, .Lamed],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Mem, .Het, .Resh, .Bet],
    [.Vav, .Lamed, .Mem, .Het, .Samekh, .He],
    [.Vav, .Lamed, .Mem, .Samekh, .Tav, .Vav, .Resh],
    [.Mem, .Zayin, .Resh, .MemFinal],
    [.Vav, .Mem, .Mem, .Tet, .Resh]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 41 ∧ verseTotal .Hebrew v0_84 = 2480 := ⟨rfl, rfl⟩

/-- Isaiah 5:1 (Pym 47, 3007). -/
def v0_85 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod, .Dalet, .Yod, .Dalet, .Yod],
    [.Shin, .Yod, .Resh, .Tav],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.Lamed, .Kaf, .Resh, .Mem, .Vav],
    [.Kaf, .Resh, .MemFinal],
    [.He, .Yod, .He],
    [.Lamed, .Yod, .Dalet, .Yod, .Dalet, .Yod],
    [.Bet, .Qof, .Resh, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 47 ∧ verseTotal .Hebrew v0_85 = 3007 := ⟨rfl, rfl⟩

/-- Isaiah 5:2 (Pym 70, 3814). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Qof, .He, .Vav],
    [.Vav, .Yod, .Samekh, .Qof, .Lamed, .He, .Vav],
    [.Vav, .Yod, .Tet, .Ayin, .He, .Vav],
    [.Shin, .Resh, .Qof],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Bet, .Tav, .Vav, .Kaf, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Qof, .Bet],
    [.Het, .Tsadi, .Bet],
    [.Bet, .Vav],
    [.Vav, .Yod, .Qof, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Alef, .Shin, .Yod, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 70 ∧ verseTotal .Hebrew v0_86 = 3814 := ⟨rfl, rfl⟩

/-- Isaiah 5:3 (Pym 41, 2588). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Pe, .Tet, .Vav],
    [.Nun, .Alef],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Resh, .Mem, .Yod]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 41 ∧ verseTotal .Hebrew v0_87 = 2588 := ⟨rfl, rfl⟩

/-- Isaiah 5:4 (Pym 53, 4429). -/
def v0_88 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Kaf, .Resh, .Mem, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Qof, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Alef, .Shin, .Yod, .MemFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 53 ∧ verseTotal .Hebrew v0_88 = 4429 := ⟨rfl, rfl⟩

/-- Isaiah 5:5 (Pym 65, 5071). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Vav, .Dalet, .Yod, .Ayin, .He],
    [.Nun, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Resh, .Mem, .Yod],
    [.He, .Samekh, .Resh],
    [.Mem, .Shin, .Vav, .Kaf, .Tav, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet, .Ayin, .Resh],
    [.Pe, .Resh, .TsadiFinal],
    [.Gimel, .Dalet, .Resh, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Mem, .Resh, .Mem, .Samekh]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 65 ∧ verseTotal .Hebrew v0_89 = 5071 := ⟨rfl, rfl⟩

/-- Isaiah 5:6 (Pym 60, 4125). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Yod, .Tav, .He, .Vav],
    [.Bet, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Mem, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Dalet, .Resh],
    [.Vav, .Ayin, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Resh],
    [.Vav, .Shin, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Ayin, .Bet, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Vav, .He],
    [.Mem, .He, .Mem, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Tet, .Resh]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 60 ∧ verseTotal .Hebrew v0_90 = 4125 := ⟨rfl, rfl⟩

/-- Isaiah 5:7 (Pym 71, 4641). -/
def v0_91 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Resh, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Tet, .Ayin],
    [.Shin, .Ayin, .Shin, .Vav, .Ayin, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Vav],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Shin, .Pe, .Het],
    [.Lamed, .Tsadi, .Dalet, .Qof, .He],
    [.Vav, .He, .Nun, .He],
    [.Tsadi, .Ayin, .Qof, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 71 ∧ verseTotal .Hebrew v0_91 = 4641 := ⟨rfl, rfl⟩

/-- Isaiah 5:8 (Pym 57, 3784). -/
def v0_92 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Mem, .Gimel, .Yod, .Ayin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Dalet, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Pe, .Samekh],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Kaf, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 57 ∧ verseTotal .Hebrew v0_92 = 3784 := ⟨rfl, rfl⟩

/-- Isaiah 5:9 (Pym 53, 2356). -/
def v0_93 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 53 ∧ verseTotal .Hebrew v0_93 = 2356 := ⟨rfl, rfl⟩

/-- Isaiah 5:10 (Pym 37, 3613). -/
def v0_94 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Tsadi, .Mem, .Dalet, .Yod],
    [.Kaf, .Resh, .MemFinal],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Tav],
    [.Alef, .Het, .Tav],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Het, .Mem, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Yod, .Pe, .He]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 37 ∧ verseTotal .Hebrew v0_94 = 3613 := ⟨rfl, rfl⟩

/-- Isaiah 5:11 (Pym 39, 2520). -/
def v0_95 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Mem, .Shin, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Shin, .Kaf, .Resh],
    [.Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Bet, .Nun, .Shin, .PeFinal],
    [.Yod, .Yod, .NunFinal],
    [.Yod, .Dalet, .Lamed, .Yod, .Qof, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 39 ∧ verseTotal .Hebrew v0_95 = 2520 := ⟨rfl, rfl⟩

/-- Isaiah 5:12 (Pym 60, 3195). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Nun, .Vav, .Resh],
    [.Vav, .Nun, .Bet, .Lamed],
    [.Tav, .PeFinal],
    [.Vav, .Het, .Lamed, .Yod, .Lamed],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Mem, .Shin, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Pe, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Tet, .Vav],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 60 ∧ verseTotal .Hebrew v0_96 = 3195 := ⟨rfl, rfl⟩

/-- Isaiah 5:13 (Pym 40, 1927). -/
def v0_97 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Gimel, .Lamed, .He],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Mem, .Tav, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Vav, .He, .Mem, .Vav, .Nun, .Vav],
    [.Tsadi, .Het, .He],
    [.Tsadi, .Mem, .Alef]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 40 ∧ verseTotal .Hebrew v0_97 = 1927 := ⟨rfl, rfl⟩

/-- Isaiah 5:14 (Pym 57, 2772). -/
def v0_98 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Resh, .Het, .Yod, .Bet, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Pe, .Shin, .He],
    [.Vav, .Pe, .Ayin, .Resh, .He],
    [.Pe, .Yod, .He],
    [.Lamed, .Bet, .Lamed, .Yod],
    [.Het, .Qof],
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Dalet, .Resh, .He],
    [.Vav, .He, .Mem, .Vav, .Nun, .He],
    [.Vav, .Shin, .Alef, .Vav, .Nun, .He],
    [.Vav, .Ayin, .Lamed, .Zayin],
    [.Bet, .He]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 57 ∧ verseTotal .Hebrew v0_98 = 2772 := ⟨rfl, rfl⟩

/-- Isaiah 5:15 (Pym 31, 2177). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Gimel, .Bet, .He, .Yod, .MemFinal],
    [.Tav, .Shin, .Pe, .Lamed, .Nun, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 31 ∧ verseTotal .Hebrew v0_99 = 2177 := ⟨rfl, rfl⟩

/-- Isaiah 5:16 (Pym 37, 2094). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .He, .Alef, .Lamed],
    [.He, .Qof, .Dalet, .Vav, .Shin],
    [.Nun, .Qof, .Dalet, .Shin],
    [.Bet, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 37 ∧ verseTotal .Hebrew v0_100 = 2094 := ⟨rfl, rfl⟩

/-- Isaiah 5:17 (Pym 33, 1960). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Ayin, .Vav],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh, .MemFinal],
    [.Vav, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Mem, .Het, .Yod, .MemFinal],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 33 ∧ verseTotal .Hebrew v0_101 = 1960 := ⟨rfl, rfl⟩

/-- Isaiah 5:18 (Pym 35, 1526). -/
def v0_102 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Mem, .Shin, .Kaf, .Yod],
    [.He, .Ayin, .Vav, .NunFinal],
    [.Bet, .Het, .Bet, .Lamed, .Yod],
    [.He, .Shin, .Vav, .Alef],
    [.Vav, .Kaf, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.Het, .Tet, .Alef, .He]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 35 ∧ verseTotal .Hebrew v0_102 = 1526 := ⟨rfl, rfl⟩

/-- Isaiah 5:19 (Pym 56, 4525). -/
def v0_103 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Yod, .Mem, .He, .Resh],
    [.Yod, .Het, .Yod, .Shin, .He],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Vav, .Tav, .Qof, .Resh, .Bet],
    [.Vav, .Tav, .Bet, .Vav, .Alef, .He],
    [.Ayin, .Tsadi, .Tav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Dalet, .Ayin, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 56 ∧ verseTotal .Hebrew v0_103 = 4525 := ⟨rfl, rfl⟩

/-- Isaiah 5:20 (Pym 60, 4511). -/
def v0_104 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Resh, .Ayin],
    [.Tet, .Vav, .Bet],
    [.Vav, .Lamed, .Tet, .Vav, .Bet],
    [.Resh, .Ayin],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Vav, .Alef, .Vav, .Resh],
    [.Lamed, .Het, .Shin, .KafFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Resh],
    [.Lamed, .Mem, .Tav, .Vav, .Qof],
    [.Vav, .Mem, .Tav, .Vav, .Qof],
    [.Lamed, .Mem, .Resh]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 60 ∧ verseTotal .Hebrew v0_104 = 4511 := ⟨rfl, rfl⟩

/-- Isaiah 5:21 (Pym 29, 726). -/
def v0_105 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Nun, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 29 ∧ verseTotal .Hebrew v0_105 = 726 := ⟨rfl, rfl⟩

/-- Isaiah 5:22 (Pym 32, 2573). -/
def v0_106 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Mem, .Samekh, .KafFinal],
    [.Shin, .Kaf, .Resh]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 32 ∧ verseTotal .Hebrew v0_106 = 2573 := ⟨rfl, rfl⟩

/-- Isaiah 5:23 (Pym 35, 2584). -/
def v0_107 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Dalet, .Yod, .Qof, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Qof, .Bet],
    [.Shin, .Het, .Dalet],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Samekh, .Yod, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 35 ∧ verseTotal .Hebrew v0_107 = 2584 := ⟨rfl, rfl⟩

/-- Isaiah 5:24 (Pym 92, 8026). -/
def v0_108 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .Alef, .Kaf, .Lamed],
    [.Qof, .Shin],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Shin],
    [.Vav, .Het, .Shin, .Shin],
    [.Lamed, .He, .Bet, .He],
    [.Yod, .Resh, .Pe, .He],
    [.Shin, .Resh, .Shin, .MemFinal],
    [.Kaf, .Mem, .Qof],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Pe, .Resh, .Het, .MemFinal],
    [.Kaf, .Alef, .Bet, .Qof],
    [.Yod, .Ayin, .Lamed, .He],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .Tsadi, .Vav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 92 ∧ verseTotal .Hebrew v0_108 = 8026 := ⟨rfl, rfl⟩

/-- Isaiah 5:25 (Pym 91, 4230). -/
def v0_109 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Het, .Resh, .He],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Tet],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Resh, .Gimel, .Zayin, .Vav],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Het, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Tet, .Vav, .Yod, .He]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 91 ∧ verseTotal .Hebrew v0_109 = 4230 := ⟨rfl, rfl⟩

/-- Isaiah 5:26 (Pym 44, 2548). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef],
    [.Nun, .Samekh],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Shin, .Resh, .Qof],
    [.Lamed, .Vav],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .He, .Resh, .He],
    [.Qof, .Lamed],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 44 ∧ verseTotal .Hebrew v0_110 = 2548 := ⟨rfl, rfl⟩

/-- Isaiah 5:27 (Pym 60, 3408). -/
def v0_111 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Yod, .PeFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Vav, .Shin, .Lamed],
    [.Bet, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Shin, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Pe, .Tav, .Het],
    [.Alef, .Zayin, .Vav, .Resh],
    [.Het, .Lamed, .Tsadi, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Qof],
    [.Shin, .Resh, .Vav, .KafFinal],
    [.Nun, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 60 ∧ verseTotal .Hebrew v0_111 = 3408 := ⟨rfl, rfl⟩

/-- Isaiah 5:28 (Pym 57, 4796). -/
def v0_112 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Het, .Tsadi, .Yod, .Vav],
    [.Shin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .Shin, .Tav, .Tav, .Yod, .Vav],
    [.Dalet, .Resh, .Kaf, .Vav, .Tav],
    [.Pe, .Resh, .Samekh, .Vav, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Kaf, .Tsadi, .Resh],
    [.Nun, .Het, .Shin, .Bet, .Vav],
    [.Vav, .Gimel, .Lamed, .Gimel, .Lamed, .Yod, .Vav],
    [.Kaf, .Samekh, .Vav, .Pe, .He]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 57 ∧ verseTotal .Hebrew v0_112 = 4796 := ⟨rfl, rfl⟩

/-- Isaiah 5:29 (Pym 49, 1912). -/
def v0_113 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Gimel, .He],
    [.Lamed, .Vav],
    [.Kaf, .Lamed, .Bet, .Yod, .Alef],
    [.Vav, .Shin, .Alef, .Gimel],
    [.Kaf, .Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Het, .Zayin],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Yod, .Tet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 49 ∧ verseTotal .Hebrew v0_113 = 1912 := ⟨rfl, rfl⟩

/-- Isaiah 5:30 (Pym 55, 2857). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .He, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Nun, .He, .Mem, .Tav],
    [.Yod, .MemFinal],
    [.Vav, .Nun, .Bet, .Tet],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Nun, .He],
    [.Het, .Shin, .KafFinal],
    [.Tsadi, .Resh],
    [.Vav, .Alef, .Vav, .Resh],
    [.Het, .Shin, .KafFinal],
    [.Bet, .Ayin, .Resh, .Yod, .Pe, .Yod, .He]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 55 ∧ verseTotal .Hebrew v0_114 = 2857 := ⟨rfl, rfl⟩

/-- Isaiah 6:1 (Pym 59, 4110). -/
def v0_115 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Mem, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Resh, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Vav, .Shin, .Vav, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .He, .Yod, .Kaf, .Lamed]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 59 ∧ verseTotal .Hebrew v0_115 = 4110 := ⟨rfl, rfl⟩

/-- Isaiah 6:2 (Pym 73, 5752). -/
def v0_116 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Pe, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Vav],
    [.Shin, .Shin],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Bet, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Kaf, .Samekh, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Kaf, .Samekh, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Ayin, .Vav, .Pe, .PeFinal]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 73 ∧ verseTotal .Hebrew v0_116 = 5752 := ⟨rfl, rfl⟩

/-- Isaiah 6:3 (Pym 49, 2819). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef],
    [.Zayin, .He],
    [.Alef, .Lamed],
    [.Zayin, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 49 ∧ verseTotal .Hebrew v0_117 = 2819 := ⟨rfl, rfl⟩

/-- Isaiah 6:4 (Pym 35, 2196). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Ayin, .Vav],
    [.Alef, .Mem, .Vav, .Tav],
    [.He, .Samekh, .Pe, .Yod, .MemFinal],
    [.Mem, .Qof, .Vav, .Lamed],
    [.He, .Qof, .Vav, .Resh, .Alef],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Ayin, .Shin, .NunFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 35 ∧ verseTotal .Hebrew v0_118 = 2196 := ⟨rfl, rfl⟩

/-- Isaiah 6:5 (Pym 81, 5371). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Vav, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Dalet, .Mem, .Yod, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Tet, .Mem, .Alef],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .MemFinal],
    [.Tet, .Mem, .Alef],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 81 ∧ verseTotal .Hebrew v0_119 = 5371 := ⟨rfl, rfl⟩

/-- Isaiah 6:6 (Pym 45, 1918). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .PeFinal],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Shin, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet, .Vav],
    [.Resh, .Tsadi, .Pe, .He],
    [.Bet, .Mem, .Lamed, .Qof, .Het, .Yod, .MemFinal],
    [.Lamed, .Qof, .Het],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 45 ∧ verseTotal .Hebrew v0_120 = 1918 := ⟨rfl, rfl⟩

/-- Isaiah 6:7 (Pym 45, 3197). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Gimel, .Ayin],
    [.Zayin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Vav, .Samekh, .Resh],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .KafFinal],
    [.Tav, .Kaf, .Pe, .Resh]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 45 ∧ verseTotal .Hebrew v0_121 = 3197 := ⟨rfl, rfl⟩

/-- Isaiah 6:8 (Pym 47, 3012). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Alef, .Shin, .Lamed, .Het],
    [.Vav, .Mem, .Yod],
    [.Yod, .Lamed, .KafFinal],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Lamed, .Het, .Nun, .Yod]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 47 ∧ verseTotal .Hebrew v0_122 = 3012 := ⟨rfl, rfl⟩

/-- Isaiah 6:9 (Pym 48, 3385). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Yod, .Nun, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Resh, .Alef, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Dalet, .Ayin, .Vav]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 48 ∧ verseTotal .Hebrew v0_123 = 3385 := ⟨rfl, rfl⟩

/-- Isaiah 6:10 (Pym 72, 2942). -/
def v0_124 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .NunFinal],
    [.Lamed, .Bet],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .Vav],
    [.He, .Kaf, .Bet, .Dalet],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.He, .Shin, .Ayin],
    [.Pe, .NunFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Alef, .Zayin, .Nun, .Yod, .Vav],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Bet, .Bet, .Vav],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Vav, .Shin, .Bet],
    [.Vav, .Resh, .Pe, .Alef],
    [.Lamed, .Vav]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 72 ∧ verseTotal .Hebrew v0_124 = 2942 := ⟨rfl, rfl⟩

/-- Isaiah 6:11 (Pym 66, 4511). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .MemFinal],
    [.Shin, .Alef, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Vav, .Bet, .Tav, .Yod, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Alef, .Dalet, .Mem, .He],
    [.Tav, .Shin, .Alef, .He],
    [.Shin, .Mem, .Mem, .He]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 66 ∧ verseTotal .Hebrew v0_125 = 4511 := ⟨rfl, rfl⟩

/-- Isaiah 6:12 (Pym 32, 1699). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Resh, .Bet, .He],
    [.He, .Ayin, .Zayin, .Vav, .Bet, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 32 ∧ verseTotal .Hebrew v0_126 = 1699 := ⟨rfl, rfl⟩

/-- Isaiah 6:13 (Pym 59, 4933). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Bet, .He],
    [.Ayin, .Shin, .Resh, .Yod, .He],
    [.Vav, .Shin, .Bet, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Bet, .Ayin, .Resh],
    [.Kaf, .Alef, .Lamed, .He],
    [.Vav, .Kaf, .Alef, .Lamed, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Lamed, .Kaf, .Tav],
    [.Mem, .Tsadi, .Bet, .Tav],
    [.Bet, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Qof, .Dalet, .Shin],
    [.Mem, .Tsadi, .Bet, .Tav, .He]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 59 ∧ verseTotal .Hebrew v0_127 = 4933 := ⟨rfl, rfl⟩

/-- Isaiah 7:1 (Pym 96, 4020). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Het, .Zayin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed, .He],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 96 ∧ verseTotal .Hebrew v0_128 = 4020 := ⟨rfl, rfl⟩

/-- Isaiah 7:2 (Pym 60, 2807). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Het, .He],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Ayin],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Lamed, .Bet, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Nun, .Vav, .Ayin],
    [.Ayin, .Tsadi, .Yod],
    [.Yod, .Ayin, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Vav, .Het]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 60 ∧ verseTotal .Hebrew v0_129 = 2807 := ⟨rfl, rfl⟩

/-- Isaiah 7:3 (Pym 77, 5399). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Tsadi, .Alef],
    [.Nun, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Het, .Zayin],
    [.Alef, .Tav, .He],
    [.Vav, .Shin, .Alef, .Resh],
    [.Yod, .Shin, .Vav, .Bet],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .He],
    [.Tav, .Ayin, .Lamed, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Mem, .Samekh, .Lamed, .Tav],
    [.Shin, .Dalet, .He],
    [.Kaf, .Vav, .Bet, .Samekh]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 77 ∧ verseTotal .Hebrew v0_130 = 5399 := ⟨rfl, rfl⟩

/-- Isaiah 7:4 (Pym 82, 5316). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Shin, .Mem, .Resh],
    [.Vav, .He, .Shin, .Qof, .Tet],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Lamed, .Bet, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Mem, .Shin, .Nun, .Yod],
    [.Zayin, .Nun, .Bet, .Vav, .Tav],
    [.He, .Alef, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Ayin, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Het, .Resh, .Yod],
    [.Alef, .PeFinal],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Vav, .Alef, .Resh, .MemFinal],
    [.Vav, .Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 82 ∧ verseTotal .Hebrew v0_131 = 5316 := ⟨rfl, rfl⟩

/-- Isaiah 7:5 (Pym 36, 1927). -/
def v0_132 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 36 ∧ verseTotal .Hebrew v0_132 = 1927 := ⟨rfl, rfl⟩

/-- Isaiah 7:6 (Pym 51, 2052). -/
def v0_133 : VerseOf .Hebrew := [
    [.Nun, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Nun, .Qof, .Yod, .Tsadi, .Nun, .He],
    [.Vav, .Nun, .Bet, .Qof, .Ayin, .Nun, .He],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Mem, .Lamed, .Yod, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.Tet, .Bet, .Alef, .Lamed]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 51 ∧ verseTotal .Hebrew v0_133 = 2052 := ⟨rfl, rfl⟩

/-- Isaiah 7:7 (Pym 26, 1391). -/
def v0_134 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 26 ∧ verseTotal .Hebrew v0_134 = 1391 := ⟨rfl, rfl⟩

/-- Isaiah 7:8 (Pym 51, 4863). -/
def v0_135 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Alef, .Shin],
    [.Alef, .Resh, .MemFinal],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Resh, .Alef, .Shin],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Vav, .Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Yod, .Het, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 51 ∧ verseTotal .Hebrew v0_135 = 4863 := ⟨rfl, rfl⟩

/-- Isaiah 7:9 (Pym 50, 4017). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Resh, .Alef, .Shin],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Nun, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 50 ∧ verseTotal .Hebrew v0_136 = 4017 := ⟨rfl, rfl⟩

/-- Isaiah 7:10 (Pym 21, 712). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Zayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 21 ∧ verseTotal .Hebrew v0_137 = 712 := ⟨rfl, rfl⟩

/-- Isaiah 7:11 (Pym 39, 1778). -/
def v0_138 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Alef, .Vav, .Tav],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Ayin, .Mem, .Qof],
    [.Shin, .Alef, .Lamed, .He],
    [.Alef, .Vav],
    [.He, .Gimel, .Bet, .He],
    [.Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 39 ∧ verseTotal .Hebrew v0_138 = 1778 := ⟨rfl, rfl⟩

/-- Isaiah 7:12 (Pym 27, 1216). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Zayin],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Nun, .Samekh, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 27 ∧ verseTotal .Hebrew v0_139 = 1216 := ⟨rfl, rfl⟩

/-- Isaiah 7:13 (Pym 48, 3174). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.He, .Mem, .Ayin, .Tet],
    [.Mem, .Kaf, .MemFinal],
    [.He, .Lamed, .Alef, .Vav, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .Alef, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 48 ∧ verseTotal .Hebrew v0_140 = 3174 := ⟨rfl, rfl⟩

/-- Isaiah 7:14 (Pym 51, 3306). -/
def v0_141 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Vav, .Tav],
    [.He, .Nun, .He],
    [.He, .Ayin, .Lamed, .Mem, .He],
    [.He, .Resh, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Tav],
    [.Bet, .NunFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Alef, .Lamed]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 51 ∧ verseTotal .Hebrew v0_141 = 3306 := ⟨rfl, rfl⟩

/-- Isaiah 7:15 (Pym 33, 1557). -/
def v0_142 : VerseOf .Hebrew := [
    [.Het, .Mem, .Alef, .He],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Dalet, .Ayin, .Tav, .Vav],
    [.Mem, .Alef, .Vav, .Samekh],
    [.Bet, .Resh, .Ayin],
    [.Vav, .Bet, .Het, .Vav, .Resh],
    [.Bet, .Tet, .Vav, .Bet]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 33 ∧ verseTotal .Hebrew v0_142 = 1557 := ⟨rfl, rfl⟩

/-- Isaiah 7:16 (Pym 56, 3574). -/
def v0_143 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.He, .Nun, .Ayin, .Resh],
    [.Mem, .Alef, .Samekh],
    [.Bet, .Resh, .Ayin],
    [.Vav, .Bet, .Het, .Resh],
    [.Bet, .Tet, .Vav, .Bet],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Qof, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .He]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 56 ∧ verseTotal .Hebrew v0_143 = 3574 := ⟨rfl, rfl⟩

/-- Isaiah 7:17 (Pym 70, 3498). -/
def v0_144 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Mem, .Yod, .Vav, .MemFinal],
    [.Samekh, .Vav, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 70 ∧ verseTotal .Hebrew v0_144 = 3498 := ⟨rfl, rfl⟩

/-- Isaiah 7:18 (Pym 59, 3637). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Shin, .Resh, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Zayin, .Bet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Tsadi, .He],
    [.Yod, .Alef, .Resh, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Dalet, .Bet, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 59 ∧ verseTotal .Hebrew v0_145 = 3637 := ⟨rfl, rfl⟩

/-- Isaiah 7:19 (Pym 57, 2228). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Vav, .Nun, .Het, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .Yod],
    [.He, .Bet, .Tav, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Qof, .Yod, .Qof, .Yod],
    [.He, .Samekh, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Nun, .Ayin, .Tsadi, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Nun, .He, .Lamed, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 57 ∧ verseTotal .Hebrew v0_146 = 2228 := ⟨rfl, rfl⟩

/-- Isaiah 7:20 (Pym 71, 5469). -/
def v0_147 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Gimel, .Lamed, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Tav, .Ayin, .Resh],
    [.He, .Shin, .Kaf, .Yod, .Resh, .He],
    [.Bet, .Ayin, .Bet, .Resh, .Yod],
    [.Nun, .He, .Resh],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Shin, .Ayin, .Resh],
    [.He, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Tav, .Samekh, .Pe, .He]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 71 ∧ verseTotal .Hebrew v0_147 = 5469 := ⟨rfl, rfl⟩

/-- Isaiah 7:21 (Pym 33, 2107). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Gimel, .Lamed, .Tav],
    [.Bet, .Qof, .Resh],
    [.Vav, .Shin, .Tav, .Yod],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 33 ∧ verseTotal .Hebrew v0_148 = 2107 := ⟨rfl, rfl⟩

/-- Isaiah 7:22 (Pym 51, 2967). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Resh, .Bet],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Het, .Lamed, .Bet],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Het, .Mem, .Alef, .He],
    [.Kaf, .Yod],
    [.Het, .Mem, .Alef, .He],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 51 ∧ verseTotal .Hebrew v0_149 = 2967 := ⟨rfl, rfl⟩

/-- Isaiah 7:23 (Pym 58, 3111). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Gimel, .Pe, .NunFinal],
    [.Bet, .Alef, .Lamed, .PeFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Shin, .Mem, .Yod, .Resh],
    [.Vav, .Lamed, .Shin, .Yod, .Tav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 58 ∧ verseTotal .Hebrew v0_150 = 3111 := ⟨rfl, rfl⟩

/-- Isaiah 7:24 (Pym 37, 3384). -/
def v0_151 : VerseOf .Hebrew := [
    [.Bet, .Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Bet, .Qof, .Shin, .Tav],
    [.Yod, .Bet, .Vav, .Alef],
    [.Shin, .Mem, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Yod, .Resh],
    [.Vav, .Shin, .Yod, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 37 ∧ verseTotal .Hebrew v0_151 = 3384 := ⟨rfl, rfl⟩

/-- Isaiah 7:25 (Pym 63, 5756). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Ayin, .Dalet, .Resh],
    [.Yod, .Ayin, .Dalet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Shin, .Mem, .He],
    [.Yod, .Resh, .Alef, .Tav],
    [.Shin, .Mem, .Yod, .Resh],
    [.Vav, .Shin, .Yod, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Mem, .Shin, .Lamed, .Het],
    [.Shin, .Vav, .Resh],
    [.Vav, .Lamed, .Mem, .Resh, .Mem, .Samekh],
    [.Shin, .He]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 63 ∧ verseTotal .Hebrew v0_152 = 5756 := ⟨rfl, rfl⟩

/-- Isaiah 8:1 (Pym 52, 2696). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Gimel, .Lamed, .Yod, .Vav, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Het, .Resh, .Tet],
    [.Alef, .Nun, .Vav, .Shin],
    [.Lamed, .Mem, .He, .Resh],
    [.Shin, .Lamed, .Lamed],
    [.Het, .Shin],
    [.Bet, .Zayin]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 52 ∧ verseTotal .Hebrew v0_153 = 2696 := ⟨rfl, rfl⟩

/-- Isaiah 8:2 (Pym 47, 2114). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Yod, .Dalet, .He],
    [.Lamed, .Yod],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Bet, .Resh, .Kaf, .Yod, .He, .Vav]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 47 ∧ verseTotal .Hebrew v0_154 = 2114 := ⟨rfl, rfl⟩

/-- Isaiah 8:3 (Pym 51, 3409). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .He],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Mem, .He, .Resh],
    [.Shin, .Lamed, .Lamed],
    [.Het, .Shin],
    [.Bet, .Zayin]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 51 ∧ verseTotal .Hebrew v0_155 = 3409 := ⟨rfl, rfl⟩

/-- Isaiah 8:4 (Pym 57, 4395). -/
def v0_156 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.He, .Nun, .Ayin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Mem, .Yod],
    [.Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Het, .Yod, .Lamed],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 57 ∧ verseTotal .Hebrew v0_156 = 4395 := ⟨rfl, rfl⟩

/-- Isaiah 8:5 (Pym 21, 780). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 21 ∧ verseTotal .Hebrew v0_157 = 780 := ⟨rfl, rfl⟩

/-- Isaiah 8:6 (Pym 51, 3089). -/
def v0_158 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Shin, .Lamed, .Het],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef, .Tet],
    [.Vav, .Mem, .Shin, .Vav, .Shin],
    [.Alef, .Tav],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Vav, .Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 51 ∧ verseTotal .Hebrew v0_158 = 3089 := ⟨rfl, rfl⟩

/-- Isaiah 8:7 (Pym 88, 4367). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Nun, .He, .Resh],
    [.He, .Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Vav, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Pe, .Yod, .Qof, .Yod, .Vav],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Dalet, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 88 ∧ verseTotal .Hebrew v0_159 = 4367 := ⟨rfl, rfl⟩

/-- Isaiah 8:8 (Pym 56, 2723). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .PeFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Tet, .PeFinal],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Tsadi, .Vav, .Alef, .Resh],
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Tet, .Vav, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .Vav],
    [.Mem, .Lamed, .Alef],
    [.Resh, .Het, .Bet],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Alef, .Lamed]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 56 ∧ verseTotal .Hebrew v0_160 = 2723 := ⟨rfl, rfl⟩

/-- Isaiah 8:9 (Pym 48, 3718). -/
def v0_161 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Tav, .Vav],
    [.Vav, .He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Resh, .Het, .Qof, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Tav, .Alef, .Zayin, .Resh, .Vav],
    [.Vav, .Het, .Tav, .Vav],
    [.He, .Tav, .Alef, .Zayin, .Resh, .Vav],
    [.Vav, .Het, .Tav, .Vav]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 48 ∧ verseTotal .Hebrew v0_161 = 3718 := ⟨rfl, rfl⟩

/-- Isaiah 8:10 (Pym 32, 1855). -/
def v0_162 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Vav],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Tav, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Alef, .Lamed]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 32 ∧ verseTotal .Hebrew v0_162 = 1855 := ⟨rfl, rfl⟩

/-- Isaiah 8:11 (Pym 46, 2372). -/
def v0_163 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Het, .Zayin, .Qof, .Tav],
    [.He, .Yod, .Dalet],
    [.Vav, .Yod, .Samekh, .Resh, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 46 ∧ verseTotal .Hebrew v0_163 = 2372 := ⟨rfl, rfl⟩

/-- Isaiah 8:12 (Pym 54, 5013). -/
def v0_164 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Resh, .Vav, .NunFinal],
    [.Qof, .Shin, .Resh],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Qof, .Shin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Vav, .Resh, .Alef, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Resh, .Yod, .Tsadi, .Vav]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 54 ∧ verseTotal .Hebrew v0_164 = 5013 := ⟨rfl, rfl⟩

/-- Isaiah 8:13 (Pym 40, 2956). -/
def v0_165 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Tav, .Vav],
    [.Tav, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Vav, .Resh, .Alef, .Kaf, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Resh, .Tsadi, .Kaf, .MemFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 40 ∧ verseTotal .Hebrew v0_165 = 2956 := ⟨rfl, rfl⟩

/-- Isaiah 8:14 (Pym 59, 4327). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Mem, .Qof, .Dalet, .Shin],
    [.Vav, .Lamed, .Alef, .Bet, .NunFinal],
    [.Nun, .Gimel, .PeFinal],
    [.Vav, .Lamed, .Tsadi, .Vav, .Resh],
    [.Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Bet, .Tav, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Het],
    [.Vav, .Lamed, .Mem, .Vav, .Qof, .Shin],
    [.Lamed, .Yod, .Vav, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 59 ∧ verseTotal .Hebrew v0_166 = 4327 := ⟨rfl, rfl⟩

/-- Isaiah 8:15 (Pym 34, 1976). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Nun, .Shin, .Bet, .Resh, .Vav],
    [.Vav, .Nun, .Vav, .Qof, .Shin, .Vav],
    [.Vav, .Nun, .Lamed, .Kaf, .Dalet, .Vav]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 34 ∧ verseTotal .Hebrew v0_167 = 1976 := ⟨rfl, rfl⟩

/-- Isaiah 8:16 (Pym 21, 1932). -/
def v0_168 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Resh],
    [.Tav, .Ayin, .Vav, .Dalet, .He],
    [.Het, .Tav, .Vav, .MemFinal],
    [.Tav, .Vav, .Resh, .He],
    [.Bet, .Lamed, .Mem, .Dalet, .Yod]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 21 ∧ verseTotal .Hebrew v0_168 = 1932 := ⟨rfl, rfl⟩

/-- Isaiah 8:17 (Pym 37, 2573). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Het, .Kaf, .Yod, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Mem, .Samekh, .Tav, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Qof, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Vav]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 37 ∧ verseTotal .Hebrew v0_169 = 2573 := ⟨rfl, rfl⟩

/-- Isaiah 8:18 (Pym 68, 4718). -/
def v0_170 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Mem, .Vav, .Pe, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Shin, .Kaf, .NunFinal],
    [.Bet, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 68 ∧ verseTotal .Hebrew v0_170 = 4718 := ⟨rfl, rfl⟩

/-- Isaiah 8:19 (Pym 81, 3543). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Yod, .Dalet, .Ayin, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Tsadi, .Pe, .Tsadi, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He, .Gimel, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Yod, .Dalet, .Resh, .Shin],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 81 ∧ verseTotal .Hebrew v0_171 = 3543 := ⟨rfl, rfl⟩

/-- Isaiah 8:20 (Pym 39, 2840). -/
def v0_172 : VerseOf .Hebrew := [
    [.Lamed, .Tav, .Vav, .Resh, .He],
    [.Vav, .Lamed, .Tav, .Ayin, .Vav, .Dalet, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Shin, .Het, .Resh]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 39 ∧ verseTotal .Hebrew v0_172 = 2840 := ⟨rfl, rfl⟩

/-- Isaiah 8:21 (Pym 55, 2677). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Bet, .He],
    [.Nun, .Qof, .Shin, .He],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Ayin, .Bet],
    [.Vav, .He, .Tav, .Qof, .Tsadi, .PeFinal],
    [.Vav, .Qof, .Lamed, .Lamed],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Bet, .Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Pe, .Nun, .He],
    [.Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 55 ∧ verseTotal .Hebrew v0_173 = 2677 := ⟨rfl, rfl⟩

/-- Isaiah 8:22 (Pym 39, 1680). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Bet, .Yod, .Tet],
    [.Vav, .He, .Nun, .He],
    [.Tsadi, .Resh, .He],
    [.Vav, .Het, .Shin, .Kaf, .He],
    [.Mem, .Ayin, .Vav, .PeFinal],
    [.Tsadi, .Vav, .Qof, .He],
    [.Vav, .Alef, .Pe, .Lamed, .He],
    [.Mem, .Nun, .Dalet, .Het]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 39 ∧ verseTotal .Hebrew v0_174 = 1680 := ⟨rfl, rfl⟩

/-- Isaiah 8:23 (Pym 84, 4783). -/
def v0_175 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Vav, .Ayin, .PeFinal],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Mem, .Vav, .Tsadi, .Qof],
    [.Lamed, .He],
    [.Kaf, .Ayin, .Tav],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.He, .Qof, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Resh, .Tsadi, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.He, .Kaf, .Bet, .Yod, .Dalet],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Gimel, .Lamed, .Yod, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 84 ∧ verseTotal .Hebrew v0_175 = 4783 := ⟨rfl, rfl⟩

/-- Isaiah 9:1 (Pym 47, 2613). -/
def v0_176 : VerseOf .Hebrew := [
    [.He, .Ayin, .MemFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Resh, .Alef, .Vav],
    [.Alef, .Vav, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Alef, .Vav, .Resh],
    [.Nun, .Gimel, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 47 ∧ verseTotal .Hebrew v0_176 = 2613 := ⟨rfl, rfl⟩

/-- Isaiah 9:2 (Pym 57, 4306). -/
def v0_177 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .Yod, .Tav],
    [.He, .Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Lamed, .Tav],
    [.He, .Shin, .Mem, .Het, .He],
    [.Shin, .Mem, .Het, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Shin, .Mem, .Het, .Tav],
    [.Bet, .Qof, .Tsadi, .Yod, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Yod, .Lamed, .Vav],
    [.Bet, .Het, .Lamed, .Qof, .MemFinal],
    [.Shin, .Lamed, .Lamed]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 57 ∧ verseTotal .Hebrew v0_177 = 4306 := ⟨rfl, rfl⟩

/-- Isaiah 9:3 (Pym 41, 3126). -/
def v0_178 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Lamed],
    [.Samekh, .Bet, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tet, .He],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Shin, .Bet, .Tet],
    [.He, .Nun, .Gimel, .Shin],
    [.Bet, .Vav],
    [.He, .Het, .Tav, .Tav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 41 ∧ verseTotal .Hebrew v0_178 = 3126 := ⟨rfl, rfl⟩

/-- Isaiah 9:4 (Pym 48, 3304). -/
def v0_179 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Samekh, .Alef, .Vav, .NunFinal],
    [.Samekh, .Alef, .NunFinal],
    [.Bet, .Resh, .Ayin, .Shin],
    [.Vav, .Shin, .Mem, .Lamed, .He],
    [.Mem, .Gimel, .Vav, .Lamed, .Lamed, .He],
    [.Bet, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Shin, .Resh, .Pe, .He],
    [.Mem, .Alef, .Kaf, .Lamed, .Tav],
    [.Alef, .Shin]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 48 ∧ verseTotal .Hebrew v0_179 = 3304 := ⟨rfl, rfl⟩

/-- Isaiah 9:5 (Pym 66, 4434). -/
def v0_180 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet],
    [.Yod, .Lamed, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Shin, .Resh, .He],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Pe, .Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .TsadiFinal],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Alef, .Bet, .Yod],
    [.Ayin, .Dalet],
    [.Shin, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 66 ∧ verseTotal .Hebrew v0_180 = 4434 := ⟨rfl, rfl⟩

/-- Isaiah 9:6 (Pym 94, 6661). -/
def v0_181 : VerseOf .Hebrew := [
    [.Lamed, .MemFinal, .Resh, .Bet, .He],
    [.He, .Mem, .Shin, .Resh, .He],
    [.Vav, .Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Qof, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.Lamed, .He, .Kaf, .Yod, .NunFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Lamed, .Samekh, .Ayin, .Dalet, .He],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Qof, .Nun, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 94 ∧ verseTotal .Hebrew v0_181 = 6661 := ⟨rfl, rfl⟩

/-- Isaiah 9:7 (Pym 25, 1502). -/
def v0_182 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 25 ∧ verseTotal .Hebrew v0_182 = 1502 := ⟨rfl, rfl⟩

/-- Isaiah 9:8 (Pym 43, 1885). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Bet],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Bet, .Gimel, .Alef, .Vav, .He],
    [.Vav, .Bet, .Gimel, .Dalet, .Lamed],
    [.Lamed, .Bet, .Bet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 43 ∧ verseTotal .Hebrew v0_183 = 1885 := ⟨rfl, rfl⟩

/-- Isaiah 9:9 (Pym 38, 1846). -/
def v0_184 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Gimel, .Zayin, .Yod, .Tav],
    [.Nun, .Bet, .Nun, .He],
    [.Shin, .Qof, .Mem, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Ayin, .Vav],
    [.Vav, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Nun, .Het, .Lamed, .Yod, .PeFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 38 ∧ verseTotal .Hebrew v0_184 = 1846 := ⟨rfl, rfl⟩

/-- Isaiah 9:10 (Pym 35, 2120). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Gimel, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Tsadi, .Resh, .Yod],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Yod, .Samekh, .Kaf, .Samekh, .KafFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 35 ∧ verseTotal .Hebrew v0_185 = 2120 := ⟨rfl, rfl⟩

/-- Isaiah 9:11 (Pym 62, 3764). -/
def v0_186 : VerseOf .Hebrew := [
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Pe, .He],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Tet, .Vav, .Yod, .He]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 62 ∧ verseTotal .Hebrew v0_186 = 3764 := ⟨rfl, rfl⟩

/-- Isaiah 9:12 (Pym 33, 2077). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Ayin, .Dalet],
    [.He, .Mem, .Kaf, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Vav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 33 ∧ verseTotal .Hebrew v0_187 = 2077 := ⟨rfl, rfl⟩

/-- Isaiah 9:13 (Pym 37, 2089). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Vav, .Zayin, .Nun, .Bet],
    [.Kaf, .Pe, .He],
    [.Vav, .Alef, .Gimel, .Mem, .Vav, .NunFinal],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 37 ∧ verseTotal .Hebrew v0_188 = 2089 := ⟨rfl, rfl⟩

/-- Isaiah 9:14 (Pym 38, 2214). -/
def v0_189 : VerseOf .Hebrew := [
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Nun, .Shin, .Vav, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Nun, .Bet, .Yod, .Alef],
    [.Mem, .Vav, .Resh, .He],
    [.Shin, .Qof, .Resh],
    [.He, .Vav, .Alef],
    [.He, .Zayin, .Nun, .Bet]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 38 ∧ verseTotal .Hebrew v0_189 = 2214 := ⟨rfl, rfl⟩

/-- Isaiah 9:15 (Pym 34, 2035). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Alef, .Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Tav, .Ayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Shin, .Resh, .Yod, .Vav],
    [.Mem, .Bet, .Lamed, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 34 ∧ verseTotal .Hebrew v0_190 = 2035 := ⟨rfl, rfl⟩

/-- Isaiah 9:16 (Pym 95, 5102). -/
def v0_191 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Het, .Vav, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Mem, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Mem, .Nun, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Vav],
    [.Het, .Nun, .PeFinal],
    [.Vav, .Mem, .Resh, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Pe, .He],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Bet, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Tet, .Vav, .Yod, .He]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 95 ∧ verseTotal .Hebrew v0_191 = 5102 := ⟨rfl, rfl⟩

/-- Isaiah 9:17 (Pym 52, 5470). -/
def v0_192 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Resh, .He],
    [.Kaf, .Alef, .Shin],
    [.Resh, .Shin, .Ayin, .He],
    [.Shin, .Mem, .Yod, .Resh],
    [.Vav, .Shin, .Yod, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Tav, .Tsadi, .Tav],
    [.Bet, .Samekh, .Bet, .Kaf, .Yod],
    [.He, .Yod, .Ayin, .Resh],
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Kaf, .Vav],
    [.Gimel, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .NunFinal]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 52 ∧ verseTotal .Hebrew v0_192 = 5470 := ⟨rfl, rfl⟩

/-- Isaiah 9:18 (Pym 52, 3500). -/
def v0_193 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Nun, .Ayin, .Tav, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Mem, .Alef, .Kaf, .Lamed, .Tav],
    [.Alef, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Het, .Mem, .Lamed, .Vav]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 52 ∧ verseTotal .Hebrew v0_193 = 3500 := ⟨rfl, rfl⟩

/-- Isaiah 9:19 (Pym 49, 2836). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Zayin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Resh],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 49 ∧ verseTotal .Hebrew v0_194 = 2836 := ⟨rfl, rfl⟩

/-- Isaiah 9:20 (Pym 62, 3534). -/
def v0_195 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.He, .Mem, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Tet, .Vav, .Yod, .He]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 62 ∧ verseTotal .Hebrew v0_195 = 3534 := ⟨rfl, rfl⟩

/-- Isaiah 10:1 (Pym 30, 1645). -/
def v0_196 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Het, .Qof, .Qof, .Yod, .MemFinal],
    [.Het, .Qof, .Qof, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Mem, .Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Mem, .Lamed],
    [.Kaf, .Tav, .Bet, .Vav]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 30 ∧ verseTotal .Hebrew v0_196 = 1645 := ⟨rfl, rfl⟩

/-- Isaiah 10:2 (Pym 57, 3719). -/
def v0_197 : VerseOf .Hebrew := [
    [.Lamed, .He, .Tet, .Vav, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Zayin, .Lamed],
    [.Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Shin, .Lamed, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Bet, .Zayin, .Vav]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 57 ∧ verseTotal .Hebrew v0_197 = 3719 := ⟨rfl, rfl⟩

/-- Isaiah 10:3 (Pym 59, 3870). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Pe, .Qof, .Dalet, .He],
    [.Vav, .Lamed, .Shin, .Vav, .Alef, .He],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Tav, .Nun, .Vav, .Samekh, .Vav],
    [.Lamed, .Ayin, .Zayin, .Resh, .He],
    [.Vav, .Alef, .Nun, .He],
    [.Tav, .Ayin, .Zayin, .Bet, .Vav],
    [.Kaf, .Bet, .Vav, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 59 ∧ verseTotal .Hebrew v0_198 = 3870 := ⟨rfl, rfl⟩

/-- Isaiah 10:4 (Pym 53, 4081). -/
def v0_199 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Tav, .Yod],
    [.Kaf, .Resh, .Ayin],
    [.Tav, .Het, .Tav],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Vav, .Tav, .Het, .Tav],
    [.He, .Resh, .Vav, .Gimel, .Yod, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Tet, .Vav, .Yod, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 53 ∧ verseTotal .Hebrew v0_199 = 4081 := ⟨rfl, rfl⟩

/-- Isaiah 10:5 (Pym 28, 1185). -/
def v0_200 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Shin, .Bet, .Tet],
    [.Alef, .Pe, .Yod],
    [.Vav, .Mem, .Tet, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Zayin, .Ayin, .Mem, .Yod]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 28 ∧ verseTotal .Hebrew v0_200 = 1185 := ⟨rfl, rfl⟩

/-- Isaiah 10:6 (Pym 60, 3919). -/
def v0_201 : VerseOf .Hebrew := [
    [.Bet, .Gimel, .Vav, .Yod],
    [.Het, .Nun, .PeFinal],
    [.Alef, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tsadi, .Vav, .Nun, .Vav],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Shin, .Lamed, .Lamed],
    [.Vav, .Lamed, .Bet, .Zayin],
    [.Bet, .Zayin],
    [.Vav, .Lamed, .Shin, .Yod, .Mem, .Vav],
    [.Mem, .Resh, .Mem, .Samekh],
    [.Kaf, .Het, .Mem, .Resh],
    [.Het, .Vav, .Tsadi, .Vav, .Tav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 60 ∧ verseTotal .Hebrew v0_201 = 3919 := ⟨rfl, rfl⟩

/-- Isaiah 10:7 (Pym 54, 1986). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Yod, .Dalet, .Mem, .He],
    [.Vav, .Lamed, .Bet, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Yod, .Het, .Shin, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Bet, .Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Ayin, .Tet]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 54 ∧ verseTotal .Hebrew v0_202 = 1986 := ⟨rfl, rfl⟩

/-- Isaiah 10:8 (Pym 21, 995). -/
def v0_203 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Alef],
    [.Shin, .Resh, .Yod],
    [.Yod, .Het, .Dalet, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 21 ∧ verseTotal .Hebrew v0_203 = 995 := ⟨rfl, rfl⟩

/-- Isaiah 10:9 (Pym 40, 2709). -/
def v0_204 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Kaf, .Kaf, .Resh, .Kaf, .Mem, .Yod, .Shin],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Alef, .Resh, .Pe, .Dalet],
    [.Het, .Mem, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Dalet, .Mem, .Shin, .Qof],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 40 ∧ verseTotal .Hebrew v0_204 = 2709 := ⟨rfl, rfl⟩

/-- Isaiah 10:10 (Pym 44, 2826). -/
def v0_205 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef, .He],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.He, .Alef, .Lamed, .Yod, .Lamed],
    [.Vav, .Pe, .Samekh, .Yod, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 44 ∧ verseTotal .Hebrew v0_205 = 2826 := ⟨rfl, rfl⟩

/-- Isaiah 10:11 (Pym 46, 3370). -/
def v0_206 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Yod, .Lamed, .Yod, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Tsadi, .Bet, .Yod, .He]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 46 ∧ verseTotal .Hebrew v0_206 = 3370 := ⟨rfl, rfl⟩

/-- Isaiah 10:12 (Pym 76, 4944). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Tsadi, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Bet, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.Lamed, .Bet, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Resh, .Vav, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 76 ∧ verseTotal .Hebrew v0_207 = 4944 := ⟨rfl, rfl⟩

/-- Isaiah 10:13 (Pym 76, 5816). -/
def v0_208 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Bet, .Kaf, .Het],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Kaf, .Mem, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Nun, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Samekh, .Yod, .Resh],
    [.Gimel, .Bet, .Vav, .Lamed, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .Yod, .Dalet, .Tav, .Yod, .He, .MemFinal],
    [.Shin, .Vav, .Shin, .Tav, .Yod],
    [.Vav, .Alef, .Vav, .Resh, .Yod, .Dalet],
    [.Kaf, .Alef, .Bet, .Yod, .Resh],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 76 ∧ verseTotal .Hebrew v0_208 = 5816 := ⟨rfl, rfl⟩

/-- Isaiah 10:14 (Pym 73, 3653). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Tsadi, .Alef],
    [.Kaf, .Qof, .NunFinal],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Het, .Yod, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Alef, .Samekh, .PeFinal],
    [.Bet, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Samekh, .Pe, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Nun, .Dalet, .Dalet],
    [.Kaf, .Nun, .PeFinal],
    [.Vav, .Pe, .Tsadi, .He],
    [.Pe, .He],
    [.Vav, .Mem, .Tsadi, .Pe, .Tsadi, .PeFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 73 ∧ verseTotal .Hebrew v0_209 = 3653 := ⟨rfl, rfl⟩

/-- Isaiah 10:15 (Pym 67, 4208). -/
def v0_210 : VerseOf .Hebrew := [
    [.He, .Yod, .Tav, .Pe, .Alef, .Resh],
    [.He, .Gimel, .Resh, .Zayin, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Tsadi, .Bet],
    [.Bet, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Tav, .Gimel, .Dalet, .Lamed],
    [.He, .Mem, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Nun, .Yod, .Pe, .Vav],
    [.Kaf, .He, .Nun, .Yod, .PeFinal],
    [.Shin, .Bet, .Tet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Resh, .Yod, .Mem, .Yod, .Vav],
    [.Kaf, .He, .Resh, .Yod, .MemFinal],
    [.Mem, .Tet, .He],
    [.Lamed, .Alef],
    [.Ayin, .TsadiFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 67 ∧ verseTotal .Hebrew v0_210 = 4208 := ⟨rfl, rfl⟩

/-- Isaiah 10:16 (Pym 53, 3265). -/
def v0_211 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Shin, .Lamed, .Het],
    [.He, .Alef, .Dalet, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Mem, .Shin, .Mem, .Nun, .Yod, .Vav],
    [.Resh, .Zayin, .Vav, .NunFinal],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Bet, .Dalet, .Vav],
    [.Yod, .Qof, .Dalet],
    [.Yod, .Qof, .Dalet],
    [.Kaf, .Yod, .Qof, .Vav, .Dalet],
    [.Alef, .Shin]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 53 ∧ verseTotal .Hebrew v0_211 = 3265 := ⟨rfl, rfl⟩

/-- Isaiah 10:17 (Pym 53, 3293). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Shin],
    [.Vav, .Qof, .Dalet, .Vav, .Shin, .Vav],
    [.Lamed, .Lamed, .He, .Bet, .He],
    [.Vav, .Bet, .Ayin, .Resh, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Shin, .Yod, .Tav, .Vav],
    [.Vav, .Shin, .Mem, .Yod, .Resh, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 53 ∧ verseTotal .Hebrew v0_212 = 3293 := ⟨rfl, rfl⟩

/-- Isaiah 10:18 (Pym 40, 2119). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .Ayin, .Resh, .Vav],
    [.Vav, .Kaf, .Resh, .Mem, .Lamed, .Vav],
    [.Mem, .Nun, .Pe, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Shin, .Resh],
    [.Yod, .Kaf, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Mem, .Samekh, .Samekh],
    [.Nun, .Samekh, .Samekh]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 40 ∧ verseTotal .Hebrew v0_213 = 2119 := ⟨rfl, rfl⟩

/-- Isaiah 10:19 (Pym 27, 2162). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.Ayin, .TsadiFinal],
    [.Yod, .Ayin, .Resh, .Vav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Yod, .He, .Yod, .Vav],
    [.Vav, .Nun, .Ayin, .Resh],
    [.Yod, .Kaf, .Tav, .Bet, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 27 ∧ verseTotal .Hebrew v0_214 = 2162 := ⟨rfl, rfl⟩

/-- Isaiah 10:20 (Pym 78, 5171). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Alef, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Pe, .Lamed, .Yod, .Tet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .He, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Kaf, .He, .Vav],
    [.Vav, .Nun, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Mem, .Tav]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 78 ∧ verseTotal .Hebrew v0_215 = 5171 := ⟨rfl, rfl⟩

/-- Isaiah 10:21 (Pym 22, 1775). -/
def v0_216 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Resh],
    [.Yod, .Shin, .Vav, .Bet],
    [.Shin, .Alef, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 22 ∧ verseTotal .Hebrew v0_216 = 1775 := ⟨rfl, rfl⟩

/-- Isaiah 10:22 (Pym 49, 2732). -/
def v0_217 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Het, .Vav, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Shin, .Alef, .Resh],
    [.Yod, .Shin, .Vav, .Bet],
    [.Bet, .Vav],
    [.Kaf, .Lamed, .Yod, .Vav, .NunFinal],
    [.Het, .Resh, .Vav, .TsadiFinal],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 49 ∧ verseTotal .Hebrew v0_217 = 2732 := ⟨rfl, rfl⟩

/-- Isaiah 10:23 (Pym 37, 2059). -/
def v0_218 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .He],
    [.Vav, .Nun, .Het, .Resh, .Tsadi, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 37 ∧ verseTotal .Hebrew v0_218 = 2059 := ⟨rfl, rfl⟩

/-- Isaiah 10:24 (Pym 71, 4214). -/
def v0_219 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Bet],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Alef, .Shin, .Vav, .Resh],
    [.Bet, .Shin, .Bet, .Tet],
    [.Yod, .Kaf, .Kaf, .He],
    [.Vav, .Mem, .Tet, .He, .Vav],
    [.Yod, .Shin, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 71 ∧ verseTotal .Hebrew v0_219 = 4214 := ⟨rfl, rfl⟩

/-- Isaiah 10:25 (Pym 31, 1803). -/
def v0_220 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Zayin, .Ayin, .Resh],
    [.Vav, .Kaf, .Lamed, .He],
    [.Zayin, .Ayin, .MemFinal],
    [.Vav, .Alef, .Pe, .Yod],
    [.Ayin, .Lamed],
    [.Tav, .Bet, .Lamed, .Yod, .Tav, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 31 ∧ verseTotal .Hebrew v0_220 = 1803 := ⟨rfl, rfl⟩

/-- Isaiah 10:26 (Pym 61, 3788). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Resh, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Tet],
    [.Kaf, .Mem, .Kaf, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Bet, .Tsadi, .Vav, .Resh],
    [.Ayin, .Vav, .Resh, .Bet],
    [.Vav, .Mem, .Tet, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 61 ∧ verseTotal .Hebrew v0_221 = 3788 := ⟨rfl, rfl⟩

/-- Isaiah 10:27 (Pym 52, 2280). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Samekh, .Bet, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .KafFinal],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Vav, .Het, .Bet, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 52 ∧ verseTotal .Hebrew v0_222 = 2280 := ⟨rfl, rfl⟩

/-- Isaiah 10:28 (Pym 30, 1856). -/
def v0_223 : VerseOf .Hebrew := [
    [.Bet, .Alef],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Mem, .Gimel, .Resh, .Vav, .NunFinal],
    [.Lamed, .Mem, .Kaf, .Mem, .Shin],
    [.Yod, .Pe, .Qof, .Yod, .Dalet],
    [.Kaf, .Lamed, .Yod, .Vav]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 30 ∧ verseTotal .Hebrew v0_223 = 1856 := ⟨rfl, rfl⟩

/-- Isaiah 10:29 (Pym 38, 2276). -/
def v0_224 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Vav],
    [.Mem, .Ayin, .Bet, .Resh, .He],
    [.Gimel, .Bet, .Ayin],
    [.Mem, .Lamed, .Vav, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Het, .Resh, .Dalet, .He],
    [.He, .Resh, .Mem, .He],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Samekh, .He]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 38 ∧ verseTotal .Hebrew v0_224 = 2276 := ⟨rfl, rfl⟩

/-- Isaiah 10:30 (Pym 33, 2609). -/
def v0_225 : VerseOf .Hebrew := [
    [.Tsadi, .He, .Lamed, .Yod],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Bet, .Tav],
    [.Gimel, .Lamed, .Yod, .MemFinal],
    [.He, .Qof, .Shin, .Yod, .Bet, .Yod],
    [.Lamed, .Yod, .Shin, .He],
    [.Ayin, .Nun, .Yod, .He],
    [.Ayin, .Nun, .Tav, .Vav, .Tav]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 33 ∧ verseTotal .Hebrew v0_225 = 2609 := ⟨rfl, rfl⟩

/-- Isaiah 10:31 (Pym 23, 682). -/
def v0_226 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Dalet, .He],
    [.Mem, .Dalet, .Mem, .Nun, .He],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Gimel, .Bet, .Yod, .MemFinal],
    [.He, .Ayin, .Yod, .Zayin, .Vav]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 23 ∧ verseTotal .Hebrew v0_226 = 682 := ⟨rfl, rfl⟩

/-- Isaiah 10:32 (Pym 40, 2413). -/
def v0_227 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Nun, .Bet],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Yod, .Nun, .Pe, .PeFinal],
    [.Yod, .Dalet, .Vav],
    [.He, .Resh],
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 40 ∧ verseTotal .Hebrew v0_227 = 2413 := ⟨rfl, rfl⟩

/-- Isaiah 10:33 (Pym 58, 2636). -/
def v0_228 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Alef, .Dalet, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Samekh, .Ayin, .PeFinal],
    [.Pe, .Alef, .Resh, .He],
    [.Bet, .Mem, .Ayin, .Resh, .Tsadi, .He],
    [.Vav, .Resh, .Mem, .Yod],
    [.He, .Qof, .Vav, .Mem, .He],
    [.Gimel, .Dalet, .Vav, .Ayin, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Bet, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Pe, .Lamed, .Vav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 58 ∧ verseTotal .Hebrew v0_228 = 2636 := ⟨rfl, rfl⟩

/-- Isaiah 10:34 (Pym 33, 1346). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .PeFinal],
    [.Samekh, .Bet, .Kaf, .Yod],
    [.He, .Yod, .Ayin, .Resh],
    [.Bet, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Bet, .Alef, .Dalet, .Yod, .Resh],
    [.Yod, .Pe, .Vav, .Lamed]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 33 ∧ verseTotal .Hebrew v0_229 = 1346 := ⟨rfl, rfl⟩

/-- Isaiah 11:1 (Pym 28, 2261). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Het, .Tet, .Resh],
    [.Mem, .Gimel, .Zayin, .Ayin],
    [.Yod, .Shin, .Yod],
    [.Vav, .Nun, .Tsadi, .Resh],
    [.Mem, .Shin, .Resh, .Shin, .Yod, .Vav],
    [.Yod, .Pe, .Resh, .He]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 28 ∧ verseTotal .Hebrew v0_230 = 2261 := ⟨rfl, rfl⟩

/-- Isaiah 11:2 (Pym 54, 2717). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Vav, .Het],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Bet, .Yod, .Nun, .He],
    [.Resh, .Vav, .Het],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Resh, .Vav, .Het],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 54 ∧ verseTotal .Hebrew v0_231 = 2717 := ⟨rfl, rfl⟩

/-- Isaiah 11:3 (Pym 51, 2383). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Yod, .Het, .Vav],
    [.Bet, .Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Mem, .Resh, .Alef, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Shin, .Pe, .Vav, .Tet],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Mem, .Shin, .Mem, .Ayin],
    [.Alef, .Zayin, .Nun, .Yod, .Vav],
    [.Yod, .Vav, .Kaf, .Yod, .Het]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 51 ∧ verseTotal .Hebrew v0_232 = 2383 := ⟨rfl, rfl⟩

/-- Isaiah 11:4 (Pym 63, 4529). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Tet],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Kaf, .Yod, .Het],
    [.Bet, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.Lamed, .Ayin, .Nun, .Vav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Kaf, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Shin, .Bet, .Tet],
    [.Pe, .Yod, .Vav],
    [.Vav, .Bet, .Resh, .Vav, .Het],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Yod, .Mem, .Yod, .Tav],
    [.Resh, .Shin, .Ayin]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 63 ∧ verseTotal .Hebrew v0_233 = 4529 := ⟨rfl, rfl⟩

/-- Isaiah 11:5 (Pym 32, 1411). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Tsadi, .Dalet, .Qof],
    [.Alef, .Zayin, .Vav, .Resh],
    [.Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .He, .Alef, .Mem, .Vav, .Nun, .He],
    [.Alef, .Zayin, .Vav, .Resh],
    [.Het, .Lamed, .Tsadi, .Yod, .Vav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 32 ∧ verseTotal .Hebrew v0_234 = 1411 := ⟨rfl, rfl⟩

/-- Isaiah 11:6 (Pym 54, 2671). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Resh],
    [.Zayin, .Alef, .Bet],
    [.Ayin, .MemFinal],
    [.Kaf, .Bet, .Shin],
    [.Vav, .Nun, .Mem, .Resh],
    [.Ayin, .MemFinal],
    [.Gimel, .Dalet, .Yod],
    [.Yod, .Resh, .Bet, .TsadiFinal],
    [.Vav, .Ayin, .Gimel, .Lamed],
    [.Vav, .Kaf, .Pe, .Yod, .Resh],
    [.Vav, .Mem, .Resh, .Yod, .Alef],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Nun, .Ayin, .Resh],
    [.Qof, .Tet, .NunFinal],
    [.Nun, .He, .Gimel],
    [.Bet, .MemFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 54 ∧ verseTotal .Hebrew v0_235 = 2671 := ⟨rfl, rfl⟩

/-- Isaiah 11:7 (Pym 44, 2540). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .He],
    [.Vav, .Dalet, .Bet],
    [.Tav, .Resh, .Ayin, .Yod, .Nun, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.Yod, .Resh, .Bet, .Tsadi, .Vav],
    [.Yod, .Lamed, .Dalet, .Yod, .He, .NunFinal],
    [.Vav, .Alef, .Resh, .Yod, .He],
    [.Kaf, .Bet, .Qof, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Tav, .Bet, .NunFinal]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 44 ∧ verseTotal .Hebrew v0_236 = 2540 := ⟨rfl, rfl⟩

/-- Isaiah 11:8 (Pym 40, 2922). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Shin, .Ayin],
    [.Yod, .Vav, .Nun, .Qof],
    [.Ayin, .Lamed],
    [.Het, .Resh],
    [.Pe, .Tav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Alef, .Vav, .Resh, .Tav],
    [.Tsadi, .Pe, .Ayin, .Vav, .Nun, .Yod],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Dalet, .He]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 40 ∧ verseTotal .Hebrew v0_237 = 2922 := ⟨rfl, rfl⟩

/-- Isaiah 11:9 (Pym 55, 3027). -/
def v0_238 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .Ayin, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .MemFinal],
    [.Mem, .Kaf, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 55 ∧ verseTotal .Hebrew v0_238 = 3027 := ⟨rfl, rfl⟩

/-- Isaiah 11:10 (Pym 58, 3724). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Shin, .Resh, .Shin],
    [.Yod, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Nun, .Samekh],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Dalet, .Resh, .Shin, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 58 ∧ verseTotal .Hebrew v0_239 = 3724 := ⟨rfl, rfl⟩

/-- Isaiah 11:11 (Pym 97, 7343). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Nun, .Yod, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .Qof, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef, .Resh],
    [.Mem, .Alef, .Shin, .Vav, .Resh],
    [.Vav, .Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Pe, .Tav, .Resh, .Vav, .Samekh],
    [.Vav, .Mem, .Kaf, .Vav, .Shin],
    [.Vav, .Mem, .Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Mem, .Shin, .Nun, .Ayin, .Resh],
    [.Vav, .Mem, .Het, .Mem, .Tav],
    [.Vav, .Mem, .Alef, .Yod, .Yod],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 97 ∧ verseTotal .Hebrew v0_240 = 7343 := ⟨rfl, rfl⟩

/-- Isaiah 11:12 (Pym 53, 3345). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef],
    [.Nun, .Samekh],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.Nun, .Dalet, .Het, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Pe, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Qof, .Bet, .TsadiFinal],
    [.Mem, .Alef, .Resh, .Bet, .Ayin],
    [.Kaf, .Nun, .Pe, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 53 ∧ verseTotal .Hebrew v0_241 = 3345 := ⟨rfl, rfl⟩

/-- Isaiah 11:13 (Pym 64, 4378). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Resh, .He],
    [.Qof, .Nun, .Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Resh, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Nun, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 64 ∧ verseTotal .Hebrew v0_242 = 4378 := ⟨rfl, rfl⟩

/-- Isaiah 11:14 (Pym 64, 3907). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Pe, .Vav],
    [.Bet, .Kaf, .Tav, .PeFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.Yod, .Bet, .Zayin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Mem, .Vav, .Alef, .Bet],
    [.Mem, .Shin, .Lamed, .Vav, .Het],
    [.Yod, .Dalet, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Mem, .Shin, .Mem, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 64 ∧ verseTotal .Hebrew v0_243 = 3907 := ⟨rfl, rfl⟩

/-- Isaiah 11:15 (Pym 72, 3419). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Yod, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Nun, .He, .Resh],
    [.Bet, .Ayin, .Yod, .MemFinal],
    [.Resh, .Vav, .Het, .Vav],
    [.Vav, .He, .Kaf, .He, .Vav],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Dalet, .Resh, .Yod, .KafFinal],
    [.Bet, .Nun, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 72 ∧ verseTotal .Hebrew v0_244 = 3419 := ⟨rfl, rfl⟩

/-- Isaiah 11:16 (Pym 59, 5554). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Mem, .Samekh, .Lamed, .He],
    [.Lamed, .Shin, .Alef, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef, .Resh],
    [.Mem, .Alef, .Shin, .Vav, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed, .Tav, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 59 ∧ verseTotal .Hebrew v0_245 = 5554 := ⟨rfl, rfl⟩

/-- Isaiah 12:1 (Pym 42, 2329). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Pe, .Tav],
    [.Bet, .Yod],
    [.Yod, .Shin, .Bet],
    [.Alef, .Pe, .KafFinal],
    [.Vav, .Tav, .Nun, .Het, .Mem, .Nun, .Yod]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 42 ∧ verseTotal .Hebrew v0_246 = 2329 := ⟨rfl, rfl⟩

/-- Isaiah 12:2 (Pym 50, 2340). -/
def v0_247 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Alef, .Bet, .Tet, .Het],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Pe, .Het, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Yod],
    [.Vav, .Zayin, .Mem, .Resh, .Tav],
    [.Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .He]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 50 ∧ verseTotal .Hebrew v0_247 = 2340 := ⟨rfl, rfl⟩

/-- Isaiah 12:3 (Pym 26, 2113). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Bet, .Tav, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Shin, .Vav, .NunFinal],
    [.Mem, .Mem, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Yod, .Shin, .Vav, .Ayin, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 26 ∧ verseTotal .Hebrew v0_248 = 2113 := ⟨rfl, rfl⟩

/-- Isaiah 12:4 (Pym 64, 3292). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .Mem, .Vav],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Vav],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Lamed, .Tav, .Yod, .Vav],
    [.He, .Zayin, .Kaf, .Yod, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Gimel, .Bet],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 64 ∧ verseTotal .Hebrew v0_249 = 3292 := ⟨rfl, rfl⟩

/-- Isaiah 12:5 (Pym 32, 2374). -/
def v0_250 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Resh, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Mem, .Yod, .Dalet, .Ayin, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 32 ∧ verseTotal .Hebrew v0_250 = 2374 := ⟨rfl, rfl⟩

/-- Isaiah 12:6 (Pym 37, 2623). -/
def v0_251 : VerseOf .Hebrew := [
    [.Tsadi, .He, .Lamed, .Yod],
    [.Vav, .Resh, .Nun, .Yod],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 37 ∧ verseTotal .Hebrew v0_251 = 2623 := ⟨rfl, rfl⟩

/-- Isaiah 13:1 (Pym 24, 1486). -/
def v0_252 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Het, .Zayin, .He],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 24 ∧ verseTotal .Hebrew v0_252 = 1486 := ⟨rfl, rfl⟩

/-- Isaiah 13:2 (Pym 46, 2433). -/
def v0_253 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Nun, .Shin, .Pe, .He],
    [.Shin, .Alef, .Vav],
    [.Nun, .Samekh],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Lamed, .He, .MemFinal],
    [.He, .Nun, .Yod, .Pe, .Vav],
    [.Yod, .Dalet],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Pe, .Tav, .Het, .Yod],
    [.Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 46 ∧ verseTotal .Hebrew v0_253 = 2433 := ⟨rfl, rfl⟩

/-- Isaiah 13:3 (Pym 40, 2704). -/
def v0_254 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Gimel, .MemFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Lamed, .Alef, .Pe, .Yod],
    [.Ayin, .Lamed, .Yod, .Zayin, .Yod],
    [.Gimel, .Alef, .Vav, .Tav, .Yod]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 40 ∧ verseTotal .Hebrew v0_254 = 2704 := ⟨rfl, rfl⟩

/-- Isaiah 13:4 (Pym 64, 3550). -/
def v0_255 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Bet, .He, .Resh, .Yod, .MemFinal],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Pe, .Qof, .Dalet],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 64 ∧ verseTotal .Hebrew v0_255 = 3550 := ⟨rfl, rfl⟩

/-- Isaiah 13:5 (Pym 43, 1993). -/
def v0_256 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Het, .Qof],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .Ayin, .Mem, .Vav],
    [.Lamed, .Het, .Bet, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 43 ∧ verseTotal .Hebrew v0_256 = 1993 := ⟨rfl, rfl⟩

/-- Isaiah 13:6 (Pym 30, 1208). -/
def v0_257 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Shin, .Dalet],
    [.Mem, .Shin, .Dalet, .Yod],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 30 ∧ verseTotal .Hebrew v0_257 = 1208 := ⟨rfl, rfl⟩

/-- Isaiah 13:7 (Pym 29, 1586). -/
def v0_258 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Kaf, .Lamed],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Tav, .Resh, .Pe, .Yod, .Nun, .He],
    [.Vav, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Nun, .Vav, .Shin],
    [.Yod, .Mem, .Samekh]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 29 ∧ verseTotal .Hebrew v0_258 = 1586 := ⟨rfl, rfl⟩

/-- Isaiah 13:8 (Pym 62, 2312). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .He, .Lamed, .Vav],
    [.Tsadi, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Alef, .Het, .Zayin, .Vav, .NunFinal],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He],
    [.Yod, .Het, .Yod, .Lamed, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Yod, .Tav, .Mem, .He, .Vav],
    [.Pe, .Nun, .Yod],
    [.Lamed, .He, .Bet, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 62 ∧ verseTotal .Hebrew v0_259 = 2312 := ⟨rfl, rfl⟩

/-- Isaiah 13:9 (Pym 56, 2602). -/
def v0_260 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef],
    [.Alef, .Kaf, .Zayin, .Resh, .Yod],
    [.Vav, .Ayin, .Bet, .Resh, .He],
    [.Vav, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Het, .Tet, .Alef, .Yod, .He],
    [.Yod, .Shin, .Mem, .Yod, .Dalet],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 56 ∧ verseTotal .Hebrew v0_260 = 2602 := ⟨rfl, rfl⟩

/-- Isaiah 13:10 (Pym 56, 2961). -/
def v0_261 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Lamed, .Vav],
    [.Alef, .Vav, .Resh, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Resh, .Het],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Yod, .He],
    [.Alef, .Vav, .Resh, .Vav]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 56 ∧ verseTotal .Hebrew v0_261 = 2961 := ⟨rfl, rfl⟩

/-- Isaiah 13:11 (Pym 56, 4400). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Tav, .Bet, .Lamed],
    [.Resh, .Ayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Gimel, .Alef, .Vav, .Tav],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Pe, .Yod, .Lamed]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 56 ∧ verseTotal .Hebrew v0_262 = 4400 := ⟨rfl, rfl⟩

/-- Isaiah 13:12 (Pym 25, 1649). -/
def v0_263 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Qof, .Yod, .Resh],
    [.Alef, .Nun, .Vav, .Shin],
    [.Mem, .Pe, .Zayin],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Mem, .Kaf, .Tav, .MemFinal],
    [.Alef, .Vav, .Pe, .Yod, .Resh]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 25 ∧ verseTotal .Hebrew v0_263 = 1649 := ⟨rfl, rfl⟩

/-- Isaiah 13:13 (Pym 54, 3898). -/
def v0_264 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Resh, .Gimel, .Yod, .Zayin],
    [.Vav, .Tav, .Resh, .Ayin, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .He],
    [.Bet, .Ayin, .Bet, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 54 ∧ verseTotal .Hebrew v0_264 = 3898 := ⟨rfl, rfl⟩

/-- Isaiah 13:14 (Pym 51, 2047). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Tsadi, .Bet, .Yod],
    [.Mem, .Dalet, .Het],
    [.Vav, .Kaf, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Pe, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Yod, .Nun, .Vav, .Samekh, .Vav]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 51 ∧ verseTotal .Hebrew v0_265 = 2047 := ⟨rfl, rfl⟩

/-- Isaiah 13:15 (Pym 27, 1144). -/
def v0_266 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Yod, .Dalet, .Qof, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Samekh, .Pe, .He],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 27 ∧ verseTotal .Hebrew v0_266 = 1144 := ⟨rfl, rfl⟩

/-- Isaiah 13:16 (Pym 40, 2963). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Tet, .Shin, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Samekh, .Vav],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Gimel, .Lamed, .Nun, .He]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 40 ∧ verseTotal .Hebrew v0_267 = 2963 := ⟨rfl, rfl⟩

/-- Isaiah 13:17 (Pym 44, 2316). -/
def v0_268 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Shin, .Bet, .Vav],
    [.Vav, .Zayin, .He, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Het, .Pe, .Tsadi, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 44 ∧ verseTotal .Hebrew v0_268 = 2316 := ⟨rfl, rfl⟩

/-- Isaiah 13:18 (Pym 47, 4075). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Shin, .Tav, .Vav, .Tav],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Resh, .Tet, .Shin, .Nun, .He],
    [.Vav, .Pe, .Resh, .Yod],
    [.Bet, .Tet, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Het, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .MemFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 47 ∧ verseTotal .Hebrew v0_269 = 4075 := ⟨rfl, rfl⟩

/-- Isaiah 13:19 (Pym 54, 4491). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Bet, .Bet, .Lamed],
    [.Tsadi, .Bet, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Resh, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 54 ∧ verseTotal .Hebrew v0_270 = 4491 := ⟨rfl, rfl⟩

/-- Isaiah 13:20 (Pym 51, 3927). -/
def v0_271 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Dalet],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Lamed],
    [.Shin, .MemFinal],
    [.Ayin, .Resh, .Bet, .Yod],
    [.Vav, .Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Bet, .Tsadi, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 51 ∧ verseTotal .Hebrew v0_271 = 3927 := ⟨rfl, rfl⟩

/-- Isaiah 13:21 (Pym 54, 4004). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Tsadi, .Vav],
    [.Shin, .MemFinal],
    [.Tsadi, .Yod, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Vav, .Shin, .Kaf, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Nun, .He],
    [.Vav, .Shin, .Ayin, .Yod, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Qof, .Dalet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 54 ∧ verseTotal .Hebrew v0_272 = 4004 := ⟨rfl, rfl⟩

/-- Isaiah 13:22 (Pym 55, 2749). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .He],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Bet, .Alef, .Lamed, .Mem, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Nun, .Yod, .MemFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed, .Yod],
    [.Ayin, .Nun, .Gimel],
    [.Vav, .Qof, .Resh, .Vav, .Bet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Ayin, .Tav, .He],
    [.Vav, .Yod, .Mem, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Shin, .Kaf, .Vav]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 55 ∧ verseTotal .Hebrew v0_273 = 2749 := ⟨rfl, rfl⟩

/-- Isaiah 14:1 (Pym 70, 3804). -/
def v0_274 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Bet, .Het, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Nun, .Yod, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Vav, .Nun, .Lamed, .Vav, .He],
    [.He, .Gimel, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Samekh, .Pe, .Het, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 70 ∧ verseTotal .Hebrew v0_274 = 3804 := ⟨rfl, rfl⟩

/-- Isaiah 14:2 (Pym 88, 5124). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav, .MemFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .MemFinal],
    [.Vav, .He, .Tav, .Nun, .Het, .Lamed, .Vav, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Dalet, .Vav],
    [.Bet, .Nun, .Gimel, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 88 ∧ verseTotal .Hebrew v0_275 = 5124 := ⟨rfl, rfl⟩

/-- Isaiah 14:3 (Pym 49, 1922). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Ayin, .Tsadi, .Bet, .KafFinal],
    [.Vav, .Mem, .Resh, .Gimel, .Zayin, .KafFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.He, .Qof, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Bet, .KafFinal]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 49 ∧ verseTotal .Hebrew v0_276 = 1922 := ⟨rfl, rfl⟩

/-- Isaiah 14:4 (Pym 43, 3869). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Tav],
    [.He, .Mem, .Shin, .Lamed],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Yod, .KafFinal],
    [.Shin, .Bet, .Tav],
    [.Nun, .Gimel, .Shin],
    [.Shin, .Bet, .Tav, .He],
    [.Mem, .Dalet, .He, .Bet, .He]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 43 ∧ verseTotal .Hebrew v0_277 = 3869 := ⟨rfl, rfl⟩

/-- Isaiah 14:5 (Pym 23, 1933). -/
def v0_278 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tet, .He],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Bet, .Tet],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 23 ∧ verseTotal .Hebrew v0_278 = 1933 := ⟨rfl, rfl⟩

/-- Isaiah 14:6 (Pym 42, 2716). -/
def v0_279 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .He],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Ayin, .Bet, .Resh, .He],
    [.Mem, .Kaf, .Tav],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Samekh, .Resh, .He],
    [.Resh, .Dalet, .He],
    [.Bet, .Alef, .PeFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Resh, .Dalet, .PeFinal],
    [.Bet, .Lamed, .Yod],
    [.Het, .Shin, .KafFinal]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 42 ∧ verseTotal .Hebrew v0_279 = 2716 := ⟨rfl, rfl⟩

/-- Isaiah 14:7 (Pym 20, 1262). -/
def v0_280 : VerseOf .Hebrew := [
    [.Nun, .Het, .He],
    [.Shin, .Qof, .Tet, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Tsadi, .Het, .Vav],
    [.Resh, .Nun, .He]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 20 ∧ verseTotal .Hebrew v0_280 = 1262 := ⟨rfl, rfl⟩

/-- Isaiah 14:8 (Pym 45, 3068). -/
def v0_281 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Shin, .Mem, .Het, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .Zayin, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Mem, .Alef, .Zayin],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.He, .Kaf, .Resh, .Tav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 45 ∧ verseTotal .Hebrew v0_281 = 3068 := ⟨rfl, rfl⟩

/-- Isaiah 14:9 (Pym 65, 4829). -/
def v0_282 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Tav, .Het, .Tav],
    [.Resh, .Gimel, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Bet, .Vav, .Alef, .KafFinal],
    [.Ayin, .Vav, .Resh, .Resh],
    [.Lamed, .KafFinal],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Mem, .Kaf, .Samekh, .Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 65 ∧ verseTotal .Hebrew v0_282 = 4829 := ⟨rfl, rfl⟩

/-- Isaiah 14:10 (Pym 41, 2486). -/
def v0_283 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Het, .Lamed, .Yod, .Tav],
    [.Kaf, .Mem, .Vav, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Nun, .Mem, .Shin, .Lamed, .Tav]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 41 ∧ verseTotal .Hebrew v0_283 = 2486 := ⟨rfl, rfl⟩

/-- Isaiah 14:11 (Pym 44, 3119). -/
def v0_284 : VerseOf .Hebrew := [
    [.He, .Vav, .Resh, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Gimel, .Alef, .Vav, .Nun, .KafFinal],
    [.He, .Mem, .Yod, .Tav],
    [.Nun, .Bet, .Lamed, .Yod, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .KafFinal],
    [.Yod, .Tsadi, .Ayin],
    [.Resh, .Mem, .He],
    [.Vav, .Mem, .Kaf, .Samekh, .Yod, .KafFinal],
    [.Tav, .Vav, .Lamed, .Ayin, .He]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 44 ∧ verseTotal .Hebrew v0_284 = 3119 := ⟨rfl, rfl⟩

/-- Isaiah 14:12 (Pym 40, 3007). -/
def v0_285 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Pe, .Lamed, .Tav],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .Lamed, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Het, .Resh],
    [.Nun, .Gimel, .Dalet, .Ayin, .Tav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Het, .Vav, .Lamed, .Shin],
    [.Ayin, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 40 ∧ verseTotal .Hebrew v0_285 = 3007 := ⟨rfl, rfl⟩

/-- Isaiah 14:13 (Pym 63, 3755). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Mem, .Resh, .Tav],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Ayin, .Lamed, .He],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Vav, .Alef, .Shin, .Bet],
    [.Bet, .He, .Resh],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 63 ∧ verseTotal .Hebrew v0_286 = 3755 := ⟨rfl, rfl⟩

/-- Isaiah 14:14 (Pym 22, 976). -/
def v0_287 : VerseOf .Hebrew := [
    [.Alef, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Tav, .Yod],
    [.Ayin, .Bet],
    [.Alef, .Dalet, .Mem, .He],
    [.Lamed, .Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 22 ∧ verseTotal .Hebrew v0_287 = 976 := ⟨rfl, rfl⟩

/-- Isaiah 14:15 (Pym 22, 1878). -/
def v0_288 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Tav, .Vav, .Resh, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 22 ∧ verseTotal .Hebrew v0_288 = 1878 := ⟨rfl, rfl⟩

/-- Isaiah 14:16 (Pym 52, 3259). -/
def v0_289 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Gimel, .Yod, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Tav, .Bet, .Vav, .Nun, .Nun, .Vav],
    [.He, .Zayin, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Mem, .Resh, .Gimel, .Yod, .Zayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Shin],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 52 ∧ verseTotal .Hebrew v0_289 = 3259 := ⟨rfl, rfl⟩

/-- Isaiah 14:17 (Pym 33, 2818). -/
def v0_290 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Tav, .Bet, .Lamed],
    [.Kaf, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Ayin, .Resh, .Yod, .Vav],
    [.He, .Resh, .Samekh],
    [.Alef, .Samekh, .Yod, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 33 ∧ verseTotal .Hebrew v0_290 = 2818 := ⟨rfl, rfl⟩

/-- Isaiah 14:18 (Pym 30, 1392). -/
def v0_291 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Shin, .Kaf, .Bet, .Vav],
    [.Bet, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 30 ∧ verseTotal .Hebrew v0_291 = 1392 := ⟨rfl, rfl⟩

/-- Isaiah 14:19 (Pym 61, 4339). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.He, .Shin, .Lamed, .Kaf, .Tav],
    [.Mem, .Qof, .Bet, .Resh, .KafFinal],
    [.Kaf, .Nun, .Tsadi, .Resh],
    [.Nun, .Tav, .Ayin, .Bet],
    [.Lamed, .Bet, .Vav, .Shin],
    [.He, .Resh, .Gimel, .Yod, .MemFinal],
    [.Mem, .Tet, .Ayin, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Nun, .Yod],
    [.Bet, .Vav, .Resh],
    [.Kaf, .Pe, .Gimel, .Resh],
    [.Mem, .Vav, .Bet, .Samekh]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 61 ∧ verseTotal .Hebrew v0_292 = 4339 := ⟨rfl, rfl⟩

/-- Isaiah 14:20 (Pym 49, 4141). -/
def v0_293 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Het, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Qof, .Bet, .Vav, .Resh, .He],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Shin, .Het, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Resh, .Gimel, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 49 ∧ verseTotal .Hebrew v0_293 = 4141 := ⟨rfl, rfl⟩

/-- Isaiah 14:21 (Pym 52, 2801). -/
def v0_294 : VerseOf .Hebrew := [
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .Tet, .Bet, .Het],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Pe, .Nun, .Yod],
    [.Tav, .Bet, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 52 ∧ verseTotal .Hebrew v0_294 = 2801 := ⟨rfl, rfl⟩

/-- Isaiah 14:22 (Pym 53, 3192). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .Alef, .Resh],
    [.Vav, .Nun, .Yod, .NunFinal],
    [.Vav, .Nun, .Kaf, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 53 ∧ verseTotal .Hebrew v0_295 = 3192 := ⟨rfl, rfl⟩

/-- Isaiah 14:23 (Pym 52, 3139). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod, .He],
    [.Lamed, .Mem, .Vav, .Resh, .Shin],
    [.Qof, .Pe, .Dalet],
    [.Vav, .Alef, .Gimel, .Mem, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Alef, .Tet, .Alef, .Tav, .Yod, .He],
    [.Bet, .Mem, .Tet, .Alef, .Tet, .Alef],
    [.He, .Shin, .Mem, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 52 ∧ verseTotal .Hebrew v0_296 = 3139 := ⟨rfl, rfl⟩

/-- Isaiah 14:24 (Pym 53, 4434). -/
def v0_297 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Mem, .Yod, .Tav, .Yod],
    [.Kaf, .NunFinal],
    [.He, .Yod, .Tav, .He],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Tsadi, .Tav, .Yod],
    [.He, .Yod, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 53 ∧ verseTotal .Hebrew v0_297 = 4434 := ⟨rfl, rfl⟩

/-- Isaiah 14:25 (Pym 53, 3241). -/
def v0_298 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Bet, .Resh],
    [.Alef, .Shin, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Alef, .Bet, .Vav, .Samekh, .Nun, .Vav],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Vav, .Samekh, .Bet, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Yod, .Samekh, .Vav, .Resh]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 53 ∧ verseTotal .Hebrew v0_298 = 3241 := ⟨rfl, rfl⟩

/-- Isaiah 14:26 (Pym 43, 1942). -/
def v0_299 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Ayin, .Tsadi, .He],
    [.He, .Yod, .Ayin, .Vav, .Tsadi, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Zayin, .Alef, .Tav],
    [.He, .Yod, .Dalet],
    [.He, .Nun, .Tet, .Vav, .Yod, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 43 ∧ verseTotal .Hebrew v0_299 = 1942 := ⟨rfl, rfl⟩

/-- Isaiah 14:27 (Pym 39, 1615). -/
def v0_300 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Ayin, .TsadiFinal],
    [.Vav, .Mem, .Yod],
    [.Yod, .Pe, .Resh],
    [.Vav, .Yod, .Dalet, .Vav],
    [.He, .Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Mem, .Yod],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .He]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 39 ∧ verseTotal .Hebrew v0_300 = 1615 := ⟨rfl, rfl⟩

/-- Isaiah 14:28 (Pym 24, 1692). -/
def v0_301 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Mem, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.He, .Yod, .He],
    [.He, .Mem, .Shin, .Alef],
    [.He, .Zayin, .He]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 24 ∧ verseTotal .Hebrew v0_301 = 1692 := ⟨rfl, rfl⟩

/-- Isaiah 14:29 (Pym 54, 5369). -/
def v0_302 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Het, .Yod],
    [.Pe, .Lamed, .Shin, .Tav],
    [.Kaf, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .Resh],
    [.Shin, .Bet, .Tet],
    [.Mem, .Kaf, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Resh, .Shin],
    [.Nun, .Het, .Shin],
    [.Yod, .Tsadi, .Alef],
    [.Tsadi, .Pe, .Ayin],
    [.Vav, .Pe, .Resh, .Yod, .Vav],
    [.Shin, .Resh, .PeFinal],
    [.Mem, .Ayin, .Vav, .Pe, .PeFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 54 ∧ verseTotal .Hebrew v0_302 = 5369 := ⟨rfl, rfl⟩

/-- Isaiah 14:30 (Pym 54, 3796). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Ayin, .Vav],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Yod, .Resh, .Bet, .Tsadi, .Vav],
    [.Vav, .He, .Mem, .Tav, .Yod],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Shin, .Resh, .Shin, .KafFinal],
    [.Vav, .Shin, .Alef, .Resh, .Yod, .Tav, .KafFinal],
    [.Yod, .He, .Resh, .Gimel]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 54 ∧ verseTotal .Hebrew v0_303 = 3796 := ⟨rfl, rfl⟩

/-- Isaiah 14:31 (Pym 54, 3051). -/
def v0_304 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Yod],
    [.Shin, .Ayin, .Resh],
    [.Zayin, .Ayin, .Qof, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Nun, .Mem, .Vav, .Gimel],
    [.Pe, .Lamed, .Shin, .Tav],
    [.Kaf, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Ayin, .Shin, .NunFinal],
    [.Bet, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Vav, .Dalet, .Dalet],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Yod, .Vav]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 54 ∧ verseTotal .Hebrew v0_304 = 3051 := ⟨rfl, rfl⟩

/-- Isaiah 14:32 (Pym 42, 945). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Yod, .Ayin, .Nun, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Dalet],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Bet, .He],
    [.Yod, .Het, .Samekh, .Vav],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 42 ∧ verseTotal .Hebrew v0_305 = 945 := ⟨rfl, rfl⟩

/-- Isaiah 15:1 (Pym 46, 2086). -/
def v0_306 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed],
    [.Shin, .Dalet, .Dalet],
    [.Ayin, .Resh],
    [.Mem, .Vav, .Alef, .Bet],
    [.Nun, .Dalet, .Mem, .He],
    [.Kaf, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed],
    [.Shin, .Dalet, .Dalet],
    [.Qof, .Yod, .Resh],
    [.Mem, .Vav, .Alef, .Bet],
    [.Nun, .Dalet, .Mem, .He]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 46 ∧ verseTotal .Hebrew v0_306 = 2086 := ⟨rfl, rfl⟩

/-- Isaiah 15:2 (Pym 65, 2942). -/
def v0_307 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Dalet, .Yod, .Bet, .NunFinal],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Nun, .Bet, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Yod, .Dalet, .Bet, .Alef],
    [.Mem, .Vav, .Alef, .Bet],
    [.Yod, .Yod, .Lamed, .Yod, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .Vav],
    [.Qof, .Resh, .Het, .He],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .NunFinal],
    [.Gimel, .Resh, .Vav, .Ayin, .He]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 65 ∧ verseTotal .Hebrew v0_307 = 2942 := ⟨rfl, rfl⟩

/-- Isaiah 15:3 (Pym 44, 2692). -/
def v0_308 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .Tsadi, .Tav, .Yod, .Vav],
    [.Het, .Gimel, .Resh, .Vav],
    [.Shin, .Qof],
    [.Ayin, .Lamed],
    [.Gimel, .Gimel, .Vav, .Tav, .Yod, .He],
    [.Vav, .Bet, .Resh, .Het, .Bet, .Tav, .Yod, .He],
    [.Kaf, .Lamed, .He],
    [.Yod, .Yod, .Lamed, .Yod, .Lamed],
    [.Yod, .Resh, .Dalet],
    [.Bet, .Bet, .Kaf, .Yod]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 44 ∧ verseTotal .Hebrew v0_308 = 2692 := ⟨rfl, rfl⟩

/-- Isaiah 15:4 (Pym 56, 3316). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .Ayin, .Qof],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed, .Ayin, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Yod, .He, .TsadiFinal],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Het, .Lamed, .Tsadi, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Yod, .Resh, .Yod, .Ayin, .Vav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Yod, .Resh, .Ayin, .He],
    [.Lamed, .Vav]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 56 ∧ verseTotal .Hebrew v0_309 = 3316 := ⟨rfl, rfl⟩

/-- Isaiah 15:5 (Pym 76, 4909). -/
def v0_310 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Yod, .Zayin, .Ayin, .Qof],
    [.Bet, .Resh, .Yod, .Het, .He],
    [.Ayin, .Dalet],
    [.Tsadi, .Ayin, .Resh],
    [.Ayin, .Gimel, .Lamed, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .He],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.He, .Lamed, .Vav, .Het, .Yod, .Tav],
    [.Bet, .Bet, .Kaf, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Het, .Vav, .Resh, .Nun, .Yod, .MemFinal],
    [.Zayin, .Ayin, .Qof, .Tav],
    [.Shin, .Bet, .Resh],
    [.Yod, .Ayin, .Ayin, .Resh, .Vav]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 76 ∧ verseTotal .Hebrew v0_310 = 4909 := ⟨rfl, rfl⟩

/-- Isaiah 15:6 (Pym 41, 2608). -/
def v0_311 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Nun, .Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Vav, .Tav],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Shin],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Kaf, .Lamed, .He],
    [.Dalet, .Shin, .Alef],
    [.Yod, .Resh, .Qof],
    [.Lamed, .Alef],
    [.He, .Yod, .He]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 41 ∧ verseTotal .Hebrew v0_311 = 2608 := ⟨rfl, rfl⟩

/-- Isaiah 15:7 (Pym 33, 2662). -/
def v0_312 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Tav, .Resh, .He],
    [.Ayin, .Shin, .He],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav, .MemFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 33 ∧ verseTotal .Hebrew v0_312 = 2662 := ⟨rfl, rfl⟩

/-- Isaiah 15:8 (Pym 48, 2316). -/
def v0_313 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Qof, .Yod, .Pe, .He],
    [.He, .Zayin, .Ayin, .Qof, .He],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Dalet],
    [.Alef, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Yod, .Lamed, .Lamed, .Tav, .He],
    [.Vav, .Bet, .Alef, .Resh],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Lamed, .Lamed, .Tav, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 48 ∧ verseTotal .Hebrew v0_313 = 2316 := ⟨rfl, rfl⟩

/-- Isaiah 15:9 (Pym 59, 3685). -/
def v0_314 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Dalet, .Yod, .Mem, .Vav, .NunFinal],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Dalet, .Yod, .Mem, .Vav, .NunFinal],
    [.Nun, .Vav, .Samekh, .Pe, .Vav, .Tav],
    [.Lamed, .Pe, .Lamed, .Yod, .Tet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Resh, .Yod, .He],
    [.Vav, .Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Alef, .Dalet, .Mem, .He]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 59 ∧ verseTotal .Hebrew v0_314 = 3685 := ⟨rfl, rfl⟩

/-- Isaiah 16:1 (Pym 31, 2470). -/
def v0_315 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Resh],
    [.Mem, .Shin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Samekh, .Lamed, .Ayin],
    [.Mem, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 31 ∧ verseTotal .Hebrew v0_315 = 2470 := ⟨rfl, rfl⟩

/-- Isaiah 16:2 (Pym 43, 2830). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Ayin, .Vav, .PeFinal],
    [.Nun, .Vav, .Dalet, .Dalet],
    [.Qof, .NunFinal],
    [.Mem, .Shin, .Lamed, .Het],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Ayin, .Bet, .Resh, .Tav],
    [.Lamed, .Alef, .Resh, .Nun, .Vav, .NunFinal]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 43 ∧ verseTotal .Hebrew v0_316 = 2830 := ⟨rfl, rfl⟩

/-- Isaiah 16:3 (Pym 54, 3757). -/
def v0_317 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Ayin, .Tsadi, .He],
    [.Ayin, .Shin, .Vav],
    [.Pe, .Lamed, .Yod, .Lamed, .He],
    [.Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Tsadi, .Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Samekh, .Tav, .Resh, .Yod],
    [.Nun, .Dalet, .Het, .Yod, .MemFinal],
    [.Nun, .Dalet, .Dalet],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Lamed, .Yod]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 54 ∧ verseTotal .Hebrew v0_317 = 3757 := ⟨rfl, rfl⟩

/-- Isaiah 16:4 (Pym 57, 3416). -/
def v0_318 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Vav, .Resh, .Vav],
    [.Bet, .KafFinal],
    [.Nun, .Dalet, .Het, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Vav, .Yod],
    [.Samekh, .Tav, .Resh],
    [.Lamed, .Mem, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Vav, .Dalet, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Pe, .Samekh],
    [.He, .Mem, .TsadiFinal],
    [.Kaf, .Lamed, .He],
    [.Shin, .Dalet],
    [.Tav, .Mem, .Vav],
    [.Resh, .Mem, .Samekh],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 57 ∧ verseTotal .Hebrew v0_318 = 3416 := ⟨rfl, rfl⟩

/-- Isaiah 16:5 (Pym 49, 2944). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Kaf, .NunFinal],
    [.Bet, .Het, .Samekh, .Dalet],
    [.Kaf, .Samekh, .Alef],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Alef, .Mem, .Tav],
    [.Bet, .Alef, .He, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Pe, .Tet],
    [.Vav, .Dalet, .Resh, .Shin],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Mem, .He, .Resh],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 49 ∧ verseTotal .Hebrew v0_319 = 2944 := ⟨rfl, rfl⟩

/-- Isaiah 16:6 (Pym 43, 1919). -/
def v0_320 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Gimel, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Gimel, .Alef, .Vav, .Tav, .Vav],
    [.Vav, .Gimel, .Alef, .Vav, .Nun, .Vav],
    [.Vav, .Ayin, .Bet, .Resh, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 43 ∧ verseTotal .Hebrew v0_320 = 1919 := ⟨rfl, rfl⟩

/-- Isaiah 16:7 (Pym 49, 2888). -/
def v0_321 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Yod, .Lamed, .Yod, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Lamed, .He],
    [.Yod, .Yod, .Lamed, .Yod, .Lamed],
    [.Lamed, .Alef, .Shin, .Yod, .Shin, .Yod],
    [.Qof, .Yod, .Resh],
    [.Het, .Resh, .Shin, .Tav],
    [.Tav, .He, .Gimel, .Vav],
    [.Alef, .KafFinal],
    [.Nun, .Kaf, .Alef, .Yod, .MemFinal]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 49 ∧ verseTotal .Hebrew v0_321 = 2888 := ⟨rfl, rfl⟩

/-- Isaiah 16:8 (Pym 75, 5264). -/
def v0_322 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Mem, .Vav, .Tav],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Alef, .Mem, .Lamed, .Lamed],
    [.Gimel, .Pe, .NunFinal],
    [.Shin, .Bet, .Mem, .He],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Lamed, .Mem, .Vav],
    [.Shin, .Resh, .Vav, .Qof, .Yod, .He],
    [.Ayin, .Dalet],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Nun, .Gimel, .Ayin, .Vav],
    [.Tav, .Ayin, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .Het, .Vav, .Tav, .Yod, .He],
    [.Nun, .Tet, .Shin, .Vav],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Yod, .MemFinal]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 75 ∧ verseTotal .Hebrew v0_322 = 5264 := ⟨rfl, rfl⟩

/-- Isaiah 16:9 (Pym 67, 3327). -/
def v0_323 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Bet, .Kaf, .He],
    [.Bet, .Bet, .Kaf, .Yod],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Gimel, .Pe, .NunFinal],
    [.Shin, .Bet, .Mem, .He],
    [.Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Dalet, .Mem, .Ayin, .Tav, .Yod],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed, .Ayin, .Lamed, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Qof, .Yod, .Tsadi, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Qof, .Tsadi, .Yod, .Resh, .KafFinal],
    [.He, .Yod, .Dalet, .Dalet],
    [.Nun, .Pe, .Lamed]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 67 ∧ verseTotal .Hebrew v0_323 = 3327 := ⟨rfl, rfl⟩

/-- Isaiah 16:10 (Pym 67, 3492). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Samekh, .PeFinal],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Gimel, .Yod, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Bet, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Nun, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Ayin],
    [.Yod, .Yod, .NunFinal],
    [.Bet, .Yod, .Qof, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.He, .Yod, .Dalet, .Dalet],
    [.He, .Shin, .Bet, .Tav, .Yod]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 67 ∧ verseTotal .Hebrew v0_324 = 3492 := ⟨rfl, rfl⟩

/-- Isaiah 16:11 (Pym 33, 1892). -/
def v0_325 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Ayin, .Yod],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Kaf, .Nun, .Vav, .Resh],
    [.Yod, .He, .Mem, .Vav],
    [.Vav, .Qof, .Resh, .Bet, .Yod],
    [.Lamed, .Qof, .Yod, .Resh],
    [.Het, .Resh, .Shin]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 33 ∧ verseTotal .Hebrew v0_325 = 1892 := ⟨rfl, rfl⟩

/-- Isaiah 16:12 (Pym 49, 1797). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Nun, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Nun, .Lamed, .Alef, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.He, .Bet, .Mem, .He],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 49 ∧ verseTotal .Hebrew v0_326 = 1797 := ⟨rfl, rfl⟩

/-- Isaiah 16:13 (Pym 25, 1084). -/
def v0_327 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Alef, .Zayin]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 25 ∧ verseTotal .Hebrew v0_327 = 1084 := ⟨rfl, rfl⟩

/-- Isaiah 16:14 (Pym 73, 4775). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Shin, .Nun, .Yod],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Vav, .Nun, .Qof, .Lamed, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Resh, .Bet],
    [.Vav, .Shin, .Alef, .Resh],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Zayin, .Ayin, .Resh],
    [.Lamed, .Vav, .Alef],
    [.Kaf, .Bet, .Yod, .Resh]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 73 ∧ verseTotal .Hebrew v0_328 = 4775 := ⟨rfl, rfl⟩

/-- Isaiah 17:1 (Pym 34, 2616). -/
def v0_329 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Dalet, .Mem, .Shin, .Qof],
    [.He, .Nun, .He],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Mem, .Ayin, .Yod],
    [.Mem, .Pe, .Lamed, .He]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 34 ∧ verseTotal .Hebrew v0_329 = 2616 := ⟨rfl, rfl⟩

/-- Isaiah 17:2 (Pym 38, 2772). -/
def v0_330 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Bet, .Vav, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Ayin, .Resh, .Ayin, .Resh],
    [.Lamed, .Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Vav, .Resh, .Bet, .Tsadi, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 38 ∧ verseTotal .Hebrew v0_330 = 2772 := ⟨rfl, rfl⟩

/-- Isaiah 17:3 (Pym 62, 4136). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Bet, .Tav],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Mem, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Shin, .Alef, .Resh],
    [.Alef, .Resh, .MemFinal],
    [.Kaf, .Kaf, .Bet, .Vav, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Yod, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 62 ∧ verseTotal .Hebrew v0_331 = 4136 := ⟨rfl, rfl⟩

/-- Isaiah 17:4 (Pym 36, 1525). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Dalet, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Mem, .Shin, .Mem, .NunFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Yod, .Resh, .Zayin, .He]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 36 ∧ verseTotal .Hebrew v0_332 = 1525 := ⟨rfl, rfl⟩

/-- Isaiah 17:5 (Pym 53, 2959). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Samekh, .PeFinal],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Qof, .Mem, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Qof, .Tsadi, .Vav, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Mem, .Lamed, .Qof, .Tet],
    [.Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 53 ∧ verseTotal .Hebrew v0_333 = 2959 := ⟨rfl, rfl⟩

/-- Isaiah 17:6 (Pym 76, 5870). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Resh],
    [.Bet, .Vav],
    [.Ayin, .Vav, .Lamed, .Lamed, .Tav],
    [.Kaf, .Nun, .Qof, .PeFinal],
    [.Zayin, .Yod, .Tav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Gimel, .Resh, .Gimel, .Resh, .Yod, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Alef, .Mem, .Yod, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Het, .Mem, .Shin, .He],
    [.Bet, .Samekh, .Ayin, .Pe, .Yod, .He],
    [.Pe, .Resh, .Yod, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 76 ∧ verseTotal .Hebrew v0_334 = 5870 := ⟨rfl, rfl⟩

/-- Isaiah 17:7 (Pym 45, 2791). -/
def v0_335 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Shin, .Ayin, .He],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 45 ∧ verseTotal .Hebrew v0_335 = 2791 := ⟨rfl, rfl⟩

/-- Isaiah 17:8 (Pym 58, 3796). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Ayin, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tsadi, .Bet, .Ayin, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 58 ∧ verseTotal .Hebrew v0_336 = 3796 := ⟨rfl, rfl⟩

/-- Isaiah 17:9 (Pym 63, 3969). -/
def v0_337 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Ayin, .Zayin, .Vav],
    [.Kaf, .Ayin, .Zayin, .Vav, .Bet, .Tav],
    [.He, .Het, .Resh, .Shin],
    [.Vav, .He, .Alef, .Mem, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Shin, .Mem, .Mem, .He]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 63 ∧ verseTotal .Hebrew v0_337 = 3969 := ⟨rfl, rfl⟩

/-- Isaiah 17:10 (Pym 59, 4952). -/
def v0_338 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Kaf, .Het, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .KafFinal],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Mem, .Ayin, .Zayin, .KafFinal],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Tav, .Tet, .Ayin, .Yod],
    [.Nun, .Tet, .Ayin, .Yod],
    [.Nun, .Ayin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Zayin, .Mem, .Resh, .Tav],
    [.Zayin, .Resh],
    [.Tav, .Zayin, .Resh, .Ayin, .Nun, .Vav]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 59 ∧ verseTotal .Hebrew v0_338 = 4952 := ⟨rfl, rfl⟩

/-- Isaiah 17:11 (Pym 51, 3529). -/
def v0_339 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Nun, .Tet, .Ayin, .KafFinal],
    [.Tav, .Shin, .Gimel, .Shin, .Gimel, .Yod],
    [.Vav, .Bet, .Bet, .Qof, .Resh],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Tav, .Pe, .Resh, .Yod, .Het, .Yod],
    [.Nun, .Dalet],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Vav, .Kaf, .Alef, .Bet],
    [.Alef, .Nun, .Vav, .Shin]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 51 ∧ verseTotal .Hebrew v0_339 = 3529 := ⟨rfl, rfl⟩

/-- Isaiah 17:12 (Pym 59, 2826). -/
def v0_340 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Mem, .Vav, .NunFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .He, .Mem, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Mem, .Yod, .Vav, .NunFinal],
    [.Vav, .Shin, .Alef, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Kaf, .Shin, .Alef, .Vav, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav, .NunFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 59 ∧ verseTotal .Hebrew v0_340 = 2826 := ⟨rfl, rfl⟩

/-- Isaiah 17:13 (Pym 68, 3490). -/
def v0_341 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Kaf, .Shin, .Alef, .Vav, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav, .NunFinal],
    [.Vav, .Gimel, .Ayin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Nun, .Samekh],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Vav, .Resh, .Dalet, .PeFinal],
    [.Kaf, .Mem, .TsadiFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Vav, .Het],
    [.Vav, .Kaf, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Samekh, .Vav, .Pe, .He]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 68 ∧ verseTotal .Hebrew v0_341 = 3490 := ⟨rfl, rfl⟩

/-- Isaiah 17:14 (Pym 49, 2489). -/
def v0_342 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Lamed, .He, .He],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Zayin, .He],
    [.Het, .Lamed, .Qof],
    [.Shin, .Vav, .Samekh, .Yod, .Nun, .Vav],
    [.Vav, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Bet, .Zayin, .Zayin, .Yod, .Nun, .Vav]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 49 ∧ verseTotal .Hebrew v0_342 = 2489 := ⟨rfl, rfl⟩

/-- Isaiah 18:1 (Pym 30, 2186). -/
def v0_343 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Lamed, .Tsadi, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Nun, .He, .Resh, .Yod],
    [.Kaf, .Vav, .Shin]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 30 ∧ verseTotal .Hebrew v0_343 = 2186 := ⟨rfl, rfl⟩

/-- Isaiah 18:2 (Pym 102, 4291). -/
def v0_344 : VerseOf .Hebrew := [
    [.He, .Shin, .Lamed, .Het],
    [.Bet, .Yod, .MemFinal],
    [.Tsadi, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed, .Yod],
    [.Gimel, .Mem, .Alef],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Qof, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Mem, .Mem, .Shin, .KafFinal],
    [.Vav, .Mem, .Vav, .Resh, .Tet],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Mem, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Gimel, .Vav, .Yod],
    [.Qof, .Vav],
    [.Qof, .Vav],
    [.Vav, .Mem, .Bet, .Vav, .Samekh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Zayin, .Alef, .Vav],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 102 ∧ verseTotal .Hebrew v0_344 = 4291 := ⟨rfl, rfl⟩

/-- Isaiah 18:3 (Pym 45, 4822). -/
def v0_345 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Shin, .Kaf, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Shin, .Alef],
    [.Nun, .Samekh],
    [.He, .Resh, .Yod, .MemFinal],
    [.Tav, .Resh, .Alef, .Vav],
    [.Vav, .Kaf, .Tav, .Qof, .Ayin],
    [.Shin, .Vav, .Pe, .Resh],
    [.Tav, .Shin, .Mem, .Ayin, .Vav]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 45 ∧ verseTotal .Hebrew v0_345 = 4822 := ⟨rfl, rfl⟩

/-- Isaiah 18:4 (Pym 55, 2009). -/
def v0_346 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Shin, .Qof, .Vav, .Tet, .He],
    [.Vav, .Alef, .Bet, .Yod, .Tet, .He],
    [.Bet, .Mem, .Kaf, .Vav, .Nun, .Yod],
    [.Kaf, .Het, .MemFinal],
    [.Tsadi, .Het],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .Resh],
    [.Kaf, .Ayin, .Bet],
    [.Tet, .Lamed],
    [.Bet, .Het, .MemFinal],
    [.Qof, .Tsadi, .Yod, .Resh]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 55 ∧ verseTotal .Hebrew v0_346 = 2009 := ⟨rfl, rfl⟩

/-- Isaiah 18:5 (Pym 65, 5188). -/
def v0_347 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Kaf, .Tav, .MemFinal],
    [.Pe, .Resh, .Het],
    [.Vav, .Bet, .Samekh, .Resh],
    [.Gimel, .Mem, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Tsadi, .He],
    [.Vav, .Kaf, .Resh, .Tav],
    [.He, .Zayin, .Lamed, .Zayin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Tet, .Yod, .Shin, .Vav, .Tav],
    [.He, .Samekh, .Yod, .Resh],
    [.He, .Tav, .Zayin]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 65 ∧ verseTotal .Hebrew v0_347 = 5188 := ⟨rfl, rfl⟩

/-- Isaiah 18:6 (Pym 57, 3285). -/
def v0_348 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Lamed, .Ayin, .Yod, .Tet],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Qof, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Ayin, .Yod, .Tet],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Het, .Resh, .PeFinal]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 57 ∧ verseTotal .Hebrew v0_348 = 3285 := ⟨rfl, rfl⟩

/-- Isaiah 18:7 (Pym 104, 5651). -/
def v0_349 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Yod, .Vav, .Bet, .Lamed],
    [.Shin, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Mem, .Mem, .Shin, .KafFinal],
    [.Vav, .Mem, .Vav, .Resh, .Tet],
    [.Vav, .Mem, .Ayin, .MemFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Mem, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Gimel, .Vav, .Yod],
    [.Qof, .Vav],
    [.Qof, .Vav],
    [.Vav, .Mem, .Bet, .Vav, .Samekh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Zayin, .Alef, .Vav],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 104 ∧ verseTotal .Hebrew v0_349 = 5651 := ⟨rfl, rfl⟩

/-- Isaiah 19:1 (Pym 68, 3339). -/
def v0_350 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Ayin, .Bet],
    [.Qof, .Lamed],
    [.Vav, .Bet, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Bet, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Mem, .Samekh],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 68 ∧ verseTotal .Hebrew v0_350 = 3339 := ⟨rfl, rfl⟩

/-- Isaiah 19:2 (Pym 59, 3250). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Kaf, .Samekh, .Kaf, .Tav, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.Bet, .Mem, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 59 ∧ verseTotal .Hebrew v0_351 = 3250 := ⟨rfl, rfl⟩

/-- Isaiah 19:3 (Pym 67, 3194). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Qof, .He],
    [.Resh, .Vav, .Het],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Ayin, .Tsadi, .Tav, .Vav],
    [.Alef, .Bet, .Lamed, .Ayin],
    [.Vav, .Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Alef, .Tet, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Yod, .Dalet, .Ayin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 67 ∧ verseTotal .Hebrew v0_352 = 3194 := ⟨rfl, rfl⟩

/-- Isaiah 19:4 (Pym 53, 3280). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Qof, .Shin, .He],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Zayin],
    [.Yod, .Mem, .Shin, .Lamed],
    [.Bet, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.He, .Alef, .Dalet, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 53 ∧ verseTotal .Hebrew v0_353 = 3280 := ⟨rfl, rfl⟩

/-- Isaiah 19:5 (Pym 24, 1746). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Tav, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .He, .Yod, .MemFinal],
    [.Vav, .Nun, .He, .Resh],
    [.Yod, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Bet, .Shin]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 24 ∧ verseTotal .Hebrew v0_354 = 1746 := ⟨rfl, rfl⟩

/-- Isaiah 19:6 (Pym 41, 2086). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Zayin, .Nun, .Yod, .Het, .Vav],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Dalet, .Lamed, .Lamed, .Vav],
    [.Vav, .Het, .Resh, .Bet, .Vav],
    [.Yod, .Alef, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Qof, .Nun, .He],
    [.Vav, .Samekh, .Vav, .PeFinal],
    [.Qof, .Mem, .Lamed, .Vav]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 41 ∧ verseTotal .Hebrew v0_355 = 2086 := ⟨rfl, rfl⟩

/-- Isaiah 19:7 (Pym 42, 2569). -/
def v0_356 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Alef, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .Alef, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.Yod, .Alef, .Vav, .Resh],
    [.Yod, .Yod, .Bet, .Shin],
    [.Nun, .Dalet, .PeFinal],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 42 ∧ verseTotal .Hebrew v0_356 = 2569 := ⟨rfl, rfl⟩

/-- Isaiah 19:8 (Pym 54, 2625). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Vav],
    [.He, .Dalet, .Yod, .Gimel, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .Yod, .Kaf, .Yod],
    [.Bet, .Yod, .Alef, .Vav, .Resh],
    [.Het, .Kaf, .He],
    [.Vav, .Pe, .Resh, .Shin, .Yod],
    [.Mem, .Kaf, .Mem, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Alef, .Mem, .Lamed, .Lamed, .Vav]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 54 ∧ verseTotal .Hebrew v0_357 = 2625 := ⟨rfl, rfl⟩

/-- Isaiah 19:9 (Pym 29, 2730). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod, .Qof, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Yod, .MemFinal],
    [.Het, .Vav, .Resh, .Yod]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 29 ∧ verseTotal .Hebrew v0_358 = 2730 := ⟨rfl, rfl⟩

/-- Isaiah 19:10 (Pym 30, 2691). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Tav, .Tav, .Yod, .He],
    [.Mem, .Dalet, .Kaf, .Alef, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Yod],
    [.Shin, .Kaf, .Resh],
    [.Alef, .Gimel, .Mem, .Yod],
    [.Nun, .Pe, .Shin]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 30 ∧ verseTotal .Hebrew v0_359 = 2691 := ⟨rfl, rfl⟩

/-- Isaiah 19:11 (Pym 66, 3524). -/
def v0_360 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Vav, .Lamed, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Tsadi, .Ayin, .NunFinal],
    [.Het, .Kaf, .Mem, .Yod],
    [.Yod, .Ayin, .Tsadi, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Ayin, .Tsadi, .He],
    [.Nun, .Bet, .Ayin, .Resh, .He],
    [.Alef, .Yod, .KafFinal],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 66 ∧ verseTotal .Hebrew v0_360 = 3524 := ⟨rfl, rfl⟩

/-- Isaiah 19:12 (Pym 48, 1693). -/
def v0_361 : VerseOf .Hebrew := [
    [.Alef, .Yod, .MemFinal],
    [.Alef, .Pe, .Vav, .Alef],
    [.Het, .Kaf, .Mem, .Yod, .KafFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Nun, .Alef],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .He],
    [.Yod, .Ayin, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 48 ∧ verseTotal .Hebrew v0_361 = 1693 := ⟨rfl, rfl⟩

/-- Isaiah 19:13 (Pym 39, 3928). -/
def v0_362 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Alef, .Lamed, .Vav],
    [.Shin, .Resh, .Yod],
    [.Tsadi, .Ayin, .NunFinal],
    [.Nun, .Shin, .Alef, .Vav],
    [.Shin, .Resh, .Yod],
    [.Nun, .PeFinal],
    [.He, .Tav, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Pe, .Nun, .Tav],
    [.Shin, .Bet, .Tet, .Yod, .He]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 39 ∧ verseTotal .Hebrew v0_362 = 3928 := ⟨rfl, rfl⟩

/-- Isaiah 19:14 (Pym 55, 4152). -/
def v0_363 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Samekh, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Resh, .Vav, .Het],
    [.Ayin, .Vav, .Ayin, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Kaf, .He, .Tav, .Ayin, .Vav, .Tav],
    [.Shin, .Kaf, .Vav, .Resh],
    [.Bet, .Qof, .Yod, .Alef, .Vav]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 55 ∧ verseTotal .Hebrew v0_363 = 4152 := ⟨rfl, rfl⟩

/-- Isaiah 19:15 (Pym 40, 2555). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Resh, .Alef, .Shin],
    [.Vav, .Zayin, .Nun, .Bet],
    [.Kaf, .Pe, .He],
    [.Vav, .Alef, .Gimel, .Mem, .Vav, .NunFinal]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 40 ∧ verseTotal .Hebrew v0_364 = 2555 := ⟨rfl, rfl⟩

/-- Isaiah 19:16 (Pym 64, 3685). -/
def v0_365 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Dalet],
    [.Vav, .Pe, .Het, .Dalet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Tav, .Nun, .Vav, .Pe, .Tav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Mem, .Nun, .Yod, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 64 ∧ verseTotal .Hebrew v0_365 = 3685 := ⟨rfl, rfl⟩

/-- Isaiah 19:17 (Pym 75, 4776). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .Gimel, .Alef],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Zayin, .Kaf, .Yod, .Resh],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Pe, .Het, .Dalet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Tsadi, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Ayin, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 75 ∧ verseTotal .Hebrew v0_366 = 4776 := ⟨rfl, rfl⟩

/-- Isaiah 19:18 (Pym 73, 5698). -/
def v0_367 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Het, .Mem, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh, .Vav, .Tav],
    [.Shin, .Pe, .Tav],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Nun, .Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Yod, .Resh],
    [.He, .He, .Resh, .Samekh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Het, .Tav]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 73 ∧ verseTotal .Hebrew v0_367 = 5698 := ⟨rfl, rfl⟩

/-- Isaiah 19:19 (Pym 51, 1683). -/
def v0_368 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Bet, .He],
    [.Alef, .Tsadi, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 51 ∧ verseTotal .Hebrew v0_368 = 1683 := ⟨rfl, rfl⟩

/-- Isaiah 19:20 (Pym 75, 3766). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Lamed, .Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .Resh, .Bet],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .MemFinal]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 75 ∧ verseTotal .Hebrew v0_369 = 3766 := ⟨rfl, rfl⟩

/-- Isaiah 19:21 (Pym 70, 2722). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Vav, .Dalet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Zayin, .Bet, .Het],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Nun, .Dalet, .Resh, .Vav],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Lamed, .Mem, .Vav]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 70 ∧ verseTotal .Hebrew v0_370 = 2722 := ⟨rfl, rfl⟩

/-- Isaiah 19:22 (Pym 46, 2914). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Gimel, .PeFinal],
    [.Vav, .Resh, .Pe, .Vav, .Alef],
    [.Vav, .Shin, .Bet, .Vav],
    [.Ayin, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Ayin, .Tav, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Resh, .Pe, .Alef, .MemFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 46 ∧ verseTotal .Hebrew v0_371 = 2914 := ⟨rfl, rfl⟩

/-- Isaiah 19:23 (Pym 67, 4731). -/
def v0_372 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Samekh, .Lamed, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Vav, .Resh, .He],
    [.Vav, .Bet, .Alef],
    [.Alef, .Shin, .Vav, .Resh],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin, .Vav, .Resh],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 67 ∧ verseTotal .Hebrew v0_372 = 4731 := ⟨rfl, rfl⟩

/-- Isaiah 19:24 (Pym 47, 3081). -/
def v0_373 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Yod, .Shin, .Yod, .He],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Shin, .Vav, .Resh],
    [.Bet, .Resh, .Kaf, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 47 ∧ verseTotal .Hebrew v0_373 = 3081 := ⟨rfl, rfl⟩

/-- Isaiah 19:25 (Pym 55, 4250). -/
def v0_374 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 55 ∧ verseTotal .Hebrew v0_374 = 4250 := ⟨rfl, rfl⟩

/-- Isaiah 20:1 (Pym 52, 4274). -/
def v0_375 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Bet, .Alef],
    [.Tav, .Resh, .Tav, .NunFinal],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet, .He],
    [.Bet, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav],
    [.Samekh, .Resh, .Gimel, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 52 ∧ verseTotal .Hebrew v0_375 = 4274 := ⟨rfl, rfl⟩

/-- Isaiah 20:2 (Pym 85, 5649). -/
def v0_376 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Pe, .Tav, .Het, .Tav],
    [.He, .Shin, .Qof],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Ayin, .Lamed, .KafFinal],
    [.Tav, .Het, .Lamed, .TsadiFinal],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .NunFinal],
    [.He, .Lamed, .KafFinal],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Vav, .Yod, .Het, .PeFinal]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 85 ∧ verseTotal .Hebrew v0_376 = 5649 := ⟨rfl, rfl⟩

/-- Isaiah 20:3 (Pym 62, 4647). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Vav, .Yod, .Het, .PeFinal],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav],
    [.Vav, .Mem, .Vav, .Pe, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Vav, .Shin]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 62 ∧ verseTotal .Hebrew v0_377 = 4647 := ⟨rfl, rfl⟩

/-- Isaiah 20:4 (Pym 69, 6169). -/
def v0_378 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Yod, .Nun, .He, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Shin, .Bet, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Kaf, .Vav, .Shin],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Vav, .Yod, .Het, .PeFinal],
    [.Vav, .Het, .Shin, .Vav, .Pe, .Yod],
    [.Shin, .Tav],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 69 ∧ verseTotal .Hebrew v0_378 = 6169 := ⟨rfl, rfl⟩

/-- Isaiah 20:5 (Pym 30, 2788). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tav, .Vav],
    [.Vav, .Bet, .Shin, .Vav],
    [.Mem, .Kaf, .Vav, .Shin],
    [.Mem, .Bet, .Tet, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .MemFinal]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 30 ∧ verseTotal .Hebrew v0_379 = 2788 := ⟨rfl, rfl⟩

/-- Isaiah 20:6 (Pym 74, 3441). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Bet],
    [.He, .Alef, .Yod],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.He, .Nun, .He],
    [.Kaf, .He],
    [.Mem, .Bet, .Tet, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Samekh, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Ayin, .Zayin, .Resh, .He],
    [.Lamed, .He, .Nun, .Tsadi, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Nun, .Mem, .Lamed, .Tet],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 74 ∧ verseTotal .Hebrew v0_380 = 3441 := ⟨rfl, rfl⟩

/-- Isaiah 21:1 (Pym 39, 2296). -/
def v0_381 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Yod, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Pe, .Vav, .Tav],
    [.Bet, .Nun, .Gimel, .Bet],
    [.Lamed, .Het, .Lamed, .PeFinal],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Vav, .Resh, .Alef, .He]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 39 ∧ verseTotal .Hebrew v0_381 = 2296 := ⟨rfl, rfl⟩

/-- Isaiah 21:2 (Pym 57, 3403). -/
def v0_382 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Vav, .Tav],
    [.Qof, .Shin, .He],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Yod],
    [.He, .Bet, .Vav, .Gimel, .Dalet],
    [.Bet, .Vav, .Gimel, .Dalet],
    [.Vav, .He, .Shin, .Vav, .Dalet, .Dalet],
    [.Shin, .Vav, .Dalet, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Het, .Tav, .He],
    [.He, .Shin, .Bet, .Tav, .Yod]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 57 ∧ verseTotal .Hebrew v0_382 = 3403 := ⟨rfl, rfl⟩

/-- Isaiah 21:3 (Pym 59, 3785). -/
def v0_383 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Mem, .Tav, .Nun, .Yod],
    [.Het, .Lamed, .Het, .Lamed, .He],
    [.Tsadi, .Yod, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Zayin, .Vav, .Nun, .Yod],
    [.Kaf, .Tsadi, .Yod, .Resh, .Yod],
    [.Yod, .Vav, .Lamed, .Dalet, .He],
    [.Nun, .Ayin, .Vav, .Yod, .Tav, .Yod],
    [.Mem, .Shin, .Mem, .Ayin],
    [.Nun, .Bet, .He, .Lamed, .Tav, .Yod],
    [.Mem, .Resh, .Alef, .Vav, .Tav]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 59 ∧ verseTotal .Hebrew v0_383 = 3785 := ⟨rfl, rfl⟩

/-- Isaiah 21:4 (Pym 36, 3933). -/
def v0_384 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .He],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Pe, .Lamed, .Tsadi, .Vav, .Tav],
    [.Bet, .Ayin, .Tav, .Tav, .Nun, .Yod],
    [.Alef, .Tav],
    [.Nun, .Shin, .PeFinal],
    [.Het, .Shin, .Qof, .Yod],
    [.Shin, .MemFinal],
    [.Lamed, .Yod],
    [.Lamed, .Het, .Resh, .Dalet, .He]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 36 ∧ verseTotal .Hebrew v0_384 = 3933 := ⟨rfl, rfl⟩

/-- Isaiah 21:5 (Pym 39, 3359). -/
def v0_385 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .KafFinal],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Tsadi, .Pe, .He],
    [.He, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Shin, .Tav, .He],
    [.Qof, .Vav, .Mem, .Vav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Het, .Vav],
    [.Mem, .Gimel, .NunFinal]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 39 ∧ verseTotal .Hebrew v0_385 = 3359 := ⟨rfl, rfl⟩

/-- Isaiah 21:6 (Pym 36, 1535). -/
def v0_386 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .KafFinal],
    [.He, .Ayin, .Mem, .Dalet],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef, .He],
    [.Yod, .Gimel, .Yod, .Dalet]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 36 ∧ verseTotal .Hebrew v0_386 = 1535 := ⟨rfl, rfl⟩

/-- Isaiah 21:7 (Pym 42, 3398). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Resh, .Kaf, .Bet],
    [.Tsadi, .Mem, .Dalet],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet],
    [.Het, .Mem, .Vav, .Resh],
    [.Resh, .Kaf, .Bet],
    [.Gimel, .Mem, .Lamed],
    [.Vav, .He, .Qof, .Shin, .Yod, .Bet],
    [.Qof, .Shin, .Bet],
    [.Resh, .Bet],
    [.Qof, .Shin, .Bet]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 42 ∧ verseTotal .Hebrew v0_387 = 3398 := ⟨rfl, rfl⟩

/-- Isaiah 21:8 (Pym 58, 3508). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Resh, .Yod, .He],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Pe, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tsadi, .Bet],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .Vav, .Tav]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 58 ∧ verseTotal .Hebrew v0_388 = 3508 := ⟨rfl, rfl⟩

/-- Isaiah 21:9 (Pym 62, 3255). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Zayin, .He],
    [.Bet, .Alef],
    [.Resh, .Kaf, .Bet],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Mem, .Dalet],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Pe, .Lamed, .He],
    [.Nun, .Pe, .Lamed, .He],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Pe, .Samekh, .Yod, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He],
    [.Shin, .Bet, .Resh],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 62 ∧ verseTotal .Hebrew v0_389 = 3255 := ⟨rfl, rfl⟩

/-- Isaiah 21:10 (Pym 49, 4461). -/
def v0_390 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Shin, .Tav, .Yod],
    [.Vav, .Bet, .NunFinal],
    [.Gimel, .Resh, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 49 ∧ verseTotal .Hebrew v0_390 = 4461 := ⟨rfl, rfl⟩

/-- Isaiah 21:11 (Pym 37, 2753). -/
def v0_391 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Dalet, .Vav, .Mem, .He],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Resh, .Alef],
    [.Mem, .Shin, .Ayin, .Yod, .Resh],
    [.Shin, .Mem, .Resh],
    [.Mem, .He],
    [.Mem, .Lamed, .Yod, .Lamed, .He],
    [.Shin, .Mem, .Resh],
    [.Mem, .He],
    [.Mem, .Lamed, .Yod, .Lamed]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 37 ∧ verseTotal .Hebrew v0_391 = 2753 := ⟨rfl, rfl⟩

/-- Isaiah 21:12 (Pym 38, 3005). -/
def v0_392 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Qof, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .MemFinal],
    [.Tav, .Bet, .Ayin, .Yod, .Vav, .NunFinal],
    [.Bet, .Ayin, .Yod, .Vav],
    [.Shin, .Bet, .Vav],
    [.Alef, .Tav, .Yod, .Vav]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 38 ∧ verseTotal .Hebrew v0_392 = 3005 := ⟨rfl, rfl⟩

/-- Isaiah 21:13 (Pym 30, 2390). -/
def v0_393 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Bet, .Yod, .Ayin, .Resh],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Tav, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Dalet, .Dalet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 30 ∧ verseTotal .Hebrew v0_393 = 2390 := ⟨rfl, rfl⟩

/-- Isaiah 21:14 (Pym 38, 2731). -/
def v0_394 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Tsadi, .Mem, .Alef],
    [.He, .Tav, .Yod, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Yod, .Mem, .Alef],
    [.Bet, .Lamed, .Het, .Mem, .Vav],
    [.Qof, .Dalet, .Mem, .Vav],
    [.Nun, .Dalet, .Dalet]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 38 ∧ verseTotal .Hebrew v0_394 = 2731 := ⟨rfl, rfl⟩

/-- Isaiah 21:15 (Pym 53, 3206). -/
def v0_395 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Nun, .Dalet, .Dalet, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.Nun, .Tet, .Vav, .Shin, .He],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Qof, .Shin, .Tav],
    [.Dalet, .Resh, .Vav, .Kaf, .He],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 53 ∧ verseTotal .Hebrew v0_395 = 3206 := ⟨rfl, rfl⟩

/-- Isaiah 21:16 (Pym 42, 2196). -/
def v0_396 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Nun, .He],
    [.Kaf, .Shin, .Nun, .Yod],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Vav, .Kaf, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Qof, .Dalet, .Resh]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 42 ∧ verseTotal .Hebrew v0_396 = 2196 := ⟨rfl, rfl⟩

/-- Isaiah 21:17 (Pym 45, 3258). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Qof, .Shin, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .Resh],
    [.Yod, .Mem, .Ayin, .Tet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 45 ∧ verseTotal .Hebrew v0_397 = 3258 := ⟨rfl, rfl⟩

/-- Isaiah 22:1 (Pym 33, 1671). -/
def v0_398 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Gimel, .Yod, .Alef],
    [.Het, .Zayin, .Yod, .Vav, .NunFinal],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Pe, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Kaf, .Lamed, .KafFinal],
    [.Lamed, .Gimel, .Gimel, .Vav, .Tav]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 33 ∧ verseTotal .Hebrew v0_398 = 1671 := ⟨rfl, rfl⟩

/-- Isaiah 22:2 (Pym 51, 2993). -/
def v0_399 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Alef, .Vav, .Tav],
    [.Mem, .Lamed, .Alef, .He],
    [.Ayin, .Yod, .Resh],
    [.He, .Vav, .Mem, .Yod, .He],
    [.Qof, .Resh, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Zayin, .He],
    [.Het, .Lamed, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tav, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 51 ∧ verseTotal .Hebrew v0_399 = 2993 := ⟨rfl, rfl⟩
