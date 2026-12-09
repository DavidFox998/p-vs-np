/-!
# The Tapestry — Tanakh 23-Zeph, part 1 of 1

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


/-- Zephaniah 1:1 (Pym 71, 2664). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Kaf, .Vav, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 71 ∧ verseTotal .Hebrew v0_0 = 2664 := ⟨rfl, rfl⟩

/-- Zephaniah 1:2 (Pym 26, 784). -/
def v0_1 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .PeFinal],
    [.Alef, .Samekh, .PeFinal],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 26 ∧ verseTotal .Hebrew v0_1 = 784 := ⟨rfl, rfl⟩

/-- Zephaniah 1:3 (Pym 75, 4391). -/
def v0_2 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .PeFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Alef, .Samekh, .PeFinal],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Kaf, .Shin, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 75 ∧ verseTotal .Hebrew v0_2 = 4391 := ⟨rfl, rfl⟩

/-- Zephaniah 1:4 (Pym 75, 4953). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tet, .Yod, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Kaf, .Mem, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 75 ∧ verseTotal .Hebrew v0_3 = 4953 := ⟨rfl, rfl⟩

/-- Zephaniah 1:5 (Pym 63, 4615). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Tav, .Het, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Gimel, .Vav, .Tav],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Tav, .Het, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 63 ∧ verseTotal .Hebrew v0_4 = 4615 := ⟨rfl, rfl⟩

/-- Zephaniah 1:6 (Pym 43, 2791). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Samekh, .Vav, .Gimel, .Yod, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .He, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 43 ∧ verseTotal .Hebrew v0_5 = 2791 := ⟨rfl, rfl⟩

/-- Zephaniah 1:7 (Pym 50, 1650). -/
def v0_6 : VerseOf .Hebrew := [
    [.He, .Samekh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Bet, .Het],
    [.He, .Qof, .Dalet, .Yod, .Shin],
    [.Qof, .Resh, .Alef, .Yod, .Vav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 50 ∧ verseTotal .Hebrew v0_6 = 1650 := ⟨rfl, rfl⟩

/-- Zephaniah 1:8 (Pym 58, 2846). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Bet, .Shin, .Yod, .MemFinal],
    [.Mem, .Lamed, .Bet, .Vav, .Shin],
    [.Nun, .Kaf, .Resh, .Yod]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 58 ∧ verseTotal .Hebrew v0_7 = 2846 := ⟨rfl, rfl⟩

/-- Zephaniah 1:9 (Pym 54, 2635). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Vav, .Lamed, .Gimel],
    [.Ayin, .Lamed],
    [.He, .Mem, .Pe, .Tav, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.He, .Mem, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Samekh],
    [.Vav, .Mem, .Resh, .Mem, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 54 ∧ verseTotal .Hebrew v0_8 = 2635 := ⟨rfl, rfl⟩

/-- Zephaniah 1:10 (Pym 62, 2939). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Lamed],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Mem, .Shin, .Ayin, .Resh],
    [.He, .Dalet, .Gimel, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Shin, .Nun, .He],
    [.Vav, .Shin, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .He, .Gimel, .Bet, .Ayin, .Vav, .Tav]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 62 ∧ verseTotal .Hebrew v0_9 = 2939 := ⟨rfl, rfl⟩

/-- Zephaniah 1:11 (Pym 44, 2652). -/
def v0_10 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Mem, .Kaf, .Tav, .Shin],
    [.Kaf, .Yod],
    [.Nun, .Dalet, .Mem, .He],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Nun, .Kaf, .Resh, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Tet, .Yod, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 44 ∧ verseTotal .Hebrew v0_10 = 2652 := ⟨rfl, rfl⟩

/-- Zephaniah 1:12 (Pym 84, 5377). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Het, .Pe, .Shin],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Qof, .Pe, .Alef, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Resh, .Yod, .He, .MemFinal],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Tet, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Ayin]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 84 ∧ verseTotal .Hebrew v0_11 = 5377 := ⟨rfl, rfl⟩

/-- Zephaniah 1:13 (Pym 62, 4013). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Het, .Yod, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Shin, .Samekh, .He],
    [.Vav, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Vav, .Bet, .Nun, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Vav],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Tav, .Vav],
    [.Alef, .Tav],
    [.Yod, .Yod, .Nun, .MemFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 62 ∧ verseTotal .Hebrew v0_12 = 4013 := ⟨rfl, rfl⟩

/-- Zephaniah 1:14 (Pym 48, 2349). -/
def v0_13 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Qof, .Resh, .Vav, .Bet],
    [.Vav, .Mem, .He, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Qof, .Vav, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Resh],
    [.Tsadi, .Resh, .Het],
    [.Shin, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 48 ∧ verseTotal .Hebrew v0_13 = 2349 := ⟨rfl, rfl⟩

/-- Zephaniah 1:15 (Pym 61, 2847). -/
def v0_14 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Ayin, .Bet, .Resh, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Vav, .Mem, .Tsadi, .Vav, .Qof, .He],
    [.Yod, .Vav, .MemFinal],
    [.Shin, .Alef, .He],
    [.Vav, .Mem, .Shin, .Vav, .Alef, .He],
    [.Yod, .Vav, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Alef, .Pe, .Lamed, .He],
    [.Yod, .Vav, .MemFinal],
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 61 ∧ verseTotal .Hebrew v0_14 = 2847 := ⟨rfl, rfl⟩

/-- Zephaniah 1:16 (Pym 40, 3525). -/
def v0_15 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Shin, .Vav, .Pe, .Resh],
    [.Vav, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Pe, .Nun, .Vav, .Tav],
    [.He, .Gimel, .Bet, .He, .Vav, .Tav]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 40 ∧ verseTotal .Hebrew v0_15 = 3525 := ⟨rfl, rfl⟩

/-- Zephaniah 1:17 (Pym 54, 2426). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Resh, .Tav, .Yod],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Kaf, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Tet, .Alef, .Vav],
    [.Vav, .Shin, .Pe, .KafFinal],
    [.Dalet, .Mem, .MemFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Vav, .Lamed, .Het, .Mem, .MemFinal],
    [.Kaf, .Gimel, .Lamed, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 54 ∧ verseTotal .Hebrew v0_16 = 2426 := ⟨rfl, rfl⟩

/-- Zephaniah 1:18 (Pym 83, 4713). -/
def v0_17 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Samekh, .Pe, .MemFinal],
    [.Gimel, .MemFinal],
    [.Zayin, .He, .Bet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Shin],
    [.Qof, .Nun, .Alef, .Tav, .Vav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .He],
    [.Alef, .KafFinal],
    [.Nun, .Bet, .He, .Lamed, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 83 ∧ verseTotal .Hebrew v0_17 = 4713 := ⟨rfl, rfl⟩

/-- Zephaniah 2:1 (Pym 22, 1800). -/
def v0_18 : VerseOf .Hebrew := [
    [.He, .Tav, .Qof, .Vav, .Shin, .Shin, .Vav],
    [.Vav, .Qof, .Vav, .Shin, .Vav],
    [.He, .Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Samekh, .PeFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 22 ∧ verseTotal .Hebrew v0_18 = 1800 := ⟨rfl, rfl⟩

/-- Zephaniah 2:2 (Pym 67, 2747). -/
def v0_19 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Lamed, .Dalet, .Tav],
    [.Het, .Qof],
    [.Kaf, .Mem, .TsadiFinal],
    [.Ayin, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 67 ∧ verseTotal .Hebrew v0_19 = 2747 := ⟨rfl, rfl⟩

/-- Zephaniah 2:3 (Pym 66, 4858). -/
def v0_20 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Nun, .Vav, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Vav],
    [.Pe, .Ayin, .Lamed, .Vav],
    [.Bet, .Qof, .Shin, .Vav],
    [.Tsadi, .Dalet, .Qof],
    [.Bet, .Qof, .Shin, .Vav],
    [.Ayin, .Nun, .Vav, .He],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Tav, .Samekh, .Tav, .Resh, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 66 ∧ verseTotal .Hebrew v0_20 = 4858 := ⟨rfl, rfl⟩

/-- Zephaniah 2:4 (Pym 53, 3918). -/
def v0_21 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .He],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Yod, .Gimel, .Resh, .Shin, .Vav, .He],
    [.Vav, .Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Tav, .Ayin, .Qof, .Resh]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 53 ∧ verseTotal .Hebrew v0_21 = 3918 := ⟨rfl, rfl⟩

/-- Zephaniah 2:5 (Pym 62, 3737). -/
def v0_22 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.Het, .Bet, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Gimel, .Vav, .Yod],
    [.Kaf, .Resh, .Tav, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod, .KafFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 62 ∧ verseTotal .Hebrew v0_22 = 3737 := ⟨rfl, rfl⟩

/-- Zephaniah 2:6 (Pym 30, 2677). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Het, .Bet, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Nun, .Vav, .Tav],
    [.Kaf, .Resh, .Tav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Resh, .Vav, .Tav],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 30 ∧ verseTotal .Hebrew v0_23 = 2677 := ⟨rfl, rfl⟩

/-- Zephaniah 2:7 (Pym 76, 4910). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Het, .Bet, .Lamed],
    [.Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Ayin, .Vav, .NunFinal],
    [.Bet, .Bet, .Tav, .Yod],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Yod, .Resh, .Bet, .Tsadi, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Qof, .Dalet, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Bet],
    [.Shin, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 76 ∧ verseTotal .Hebrew v0_24 = 4910 := ⟨rfl, rfl⟩

/-- Zephaniah 2:8 (Pym 52, 3460). -/
def v0_25 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Het, .Resh, .Pe, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Gimel, .Dalet, .Vav, .Pe, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Resh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Gimel, .Dalet, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 52 ∧ verseTotal .Hebrew v0_25 = 3460 := ⟨rfl, rfl⟩

/-- Zephaniah 2:9 (Pym 109, 6133). -/
def v0_26 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Samekh, .Dalet, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Kaf, .Ayin, .Mem, .Resh, .He],
    [.Mem, .Mem, .Shin, .Qof],
    [.Het, .Resh, .Vav, .Lamed],
    [.Vav, .Mem, .Kaf, .Resh, .He],
    [.Mem, .Lamed, .Het],
    [.Vav, .Shin, .Mem, .Mem, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Bet, .Zayin, .Vav, .MemFinal],
    [.Vav, .Yod, .Tav, .Resh],
    [.Gimel, .Vav, .Yod],
    [.Yod, .Nun, .Het, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 109 ∧ verseTotal .Hebrew v0_26 = 6133 := ⟨rfl, rfl⟩

/-- Zephaniah 2:10 (Pym 39, 2509). -/
def v0_27 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Gimel, .Alef, .Vav, .Nun, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Resh, .Pe, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 39 ∧ verseTotal .Hebrew v0_27 = 2509 := ⟨rfl, rfl⟩

/-- Zephaniah 2:11 (Pym 58, 2923). -/
def v0_28 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Zayin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 58 ∧ verseTotal .Hebrew v0_28 = 2923 := ⟨rfl, rfl⟩

/-- Zephaniah 2:12 (Pym 21, 1208). -/
def v0_29 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Vav, .Shin, .Yod, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet, .Yod],
    [.He, .Mem, .He]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 21 ∧ verseTotal .Hebrew v0_29 = 1208 := ⟨rfl, rfl⟩

/-- Zephaniah 2:13 (Pym 47, 2966). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Tsadi, .Yod, .He],
    [.Kaf, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 47 ∧ verseTotal .Hebrew v0_30 = 2966 := ⟨rfl, rfl⟩

/-- Zephaniah 2:14 (Pym 74, 4966). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Tsadi, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav, .Vav],
    [.Gimel, .Vav, .Yod],
    [.Gimel, .MemFinal],
    [.Qof, .Alef, .Tav],
    [.Gimel, .MemFinal],
    [.Qof, .Pe, .Dalet],
    [.Bet, .Kaf, .Pe, .Tav, .Resh, .Yod, .He],
    [.Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Yod, .Shin, .Vav, .Resh, .Resh],
    [.Bet, .Het, .Lamed, .Vav, .NunFinal],
    [.Het, .Resh, .Bet],
    [.Bet, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Zayin, .He],
    [.Ayin, .Resh, .He]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 74 ∧ verseTotal .Hebrew v0_31 = 4966 := ⟨rfl, rfl⟩

/-- Zephaniah 2:15 (Pym 84, 4606). -/
def v0_32 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Zayin, .He],
    [.He, .Yod, .Vav, .Shin, .Bet, .Tav],
    [.Lamed, .Bet, .Tet, .Het],
    [.He, .Alef, .Mem, .Resh, .He],
    [.Bet, .Lamed, .Bet, .Bet, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Pe, .Samekh, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Yod, .KafFinal],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Mem, .Resh, .Bet, .TsadiFinal],
    [.Lamed, .Het, .Yod, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Yod, .Shin, .Resh, .Qof],
    [.Yod, .Nun, .Yod, .Ayin],
    [.Yod, .Dalet, .Vav]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 84 ∧ verseTotal .Hebrew v0_32 = 4606 := ⟨rfl, rfl⟩

/-- Zephaniah 3:1 (Pym 22, 723). -/
def v0_33 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Mem, .Resh, .Alef, .He],
    [.Vav, .Nun, .Gimel, .Alef, .Lamed, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Yod, .Vav, .Nun, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 22 ∧ verseTotal .Hebrew v0_33 = 723 := ⟨rfl, rfl⟩

/-- Zephaniah 3:2 (Pym 44, 1567). -/
def v0_34 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .He],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Bet, .Tet, .Het, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .He],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Bet, .He]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 44 ∧ verseTotal .Hebrew v0_34 = 1567 := ⟨rfl, rfl⟩

/-- Zephaniah 3:3 (Pym 41, 3103). -/
def v0_35 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .He],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Shin, .Alef, .Gimel, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Zayin, .Alef, .Bet, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Gimel, .Resh, .Mem, .Vav],
    [.Lamed, .Bet, .Qof, .Resh]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 41 ∧ verseTotal .Hebrew v0_35 = 3103 := ⟨rfl, rfl⟩

/-- Zephaniah 3:4 (Pym 40, 2292). -/
def v0_36 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Yod, .Alef, .Yod, .He],
    [.Pe, .Het, .Zayin, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Gimel, .Dalet, .Vav, .Tav],
    [.Kaf, .He, .Nun, .Yod, .He],
    [.Het, .Lamed, .Lamed, .Vav],
    [.Qof, .Dalet, .Shin],
    [.Het, .Mem, .Samekh, .Vav],
    [.Tav, .Vav, .Resh, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 40 ∧ verseTotal .Hebrew v0_36 = 2292 := ⟨rfl, rfl⟩

/-- Zephaniah 3:5 (Pym 62, 4096). -/
def v0_37 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Dalet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Ayin, .Vav, .Lamed],
    [.Bet, .Shin, .Tav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 62 ∧ verseTotal .Hebrew v0_37 = 4096 := ⟨rfl, rfl⟩

/-- Zephaniah 3:6 (Pym 62, 4488). -/
def v0_38 : VerseOf .Hebrew := [
    [.He, .Kaf, .Resh, .Tav, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Vav],
    [.Pe, .Nun, .Vav, .Tav, .MemFinal],
    [.He, .Het, .Resh, .Bet, .Tav, .Yod],
    [.Het, .Vav, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Nun, .Tsadi, .Dalet, .Vav],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 62 ∧ verseTotal .Hebrew v0_38 = 4488 := ⟨rfl, rfl⟩

/-- Zephaniah 3:7 (Pym 74, 6449). -/
def v0_39 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .KafFinal],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Alef, .Vav, .Tav, .Yod],
    [.Tav, .Qof, .Het, .Yod],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Mem, .Ayin, .Vav, .Nun, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Kaf, .NunFinal],
    [.He, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.He, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 74 ∧ verseTotal .Hebrew v0_39 = 6449 := ⟨rfl, rfl⟩

/-- Zephaniah 3:8 (Pym 94, 4912). -/
def v0_40 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Het, .Kaf, .Vav],
    [.Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Qof, .Vav, .Mem, .Yod],
    [.Lamed, .Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Qof, .Bet, .Tsadi, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .Ayin, .Mem, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Shin],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 94 ∧ verseTotal .Hebrew v0_40 = 4912 := ⟨rfl, rfl⟩

/-- Zephaniah 3:9 (Pym 47, 2407). -/
def v0_41 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Alef, .He, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Shin, .Pe, .He],
    [.Bet, .Resh, .Vav, .Resh, .He],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Kaf, .Lamed, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Vav],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 47 ∧ verseTotal .Hebrew v0_41 = 2407 := ⟨rfl, rfl⟩

/-- Zephaniah 3:10 (Pym 33, 2813). -/
def v0_42 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Nun, .He, .Resh, .Yod],
    [.Kaf, .Vav, .Shin],
    [.Ayin, .Tav, .Resh, .Yod],
    [.Bet, .Tav],
    [.Pe, .Vav, .Tsadi, .Yod],
    [.Yod, .Vav, .Bet, .Lamed, .Vav, .NunFinal],
    [.Mem, .Nun, .Het, .Tav, .Yod]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 33 ∧ verseTotal .Hebrew v0_42 = 2813 := ⟨rfl, rfl⟩

/-- Zephaniah 3:11 (Pym 80, 5414). -/
def v0_43 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Shin, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Lamed, .Yod, .Lamed, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Shin, .Ayin, .Tav],
    [.Bet, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Zayin, .Yod],
    [.Gimel, .Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Pe, .Yod],
    [.Lamed, .Gimel, .Bet, .He, .He],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 80 ∧ verseTotal .Hebrew v0_43 = 5414 := ⟨rfl, rfl⟩

/-- Zephaniah 3:12 (Pym 31, 1974). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Alef, .Resh, .Tav, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Ayin, .MemFinal],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Dalet, .Lamed],
    [.Vav, .Het, .Samekh, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 31 ∧ verseTotal .Hebrew v0_44 = 1974 := ⟨rfl, rfl⟩

/-- Zephaniah 3:13 (Pym 75, 5018). -/
def v0_45 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Kaf, .Zayin, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Tav, .Resh, .Mem, .Yod, .Tav],
    [.Kaf, .Yod],
    [.He, .Mem, .He],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Resh, .Bet, .Tsadi, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 75 ∧ verseTotal .Hebrew v0_45 = 5018 := ⟨rfl, rfl⟩

/-- Zephaniah 3:14 (Pym 41, 3203). -/
def v0_46 : VerseOf .Hebrew := [
    [.Resh, .Nun, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Het, .Yod],
    [.Vav, .Ayin, .Lamed, .Zayin, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet],
    [.Bet, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 41 ∧ verseTotal .Hebrew v0_46 = 3203 := ⟨rfl, rfl⟩

/-- Zephaniah 3:15 (Pym 50, 2911). -/
def v0_47 : VerseOf .Hebrew := [
    [.He, .Samekh, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Pe, .Nun, .He],
    [.Alef, .Yod, .Bet, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Resh, .Ayin],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 50 ∧ verseTotal .Hebrew v0_47 = 2911 := ⟨rfl, rfl⟩

/-- Zephaniah 3:16 (Pym 40, 2121). -/
def v0_48 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Pe, .Vav],
    [.Yod, .Dalet, .Yod, .KafFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 40 ∧ verseTotal .Hebrew v0_48 = 2121 := ⟨rfl, rfl⟩

/-- Zephaniah 3:17 (Pym 59, 3512). -/
def v0_49 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Yod, .Vav, .Shin, .Yod, .Ayin],
    [.Yod, .Shin, .Yod, .Shin],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Yod, .Het, .Resh, .Yod, .Shin],
    [.Bet, .Alef, .He, .Bet, .Tav, .Vav],
    [.Yod, .Gimel, .Yod, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Resh, .Nun, .He]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 59 ∧ verseTotal .Hebrew v0_49 = 3512 := ⟨rfl, rfl⟩

/-- Zephaniah 3:18 (Pym 32, 2050). -/
def v0_50 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Gimel, .Yod],
    [.Mem, .Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Samekh, .Pe, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.He, .Yod, .Vav],
    [.Mem, .Shin, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Het, .Resh, .Pe, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 32 ∧ verseTotal .Hebrew v0_50 = 2050 := ⟨rfl, rfl⟩

/-- Zephaniah 3:19 (Pym 73, 6025). -/
def v0_51 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Nun, .Yod, .KafFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Tsadi, .Lamed, .Ayin, .He],
    [.Vav, .He, .Nun, .Dalet, .Het, .He],
    [.Alef, .Qof, .Bet, .TsadiFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .MemFinal],
    [.Lamed, .Tav, .He, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Shin, .Tav, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 73 ∧ verseTotal .Hebrew v0_51 = 6025 := ⟨rfl, rfl⟩

/-- Zephaniah 3:20 (Pym 83, 6361). -/
def v0_52 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tav],
    [.Qof, .Bet, .Tsadi, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Vav, .Lamed, .Tav, .He, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Shin, .Vav, .Bet, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 83 ∧ verseTotal .Hebrew v0_52 = 6361 := ⟨rfl, rfl⟩
