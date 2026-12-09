/-!
# The Tapestry — Tanakh 12-Isa, part 4 of 4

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


/-- Isaiah 62:1 (Pym 61, 3595). -/
def v3_0 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Het, .Shin, .He],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Qof, .Vav, .Tet],
    [.Ayin, .Dalet],
    [.Yod, .Tsadi, .Alef],
    [.Kaf, .Nun, .Gimel, .He],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Yod, .Shin, .Vav, .Ayin, .Tav, .He],
    [.Kaf, .Lamed, .Pe, .Yod, .Dalet],
    [.Yod, .Bet, .Ayin, .Resh]
  ]
theorem v3_0_pair : verseCount .Hebrew v3_0 = 61 ∧ verseTotal .Hebrew v3_0 = 3595 := ⟨rfl, rfl⟩

/-- Isaiah 62:2 (Pym 50, 2528). -/
def v3_1 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Het, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Qof, .Bet, .Nun, .Vav]
  ]
theorem v3_1_pair : verseCount .Hebrew v3_1 = 50 ∧ verseTotal .Hebrew v3_1 = 2528 := ⟨rfl, rfl⟩

/-- Isaiah 62:3 (Pym 39, 2734). -/
def v3_2 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Nun, .Vav, .PeFinal],
    [.Mem, .Lamed, .Vav, .Kaf, .He],
    [.Bet, .Kaf, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v3_2_pair : verseCount .Hebrew v3_2 = 39 ∧ verseTotal .Hebrew v3_2 = 2734 := ⟨rfl, rfl⟩

/-- Isaiah 62:4 (Pym 80, 3717). -/
def v3_3 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Vav, .Lamed, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Mem, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .KafFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Bet, .He],
    [.Vav, .Lamed, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Bet, .Ayin, .Vav, .Lamed, .He],
    [.Kaf, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .KafFinal],
    [.Vav, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Tav, .Bet, .Ayin, .Lamed]
  ]
theorem v3_3_pair : verseCount .Hebrew v3_3 = 80 ∧ verseTotal .Hebrew v3_3 = 3717 := ⟨rfl, rfl⟩

/-- Isaiah 62:5 (Pym 51, 3102). -/
def v3_4 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Bet, .Ayin, .Lamed],
    [.Bet, .Het, .Vav, .Resh],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Yod, .Bet, .Ayin, .Lamed, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Mem, .Shin, .Vav, .Shin],
    [.Het, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Yod, .Shin, .Yod, .Shin],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v3_4_pair : verseCount .Hebrew v3_4 = 51 ∧ verseTotal .Hebrew v3_4 = 3102 := ⟨rfl, rfl⟩

/-- Isaiah 62:6 (Pym 70, 4339). -/
def v3_5 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Het, .Vav, .Mem, .Tav, .Yod, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Het, .Shin, .Vav],
    [.He, .Mem, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Mem, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v3_5_pair : verseCount .Hebrew v3_5 = 70 ∧ verseTotal .Hebrew v3_5 = 4339 := ⟨rfl, rfl⟩

/-- Isaiah 62:7 (Pym 42, 3353). -/
def v3_6 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Nun, .Vav],
    [.Dalet, .Mem, .Yod],
    [.Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Yod, .Kaf, .Vav, .Nun, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .He, .Lamed, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_6_pair : verseCount .Hebrew v3_6 = 42 ∧ verseTotal .Hebrew v3_6 = 3353 := ⟨rfl, rfl⟩

/-- Isaiah 62:8 (Pym 75, 5177). -/
def v3_7 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Ayin, .Zayin, .Vav],
    [.Alef, .MemFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Gimel, .Nun, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Shin, .Tav, .Vav],
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Tav, .Yod, .Resh, .Vav, .Shin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin, .Tav],
    [.Bet, .Vav]
  ]
theorem v3_7_pair : verseCount .Hebrew v3_7 = 75 ∧ verseTotal .Hebrew v3_7 = 5177 := ⟨rfl, rfl⟩

/-- Isaiah 62:9 (Pym 47, 2898). -/
def v3_8 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh, .Pe, .Yod, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Vav, .He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Qof, .Bet, .Tsadi, .Yod, .Vav],
    [.Yod, .Shin, .Tav, .He, .Vav],
    [.Bet, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Qof, .Dalet, .Shin, .Yod]
  ]
theorem v3_8_pair : verseCount .Hebrew v3_8 = 47 ∧ verseTotal .Hebrew v3_8 = 2898 := ⟨rfl, rfl⟩

/-- Isaiah 62:10 (Pym 56, 2910). -/
def v3_9 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Vav],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Pe, .Nun, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.Samekh, .Lamed, .Vav],
    [.Samekh, .Lamed, .Vav],
    [.He, .Mem, .Samekh, .Lamed, .He],
    [.Samekh, .Qof, .Lamed, .Vav],
    [.Mem, .Alef, .Bet, .NunFinal],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Nun, .Samekh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v3_9_pair : verseCount .Hebrew v3_9 = 56 ∧ verseTotal .Hebrew v3_9 = 2910 := ⟨rfl, rfl⟩

/-- Isaiah 62:11 (Pym 62, 4092). -/
def v3_10 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Mem, .Yod, .Ayin],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Shin, .Ayin, .KafFinal],
    [.Bet, .Alef],
    [.He, .Nun, .He],
    [.Shin, .Kaf, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Pe, .Ayin, .Lamed, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v3_10_pair : verseCount .Hebrew v3_10 = 62 ∧ verseTotal .Hebrew v3_10 = 4092 := ⟨rfl, rfl⟩

/-- Isaiah 62:12 (Pym 45, 2310). -/
def v3_11 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Gimel, .Alef, .Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .KafFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Dalet, .Resh, .Vav, .Shin, .He],
    [.Ayin, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Zayin, .Bet, .He]
  ]
theorem v3_11_pair : verseCount .Hebrew v3_11 = 45 ∧ verseTotal .Hebrew v3_11 = 2310 := ⟨rfl, rfl⟩

/-- Isaiah 63:1 (Pym 66, 2803). -/
def v3_12 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .He],
    [.Bet, .Alef],
    [.Mem, .Alef, .Dalet, .Vav, .MemFinal],
    [.Het, .Mem, .Vav, .TsadiFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Mem, .Bet, .Tsadi, .Resh, .He],
    [.Zayin, .He],
    [.He, .Dalet, .Vav, .Resh],
    [.Bet, .Lamed, .Bet, .Vav, .Shin, .Vav],
    [.Tsadi, .Ayin, .He],
    [.Bet, .Resh, .Bet],
    [.Kaf, .Het, .Vav],
    [.Alef, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Resh, .Bet],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v3_12_pair : verseCount .Hebrew v3_12 = 66 ∧ verseTotal .Hebrew v3_12 = 2803 := ⟨rfl, rfl⟩

/-- Isaiah 63:2 (Pym 26, 1247). -/
def v3_13 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Lamed, .Bet, .Vav, .Shin, .KafFinal],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Dalet, .Resh, .KafFinal],
    [.Bet, .Gimel, .Tav]
  ]
theorem v3_13_pair : verseCount .Hebrew v3_13 = 26 ∧ verseTotal .Hebrew v3_13 = 1247 := ⟨rfl, rfl⟩

/-- Isaiah 63:3 (Pym 77, 4350). -/
def v3_14 : VerseOf .Hebrew := [
    [.Pe, .Vav, .Resh, .He],
    [.Dalet, .Resh, .Kaf, .Tav, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Vav, .Mem, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Dalet, .Resh, .Kaf, .MemFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Vav, .Alef, .Resh, .Mem, .Samekh, .MemFinal],
    [.Bet, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Zayin],
    [.Nun, .Tsadi, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Bet, .Vav, .Shin, .Yod],
    [.Alef, .Gimel, .Alef, .Lamed, .Tav, .Yod]
  ]
theorem v3_14_pair : verseCount .Hebrew v3_14 = 77 ∧ verseTotal .Hebrew v3_14 = 4350 := ⟨rfl, rfl⟩

/-- Isaiah 63:4 (Pym 24, 1134). -/
def v3_15 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Nun, .Qof, .MemFinal],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Vav, .Shin, .Nun, .Tav],
    [.Gimel, .Alef, .Vav, .Lamed, .Yod],
    [.Bet, .Alef, .He]
  ]
theorem v3_15_pair : verseCount .Hebrew v3_15 = 24 ∧ verseTotal .Hebrew v3_15 = 1134 := ⟨rfl, rfl⟩

/-- Isaiah 63:5 (Pym 52, 3527). -/
def v3_16 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Tet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Shin, .Tav, .Vav, .Mem, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Samekh, .Vav, .Mem, .KafFinal],
    [.Vav, .Tav, .Vav, .Shin, .Ayin],
    [.Lamed, .Yod],
    [.Zayin, .Resh, .Ayin, .Yod],
    [.Vav, .Het, .Mem, .Tav, .Yod],
    [.He, .Yod, .Alef],
    [.Samekh, .Mem, .Kaf, .Tav, .Nun, .Yod]
  ]
theorem v3_16_pair : verseCount .Hebrew v3_16 = 52 ∧ verseTotal .Hebrew v3_16 = 3527 := ⟨rfl, rfl⟩

/-- Isaiah 63:6 (Pym 38, 2091). -/
def v3_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Samekh],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Vav, .Alef, .Shin, .Kaf, .Resh, .MemFinal],
    [.Bet, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Vav, .Resh, .Yod, .Dalet],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Tsadi, .Het, .MemFinal]
  ]
theorem v3_17_pair : verseCount .Hebrew v3_17 = 38 ∧ verseTotal .Hebrew v3_17 = 2091 := ⟨rfl, rfl⟩

/-- Isaiah 63:7 (Pym 75, 4455). -/
def v3_18 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Zayin, .Kaf, .Yod, .Resh],
    [.Tav, .He, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Mem, .Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Resh, .Bet],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Mem, .Lamed, .MemFinal],
    [.Kaf, .Resh, .Het, .Mem, .Yod, .Vav],
    [.Vav, .Kaf, .Resh, .Bet],
    [.Het, .Samekh, .Dalet, .Yod, .Vav]
  ]
theorem v3_18_pair : verseCount .Hebrew v3_18 = 75 ∧ verseTotal .Hebrew v3_18 = 4455 := ⟨rfl, rfl⟩

/-- Isaiah 63:8 (Pym 37, 1759). -/
def v3_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.He, .Mem, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Qof, .Resh, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v3_19_pair : verseCount .Hebrew v3_19 = 37 ∧ verseTotal .Hebrew v3_19 = 1759 := ⟨rfl, rfl⟩

/-- Isaiah 63:9 (Pym 67, 3579). -/
def v3_20 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Tsadi, .Resh, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tsadi, .Resh],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Pe, .Nun, .Yod, .Vav],
    [.He, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Bet, .Alef, .He, .Bet, .Tav, .Vav],
    [.Vav, .Bet, .Het, .Mem, .Lamed, .Tav, .Vav],
    [.He, .Vav, .Alef],
    [.Gimel, .Alef, .Lamed, .MemFinal],
    [.Vav, .Yod, .Nun, .Tet, .Lamed, .MemFinal],
    [.Vav, .Yod, .Nun, .Shin, .Alef, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_20_pair : verseCount .Hebrew v3_20 = 67 ∧ verseTotal .Hebrew v3_20 = 3579 := ⟨rfl, rfl⟩

/-- Isaiah 63:10 (Pym 43, 1928). -/
def v3_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Tsadi, .Bet, .Vav],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Vav, .Yod, .Bet],
    [.He, .Vav, .Alef],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v3_21_pair : verseCount .Hebrew v3_21 = 43 ∧ verseTotal .Hebrew v3_21 = 1928 := ⟨rfl, rfl⟩

/-- Isaiah 63:11 (Pym 58, 3725). -/
def v3_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Yod, .He],
    [.He, .Mem, .Ayin, .Lamed, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Yod],
    [.Tsadi, .Alef, .Nun, .Vav],
    [.Alef, .Yod, .He],
    [.He, .Shin, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v3_22_pair : verseCount .Hebrew v3_22 = 58 ∧ verseTotal .Hebrew v3_22 = 3725 := ⟨rfl, rfl⟩

/-- Isaiah 63:12 (Pym 49, 3782). -/
def v3_23 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Yod, .Mem, .Yod, .NunFinal],
    [.Mem, .Shin, .He],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .Vav],
    [.Bet, .Vav, .Qof, .Ayin],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_23_pair : verseCount .Hebrew v3_23 = 49 ∧ verseTotal .Hebrew v3_23 = 3782 := ⟨rfl, rfl⟩

/-- Isaiah 63:13 (Pym 28, 1790). -/
def v3_24 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Tav, .He, .Mem, .Vav, .Tav],
    [.Kaf, .Samekh, .Vav, .Samekh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav]
  ]
theorem v3_24_pair : verseCount .Hebrew v3_24 = 28 ∧ verseTotal .Hebrew v3_24 = 1790 := ⟨rfl, rfl⟩

/-- Isaiah 63:14 (Pym 49, 4554). -/
def v3_25 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .He, .Mem, .He],
    [.Bet, .Bet, .Qof, .Ayin, .He],
    [.Tav, .Resh, .Dalet],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Nun, .Yod, .Het, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.Nun, .He, .Gimel, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Tav, .Pe, .Alef, .Resh, .Tav]
  ]
theorem v3_25_pair : verseCount .Hebrew v3_25 = 49 ∧ verseTotal .Hebrew v3_25 = 4554 := ⟨rfl, rfl⟩

/-- Isaiah 63:15 (Pym 65, 4650). -/
def v3_26 : VerseOf .Hebrew := [
    [.He, .Bet, .Tet],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Mem, .Zayin, .Bet, .Lamed],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Vav, .Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal],
    [.Alef, .Yod, .He],
    [.Qof, .Nun, .Alef, .Tav, .KafFinal],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal],
    [.He, .Mem, .Vav, .NunFinal],
    [.Mem, .Ayin, .Yod, .KafFinal],
    [.Vav, .Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod],
    [.He, .Tav, .Alef, .Pe, .Qof, .Vav]
  ]
theorem v3_26_pair : verseCount .Hebrew v3_26 = 65 ∧ verseTotal .Hebrew v3_26 = 4650 := ⟨rfl, rfl⟩

/-- Isaiah 63:16 (Pym 63, 2965). -/
def v3_27 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Yod, .Resh, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Gimel, .Alef, .Lamed, .Nun, .Vav],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v3_27_pair : verseCount .Hebrew v3_27 = 63 ∧ verseTotal .Hebrew v3_27 = 2965 := ⟨rfl, rfl⟩

/-- Isaiah 63:17 (Pym 54, 4331). -/
def v3_28 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Tav, .Ayin, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Tav, .Qof, .Shin, .Yod, .Het],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Mem, .Yod, .Resh, .Alef, .Tav, .KafFinal],
    [.Shin, .Vav, .Bet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Shin, .Bet, .Tet, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal]
  ]
theorem v3_28_pair : verseCount .Hebrew v3_28 = 54 ∧ verseTotal .Hebrew v3_28 = 4331 := ⟨rfl, rfl⟩

/-- Isaiah 63:18 (Pym 30, 2434). -/
def v3_29 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tsadi, .Ayin, .Resh],
    [.Yod, .Resh, .Shin, .Vav],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Tsadi, .Resh, .Yod, .Nun, .Vav],
    [.Bet, .Vav, .Samekh, .Samekh, .Vav],
    [.Mem, .Qof, .Dalet, .Shin, .KafFinal]
  ]
theorem v3_29_pair : verseCount .Hebrew v3_29 = 30 ∧ verseTotal .Hebrew v3_29 = 2434 := ⟨rfl, rfl⟩

/-- Isaiah 63:19 (Pym 60, 4366). -/
def v3_30 : VerseOf .Hebrew := [
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Shin, .Lamed, .Tav],
    [.Bet, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Vav, .Alef],
    [.Qof, .Resh, .Ayin, .Tav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Tav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Nun, .Zayin, .Lamed, .Vav]
  ]
theorem v3_30_pair : verseCount .Hebrew v3_30 = 60 ∧ verseTotal .Hebrew v3_30 = 4366 := ⟨rfl, rfl⟩

/-- Isaiah 64:1 (Pym 48, 2776). -/
def v3_31 : VerseOf .Hebrew := [
    [.Kaf, .Qof, .Dalet, .Het],
    [.Alef, .Shin],
    [.He, .Mem, .Samekh, .Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Bet, .Ayin, .He],
    [.Alef, .Shin],
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav]
  ]
theorem v3_31_pair : verseCount .Hebrew v3_31 = 48 ∧ verseTotal .Hebrew v3_31 = 2776 := ⟨rfl, rfl⟩

/-- Isaiah 64:2 (Pym 35, 2815). -/
def v3_32 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Shin, .Vav, .Tav, .KafFinal],
    [.Nun, .Vav, .Resh, .Alef, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Vav, .He],
    [.Yod, .Resh, .Dalet, .Tav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Nun, .Zayin, .Lamed, .Vav]
  ]
theorem v3_32_pair : verseCount .Hebrew v3_32 = 35 ∧ verseTotal .Hebrew v3_32 = 2815 := ⟨rfl, rfl⟩

/-- Isaiah 64:3 (Pym 50, 2589). -/
def v3_33 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Alef],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Ayin, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Vav, .Lamed, .Tav, .KafFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Het, .Kaf, .He],
    [.Lamed, .Vav]
  ]
theorem v3_33_pair : verseCount .Hebrew v3_33 = 50 ∧ verseTotal .Hebrew v3_33 = 2589 := ⟨rfl, rfl⟩

/-- Isaiah 64:4 (Pym 53, 4478). -/
def v3_34 : VerseOf .Hebrew := [
    [.Pe, .Gimel, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Shin, .Shin],
    [.Vav, .Ayin, .Shin, .He],
    [.Tsadi, .Dalet, .Qof],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Yod, .Zayin, .Kaf, .Resh, .Vav, .KafFinal],
    [.He, .NunFinal],
    [.Alef, .Tav, .He],
    [.Qof, .Tsadi, .Pe, .Tav],
    [.Vav, .Nun, .Het, .Tet, .Alef],
    [.Bet, .He, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Nun, .Vav, .Shin, .Ayin]
  ]
theorem v3_34_pair : verseCount .Hebrew v3_34 = 53 ∧ verseTotal .Hebrew v3_34 = 4478 := ⟨rfl, rfl⟩

/-- Isaiah 64:5 (Pym 57, 2224). -/
def v3_35 : VerseOf .Hebrew := [
    [.Vav, .Nun, .He, .Yod],
    [.Kaf, .Tet, .Mem, .Alef],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Kaf, .Bet, .Gimel, .Dalet],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Bet, .Lamed],
    [.Kaf, .Ayin, .Lamed, .He],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Ayin, .Vav, .Nun, .Nun, .Vav],
    [.Kaf, .Resh, .Vav, .Het],
    [.Yod, .Shin, .Alef, .Nun, .Vav]
  ]
theorem v3_35_pair : verseCount .Hebrew v3_35 = 57 ∧ verseTotal .Hebrew v3_35 = 2224 := ⟨rfl, rfl⟩

/-- Isaiah 64:6 (Pym 56, 3934). -/
def v3_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Vav, .Resh, .Alef],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Mem, .Tav, .Ayin, .Vav, .Resh, .Resh],
    [.Lamed, .He, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Samekh, .Tav, .Resh, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Tav, .Mem, .Vav, .Gimel, .Nun, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Vav, .Nun, .Nun, .Vav]
  ]
theorem v3_36_pair : verseCount .Hebrew v3_36 = 56 ∧ verseTotal .Hebrew v3_36 = 3934 := ⟨rfl, rfl⟩

/-- Isaiah 64:7 (Pym 46, 2679). -/
def v3_37 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.He, .Het, .Mem, .Resh],
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .Tsadi, .Resh, .Nun, .Vav],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v3_37_pair : verseCount .Hebrew v3_37 = 46 ∧ verseTotal .Hebrew v3_37 = 2679 := ⟨rfl, rfl⟩

/-- Isaiah 64:8 (Pym 42, 2098). -/
def v3_38 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Qof, .Tsadi, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Lamed, .Ayin, .Dalet],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.He, .NunFinal],
    [.He, .Bet, .Tet],
    [.Nun, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v3_38_pair : verseCount .Hebrew v3_38 = 42 ∧ verseTotal .Hebrew v3_38 = 2098 := ⟨rfl, rfl⟩

/-- Isaiah 64:9 (Pym 36, 2764). -/
def v3_39 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Yod],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.He, .Yod, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Shin, .Mem, .Mem, .He]
  ]
theorem v3_39_pair : verseCount .Hebrew v3_39 = 36 ∧ verseTotal .Hebrew v3_39 = 2764 := ⟨rfl, rfl⟩

/-- Isaiah 64:10 (Pym 58, 4886). -/
def v3_40 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Qof, .Dalet, .Shin, .Nun, .Vav],
    [.Vav, .Tav, .Pe, .Alef, .Resh, .Tav, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Lamed, .Vav, .KafFinal],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.He, .Yod, .He],
    [.Lamed, .Shin, .Resh, .Pe, .Tav],
    [.Alef, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Het, .Mem, .Dalet, .Yod, .Nun, .Vav],
    [.He, .Yod, .He],
    [.Lamed, .Het, .Resh, .Bet, .He]
  ]
theorem v3_40_pair : verseCount .Hebrew v3_40 = 58 ∧ verseTotal .Hebrew v3_40 = 4886 := ⟨rfl, rfl⟩

/-- Isaiah 64:11 (Pym 30, 2562). -/
def v3_41 : VerseOf .Hebrew := [
    [.He, .Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Tav, .Tav, .Alef, .Pe, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Het, .Shin, .He],
    [.Vav, .Tav, .Ayin, .Nun, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v3_41_pair : verseCount .Hebrew v3_41 = 30 ∧ verseTotal .Hebrew v3_41 = 2562 := ⟨rfl, rfl⟩

/-- Isaiah 65:1 (Pym 55, 4097). -/
def v3_42 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Resh, .Shin, .Tav, .Yod],
    [.Lamed, .Lamed, .Vav, .Alef],
    [.Shin, .Alef, .Lamed, .Vav],
    [.Nun, .Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .Lamed, .Alef],
    [.Bet, .Qof, .Shin, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef],
    [.Bet, .Shin, .Mem, .Yod]
  ]
theorem v3_42_pair : verseCount .Hebrew v3_42 = 55 ∧ verseTotal .Hebrew v3_42 = 4097 := ⟨rfl, rfl⟩

/-- Isaiah 65:2 (Pym 48, 3133). -/
def v3_43 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Samekh, .Vav, .Resh, .Resh],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Alef, .Het, .Resh],
    [.Mem, .Het, .Shin, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v3_43_pair : verseCount .Hebrew v3_43 = 48 ∧ verseTotal .Hebrew v3_43 = 3133 := ⟨rfl, rfl⟩

/-- Isaiah 65:3 (Pym 49, 2651). -/
def v3_44 : VerseOf .Hebrew := [
    [.He, .Ayin, .MemFinal],
    [.He, .Mem, .Kaf, .Ayin, .Yod, .Samekh, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Bet, .Gimel, .Nun, .Vav, .Tav],
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v3_44_pair : verseCount .Hebrew v3_44 = 49 ∧ verseTotal .Hebrew v3_44 = 2651 := ⟨rfl, rfl⟩

/-- Isaiah 65:4 (Pym 53, 2723). -/
def v3_45 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Tsadi, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.He, .Het, .Zayin, .Yod, .Resh],
    [.Vav, .Pe, .Resh, .Qof],
    [.Pe, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v3_45_pair : verseCount .Hebrew v3_45 = 53 ∧ verseTotal .Hebrew v3_45 = 2723 := ⟨rfl, rfl⟩

/-- Isaiah 65:5 (Pym 50, 3744). -/
def v3_46 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Shin],
    [.Bet, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin, .Tav, .Yod, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .NunFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Alef, .Shin],
    [.Yod, .Qof, .Dalet, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v3_46_pair : verseCount .Hebrew v3_46 = 50 ∧ verseTotal .Hebrew v3_46 = 3744 := ⟨rfl, rfl⟩

/-- Isaiah 65:6 (Pym 39, 2903). -/
def v3_47 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Tav, .Vav, .Bet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Shin, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Vav, .Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Het, .Yod, .Qof, .MemFinal]
  ]
theorem v3_47_pair : verseCount .Hebrew v3_47 = 39 ∧ verseTotal .Hebrew v3_47 = 2903 := ⟨rfl, rfl⟩

/-- Isaiah 65:7 (Pym 80, 5918). -/
def v3_48 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Vav, .Nun, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Tet, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Het, .Resh, .Pe, .Vav, .Nun, .Yod],
    [.Vav, .Mem, .Dalet, .Tav, .Yod],
    [.Pe, .Ayin, .Lamed, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Nun, .He],
    [.Ayin, .Lamed],
    [.Het, .Yod, .Qof, .MemFinal]
  ]
theorem v3_48_pair : verseCount .Hebrew v3_48 = 80 ∧ verseTotal .Hebrew v3_48 = 5918 := ⟨rfl, rfl⟩

/-- Isaiah 65:8 (Pym 77, 5878). -/
def v3_49 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Bet, .Alef, .Shin, .Kaf, .Vav, .Lamed],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Het, .Yod, .Tav, .He, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Kaf, .He],
    [.Bet, .Vav],
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Het, .Yod, .Tav],
    [.He, .Kaf, .Lamed]
  ]
theorem v3_49_pair : verseCount .Hebrew v3_49 = 77 ∧ verseTotal .Hebrew v3_49 = 5878 := ⟨rfl, rfl⟩

/-- Isaiah 65:9 (Pym 53, 3404). -/
def v3_50 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Mem, .Yod, .Ayin, .Qof, .Bet],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Vav, .Resh, .Shin],
    [.He, .Resh, .Yod],
    [.Vav, .Yod, .Resh, .Shin, .Vav, .He],
    [.Bet, .Het, .Yod, .Resh, .Yod],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Shin, .Mem, .He]
  ]
theorem v3_50_pair : verseCount .Hebrew v3_50 = 53 ∧ verseTotal .Hebrew v3_50 = 3404 := ⟨rfl, rfl⟩

/-- Isaiah 65:10 (Pym 44, 3176). -/
def v3_51 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Shin, .Resh, .Vav, .NunFinal],
    [.Lamed, .Nun, .Vav, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Ayin, .Mem, .Qof],
    [.Ayin, .Kaf, .Vav, .Resh],
    [.Lamed, .Resh, .Bet, .TsadiFinal],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .Shin, .Vav, .Nun, .Yod]
  ]
theorem v3_51_pair : verseCount .Hebrew v3_51 = 44 ∧ verseTotal .Hebrew v3_51 = 3176 := ⟨rfl, rfl⟩

/-- Isaiah 65:11 (Pym 55, 3197). -/
def v3_52 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Kaf, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.He, .Ayin, .Resh, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Dalet],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .He, .Mem, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Lamed, .Mem, .Nun, .Yod],
    [.Mem, .Mem, .Samekh, .KafFinal]
  ]
theorem v3_52_pair : verseCount .Hebrew v3_52 = 55 ∧ verseTotal .Hebrew v3_52 = 3197 := ⟨rfl, rfl⟩

/-- Isaiah 65:12 (Pym 87, 8006). -/
def v3_53 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet],
    [.Vav, .Kaf, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Tet, .Bet, .Het],
    [.Tav, .Kaf, .Resh, .Ayin, .Vav],
    [.Yod, .Ayin, .NunFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Yod, .Tav, .MemFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Vav, .Tav, .Ayin, .Shin, .Vav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .Het, .Resh, .Tav, .MemFinal]
  ]
theorem v3_53_pair : verseCount .Hebrew v3_53 = 87 ∧ verseTotal .Hebrew v3_53 = 8006 := ⟨rfl, rfl⟩

/-- Isaiah 65:13 (Pym 77, 5306). -/
def v3_54 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Resh, .Ayin, .Bet, .Vav],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Tsadi, .Mem, .Alef, .Vav],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Bet, .Shin, .Vav]
  ]
theorem v3_54_pair : verseCount .Hebrew v3_54 = 77 ∧ verseTotal .Hebrew v3_54 = 5306 := ⟨rfl, rfl⟩

/-- Isaiah 65:14 (Pym 46, 2957). -/
def v3_55 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Resh, .Nun, .Vav],
    [.Mem, .Tet, .Vav, .Bet],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Tsadi, .Ayin, .Qof, .Vav],
    [.Mem, .Kaf, .Alef, .Bet],
    [.Lamed, .Bet],
    [.Vav, .Mem, .Shin, .Bet, .Resh],
    [.Resh, .Vav, .Het],
    [.Tav, .Yod, .Lamed, .Yod, .Lamed, .Vav]
  ]
theorem v3_55_pair : verseCount .Hebrew v3_55 = 46 ∧ verseTotal .Hebrew v3_55 = 2957 := ⟨rfl, rfl⟩

/-- Isaiah 65:15 (Pym 52, 3142). -/
def v3_56 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Het, .Tav, .MemFinal],
    [.Shin, .Mem, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Bet, .Vav, .Ayin, .He],
    [.Lamed, .Bet, .Het, .Yod, .Resh, .Yod],
    [.Vav, .He, .Mem, .Yod, .Tav, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Alef, .Het, .Resh]
  ]
theorem v3_56_pair : verseCount .Hebrew v3_56 = 52 ∧ verseTotal .Hebrew v3_56 = 3142 := ⟨rfl, rfl⟩

/-- Isaiah 65:16 (Pym 80, 6488). -/
def v3_57 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Tav, .Bet, .Resh, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Tav, .Bet, .Resh, .KafFinal],
    [.Bet, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Mem, .NunFinal],
    [.Vav, .He, .Nun, .Shin, .Bet, .Ayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Bet, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Kaf, .Het, .Vav],
    [.He, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.Vav, .Kaf, .Yod],
    [.Nun, .Samekh, .Tav, .Resh, .Vav],
    [.Mem, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v3_57_pair : verseCount .Hebrew v3_57 = 80 ∧ verseTotal .Hebrew v3_57 = 6488 := ⟨rfl, rfl⟩

/-- Isaiah 65:17 (Pym 56, 4135). -/
def v3_58 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Bet, .Vav, .Resh, .Alef],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Het, .Dalet, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Nun, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .Yod, .Nun, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet]
  ]
theorem v3_58_pair : verseCount .Hebrew v3_58 = 56 ∧ verseTotal .Hebrew v3_58 = 4135 := ⟨rfl, rfl⟩

/-- Isaiah 65:18 (Pym 58, 3827). -/
def v3_59 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Shin, .Yod, .Shin, .Vav],
    [.Vav, .Gimel, .Yod, .Lamed, .Vav],
    [.Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Bet, .Vav, .Resh, .Alef],
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Bet, .Vav, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Gimel, .Yod, .Lamed, .He],
    [.Vav, .Ayin, .Mem, .He],
    [.Mem, .Shin, .Vav, .Shin]
  ]
theorem v3_59_pair : verseCount .Hebrew v3_59 = 58 ∧ verseTotal .Hebrew v3_59 = 3827 := ⟨rfl, rfl⟩

/-- Isaiah 65:19 (Pym 47, 3211). -/
def v3_60 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Lamed, .Tav, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .Shin, .Tav, .Yod],
    [.Bet, .Ayin, .Mem, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Bet, .He],
    [.Ayin, .Vav, .Dalet],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Kaf, .Yod],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Zayin, .Ayin, .Qof, .He]
  ]
theorem v3_60_pair : verseCount .Hebrew v3_60 = 47 ∧ verseTotal .Hebrew v3_60 = 3211 := ⟨rfl, rfl⟩

/-- Isaiah 65:20 (Pym 74, 3892). -/
def v3_61 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Shin, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Vav, .Lamed],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .Qof, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod, .Vav],
    [.Kaf, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Shin, .Nun, .He],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .He, .Het, .Vav, .Tet, .Alef],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Shin, .Nun, .He],
    [.Yod, .Qof, .Lamed, .Lamed]
  ]
theorem v3_61_pair : verseCount .Hebrew v3_61 = 74 ∧ verseTotal .Hebrew v3_61 = 3892 := ⟨rfl, rfl⟩

/-- Isaiah 65:21 (Pym 32, 1684). -/
def v3_62 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v3_62_pair : verseCount .Hebrew v3_62 = 32 ∧ verseTotal .Hebrew v3_62 = 1684 := ⟨rfl, rfl⟩

/-- Isaiah 65:22 (Pym 61, 2251). -/
def v3_63 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Nun, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Shin, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Tet, .Ayin, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Kaf, .Yod, .Mem, .Yod],
    [.He, .Ayin, .TsadiFinal],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Yod, .Bet, .Lamed, .Vav],
    [.Bet, .Het, .Yod, .Resh, .Yod]
  ]
theorem v3_63_pair : verseCount .Hebrew v3_63 = 61 ∧ verseTotal .Hebrew v3_63 = 2251 := ⟨rfl, rfl⟩

/-- Isaiah 65:23 (Pym 51, 1934). -/
def v3_64 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Yod, .Gimel, .Ayin, .Vav],
    [.Lamed, .Resh, .Yod, .Qof],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .Bet, .He, .Lamed, .He],
    [.Kaf, .Yod],
    [.Zayin, .Resh, .Ayin],
    [.Bet, .Resh, .Vav, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .He],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v3_64_pair : verseCount .Hebrew v3_64 = 51 ∧ verseTotal .Hebrew v3_64 = 1934 := ⟨rfl, rfl⟩

/-- Isaiah 65:24 (Pym 39, 1684). -/
def v3_65 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Nun, .He],
    [.Ayin, .Vav, .Dalet],
    [.He, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Shin, .Mem, .Ayin]
  ]
theorem v3_65_pair : verseCount .Hebrew v3_65 = 39 ∧ verseTotal .Hebrew v3_65 = 1684 := ⟨rfl, rfl⟩

/-- Isaiah 65:25 (Pym 73, 4260). -/
def v3_66 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Bet],
    [.Vav, .Tet, .Lamed, .He],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Vav, .Alef, .Resh, .Yod, .He],
    [.Kaf, .Bet, .Qof, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Tav, .Bet, .NunFinal],
    [.Vav, .Nun, .Het, .Shin],
    [.Ayin, .Pe, .Resh],
    [.Lamed, .Het, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_66_pair : verseCount .Hebrew v3_66 = 73 ∧ verseTotal .Hebrew v3_66 = 4260 := ⟨rfl, rfl⟩

/-- Isaiah 66:1 (Pym 61, 3535). -/
def v3_67 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.He, .Dalet, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Yod],
    [.Zayin, .He],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Nun, .Vav, .Het, .Tav, .Yod]
  ]
theorem v3_67_pair : verseCount .Hebrew v3_67 = 61 ∧ verseTotal .Hebrew v3_67 = 3535 := ⟨rfl, rfl⟩

/-- Isaiah 66:2 (Pym 63, 2593). -/
def v3_68 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Shin, .Tav, .He],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Zayin, .He],
    [.Alef, .Bet, .Yod, .Tet],
    [.Alef, .Lamed],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Nun, .Kaf, .He],
    [.Resh, .Vav, .Het],
    [.Vav, .Het, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod]
  ]
theorem v3_68_pair : verseCount .Hebrew v3_68 = 63 ∧ verseTotal .Hebrew v3_68 = 2593 := ⟨rfl, rfl⟩

/-- Isaiah 66:3 (Pym 90, 4947). -/
def v3_69 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Het, .Tet],
    [.He, .Shin, .Vav, .Resh],
    [.Mem, .Kaf, .He],
    [.Alef, .Yod, .Shin],
    [.Zayin, .Vav, .Bet, .Het],
    [.He, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.Kaf, .Lamed, .Bet],
    [.Mem, .Ayin, .Lamed, .He],
    [.Mem, .Nun, .Het, .He],
    [.Dalet, .MemFinal],
    [.Het, .Zayin, .Yod, .Resh],
    [.Mem, .Zayin, .Kaf, .Yod, .Resh],
    [.Lamed, .Bet, .Nun, .He],
    [.Mem, .Bet, .Resh, .KafFinal],
    [.Alef, .Vav, .NunFinal],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Bet, .Het, .Resh, .Vav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Het, .Pe, .Tsadi, .He]
  ]
theorem v3_69_pair : verseCount .Hebrew v3_69 = 90 ∧ verseTotal .Hebrew v3_69 = 4947 := ⟨rfl, rfl⟩

/-- Isaiah 66:4 (Pym 88, 5947). -/
def v3_70 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Bet, .Het, .Resh],
    [.Bet, .Tav, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Gimel, .Vav, .Resh, .Tav, .MemFinal],
    [.Alef, .Bet, .Yod, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Ayin, .NunFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Nun, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .Het, .Resh, .Vav]
  ]
theorem v3_70_pair : verseCount .Hebrew v3_70 = 88 ∧ verseTotal .Hebrew v3_70 = 5947 := ⟨rfl, rfl⟩

/-- Isaiah 66:5 (Pym 78, 4112). -/
def v3_71 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Resh, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Shin, .Nun, .Alef, .Yod, .Kaf, .MemFinal],
    [.Mem, .Nun, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Yod],
    [.Yod, .Kaf, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Bet, .Shin, .Mem, .Het, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Yod, .Bet, .Shin, .Vav]
  ]
theorem v3_71_pair : verseCount .Hebrew v3_71 = 78 ∧ verseTotal .Hebrew v3_71 = 4112 := ⟨rfl, rfl⟩

/-- Isaiah 66:6 (Pym 40, 1764). -/
def v3_72 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Qof, .Vav, .Lamed],
    [.Mem, .He, .Yod, .Kaf, .Lamed],
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v3_72_pair : verseCount .Hebrew v3_72 = 40 ∧ verseTotal .Hebrew v3_72 = 1764 := ⟨rfl, rfl⟩

/-- Isaiah 66:7 (Pym 35, 1425). -/
def v3_73 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Het, .Yod, .Lamed],
    [.Yod, .Lamed, .Dalet, .He],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Het, .Bet, .Lamed],
    [.Lamed, .He],
    [.Vav, .He, .Mem, .Lamed, .Yod, .Tet, .He],
    [.Zayin, .Kaf, .Resh]
  ]
theorem v3_73_pair : verseCount .Hebrew v3_73 = 35 ∧ verseTotal .Hebrew v3_73 = 1425 := ⟨rfl, rfl⟩

/-- Isaiah 66:8 (Pym 69, 3119). -/
def v3_74 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Mem, .Yod],
    [.Resh, .Alef, .He],
    [.Kaf, .Alef, .Lamed, .He],
    [.He, .Yod, .Vav, .Het, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Lamed, .Dalet],
    [.Gimel, .Vav, .Yod],
    [.Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Kaf, .Yod],
    [.Het, .Lamed, .He],
    [.Gimel, .MemFinal],
    [.Yod, .Lamed, .Dalet, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He]
  ]
theorem v3_74_pair : verseCount .Hebrew v3_74 = 69 ∧ verseTotal .Hebrew v3_74 = 3119 := ⟨rfl, rfl⟩

/-- Isaiah 66:9 (Pym 50, 2224). -/
def v3_75 : VerseOf .Hebrew := [
    [.He, .Alef, .Nun, .Yod],
    [.Alef, .Shin, .Bet, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Lamed, .Yod, .Dalet],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Mem, .Vav, .Lamed, .Yod, .Dalet],
    [.Vav, .Ayin, .Tsadi, .Resh, .Tav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v3_75_pair : verseCount .Hebrew v3_75 = 50 ∧ verseTotal .Hebrew v3_75 = 2224 := ⟨rfl, rfl⟩

/-- Isaiah 66:10 (Pym 51, 3837). -/
def v3_76 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Gimel, .Yod, .Lamed, .Vav],
    [.Bet, .He],
    [.Kaf, .Lamed],
    [.Alef, .He, .Bet, .Yod, .He],
    [.Shin, .Yod, .Shin, .Vav],
    [.Alef, .Tav, .He],
    [.Mem, .Shin, .Vav, .Shin],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tav, .Alef, .Bet, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v3_76_pair : verseCount .Hebrew v3_76 = 51 ∧ verseTotal .Hebrew v3_76 = 3837 := ⟨rfl, rfl⟩

/-- Isaiah 66:11 (Pym 49, 4232). -/
def v3_77 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Yod, .Nun, .Qof, .Vav],
    [.Vav, .Shin, .Bet, .Ayin, .Tav, .MemFinal],
    [.Mem, .Shin, .Dalet],
    [.Tav, .Nun, .Het, .Mem, .Yod, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Mem, .Tsadi, .Vav],
    [.Vav, .He, .Tav, .Ayin, .Nun, .Gimel, .Tav, .MemFinal],
    [.Mem, .Zayin, .Yod, .Zayin],
    [.Kaf, .Bet, .Vav, .Dalet, .He]
  ]
theorem v3_77_pair : verseCount .Hebrew v3_77 = 49 ∧ verseTotal .Hebrew v3_77 = 4232 := ⟨rfl, rfl⟩

/-- Isaiah 66:12 (Pym 76, 4879). -/
def v3_78 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tet, .He],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Nun, .He, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Kaf, .Nun, .Het, .Lamed],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Qof, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet],
    [.Tav, .Nun, .Shin, .Alef, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin, .Shin, .Ayin, .Vav]
  ]
theorem v3_78_pair : verseCount .Hebrew v3_78 = 76 ∧ verseTotal .Hebrew v3_78 = 4879 := ⟨rfl, rfl⟩

/-- Isaiah 66:13 (Pym 41, 2841). -/
def v3_79 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Vav],
    [.Tav, .Nun, .Het, .Mem, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Nun, .Het, .Mem, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Nun, .Het, .Mem, .Vav]
  ]
theorem v3_79_pair : verseCount .Hebrew v3_79 = 41 ∧ verseTotal .Hebrew v3_79 = 2841 := ⟨rfl, rfl⟩

/-- Isaiah 66:14 (Pym 62, 4332). -/
def v3_80 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Lamed, .Bet, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Dalet, .Shin, .Alef],
    [.Tav, .Pe, .Resh, .Het, .Nun, .He],
    [.Vav, .Nun, .Vav, .Dalet, .Ayin, .He],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Zayin, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v3_80_pair : verseCount .Hebrew v3_80 = 62 ∧ verseTotal .Hebrew v3_80 = 4332 := ⟨rfl, rfl⟩

/-- Isaiah 66:15 (Pym 54, 2817). -/
def v3_81 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Shin],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Kaf, .Samekh, .Vav, .Pe, .He],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Yod, .Vav],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Bet, .Het, .Mem, .He],
    [.Alef, .Pe, .Vav],
    [.Vav, .Gimel, .Ayin, .Resh, .Tav, .Vav],
    [.Bet, .Lamed, .He, .Bet, .Yod],
    [.Alef, .Shin]
  ]
theorem v3_81_pair : verseCount .Hebrew v3_81 = 54 ∧ verseTotal .Hebrew v3_81 = 2817 := ⟨rfl, rfl⟩

/-- Isaiah 66:16 (Pym 38, 2293). -/
def v3_82 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Shin, .Pe, .Tet],
    [.Vav, .Bet, .Het, .Resh, .Bet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Vav, .Resh, .Bet, .Vav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_82_pair : verseCount .Hebrew v3_82 = 38 ∧ verseTotal .Hebrew v3_82 = 2293 := ⟨rfl, rfl⟩

/-- Isaiah 66:17 (Pym 71, 4257). -/
def v3_83 : VerseOf .Hebrew := [
    [.He, .Mem, .Tav, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Tet, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Nun, .Vav, .Tav],
    [.Alef, .Het, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Kaf, .Lamed, .Yod],
    [.Bet, .Shin, .Resh],
    [.He, .Het, .Zayin, .Yod, .Resh],
    [.Vav, .He, .Shin, .Qof, .TsadiFinal],
    [.Vav, .He, .Ayin, .Kaf, .Bet, .Resh],
    [.Yod, .Het, .Dalet, .Vav],
    [.Yod, .Samekh, .Pe, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_83_pair : verseCount .Hebrew v3_83 = 71 ∧ verseTotal .Hebrew v3_83 = 4257 := ⟨rfl, rfl⟩

/-- Isaiah 66:18 (Pym 58, 3576). -/
def v3_84 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Het, .Shin, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .He],
    [.Lamed, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Shin, .Nun, .Vav, .Tav],
    [.Vav, .Bet, .Alef, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod]
  ]
theorem v3_84_pair : verseCount .Hebrew v3_84 = 58 ∧ verseTotal .Hebrew v3_84 = 3576 := ⟨rfl, rfl⟩

/-- Isaiah 66:19 (Pym 116, 8792). -/
def v3_85 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Bet, .He, .MemFinal],
    [.Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Mem, .He, .MemFinal],
    [.Pe, .Lamed, .Yod, .Tet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Pe, .Vav, .Lamed],
    [.Vav, .Lamed, .Vav, .Dalet],
    [.Mem, .Shin, .Kaf, .Yod],
    [.Qof, .Shin, .Tav],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Yod, .Vav, .NunFinal],
    [.He, .Alef, .Yod, .Yod, .MemFinal],
    [.He, .Resh, .Het, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Vav, .He, .Gimel, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v3_85_pair : verseCount .Hebrew v3_85 = 116 ∧ verseTotal .Hebrew v3_85 = 8792 := ⟨rfl, rfl⟩

/-- Isaiah 66:20 (Pym 124, 6581). -/
def v3_86 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .Pe, .Resh, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Resh, .Kaf, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Tet, .He, .Vav, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_86_pair : verseCount .Hebrew v3_86 = 124 ∧ verseTotal .Hebrew v3_86 = 6581 := ⟨rfl, rfl⟩

/-- Isaiah 66:21 (Pym 27, 781). -/
def v3_87 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .He, .MemFinal],
    [.Alef, .Qof, .Het],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_87_pair : verseCount .Hebrew v3_87 = 27 ∧ verseTotal .Hebrew v3_87 = 781 := ⟨rfl, rfl⟩

/-- Isaiah 66:22 (Pym 68, 4262). -/
def v3_88 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Dalet, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Zayin, .Resh, .Ayin, .Kaf, .MemFinal],
    [.Vav, .Shin, .Mem, .Kaf, .MemFinal]
  ]
theorem v3_88_pair : verseCount .Hebrew v3_88 = 68 ∧ verseTotal .Hebrew v3_88 = 4262 := ⟨rfl, rfl⟩

/-- Isaiah 66:23 (Pym 54, 4341). -/
def v3_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Dalet, .Yod],
    [.Het, .Dalet, .Shin],
    [.Bet, .Het, .Dalet, .Shin, .Vav],
    [.Vav, .Mem, .Dalet, .Yod],
    [.Shin, .Bet, .Tav],
    [.Bet, .Shin, .Bet, .Tav, .Vav],
    [.Yod, .Bet, .Vav, .Alef],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_89_pair : verseCount .Hebrew v3_89 = 54 ∧ verseTotal .Hebrew v3_89 = 4341 := ⟨rfl, rfl⟩

/-- Isaiah 66:24 (Pym 67, 5072). -/
def v3_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Bet, .Pe, .Gimel, .Resh, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Bet, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Dalet, .Resh, .Alef, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh]
  ]
theorem v3_90_pair : verseCount .Hebrew v3_90 = 67 ∧ verseTotal .Hebrew v3_90 = 5072 := ⟨rfl, rfl⟩
