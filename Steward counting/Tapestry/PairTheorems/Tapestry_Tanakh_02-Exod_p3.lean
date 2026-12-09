/-!
# The Tapestry — Tanakh 02-Exod, part 3 of 4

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


/-- Exodus 28:40 (Pym 57, 5528). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Tav, .Nun, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Bet, .Nun, .Tet, .Yod, .MemFinal],
    [.Vav, .Mem, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Lamed, .Tav, .Pe, .Alef, .Resh, .Tav]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 57 ∧ verseTotal .Hebrew v2_0 = 5528 := ⟨rfl, rfl⟩

/-- Exodus 28:41 (Pym 62, 6267). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Bet, .Shin, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Tav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal],
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Kaf, .He, .Nun, .Vav],
    [.Lamed, .Yod]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 62 ∧ verseTotal .Hebrew v2_1 = 6267 := ⟨rfl, rfl⟩

/-- Exodus 28:42 (Pym 44, 2912). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Kaf, .Nun, .Samekh, .Yod],
    [.Bet, .Dalet],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Resh, .Vav, .He],
    [.Mem, .Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Resh, .Kaf, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 44 ∧ verseTotal .Hebrew v2_2 = 2912 := ⟨rfl, rfl⟩

/-- Exodus 28:43 (Pym 86, 5136). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Bet, .Bet, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Shin, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Mem, .Tav, .Vav],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 86 ∧ verseTotal .Hebrew v2_3 = 5136 := ⟨rfl, rfl⟩

/-- Exodus 29:1 (Pym 57, 4402). -/
def v2_4 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod],
    [.Lamed, .Qof, .Het],
    [.Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Vav, .Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 57 ∧ verseTotal .Hebrew v2_4 = 4402 := ⟨rfl, rfl⟩

/-- Exodus 29:2 (Pym 57, 5979). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Het, .Lamed, .Tav],
    [.Mem, .Tsadi, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Resh, .Qof, .Yod, .Qof, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Mem, .Shin, .Het, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Samekh, .Lamed, .Tav],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 57 ∧ verseTotal .Hebrew v2_5 = 5979 := ⟨rfl, rfl⟩

/-- Exodus 29:3 (Pym 44, 4297). -/
def v2_6 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Samekh, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Alef, .Yod, .Lamed, .MemFinal]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 44 ∧ verseTotal .Hebrew v2_6 = 4297 := ⟨rfl, rfl⟩

/-- Exodus 29:4 (Pym 43, 3762). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Resh, .Het, .Tsadi, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 43 ∧ verseTotal .Hebrew v2_7 = 3762 := ⟨rfl, rfl⟩

/-- Exodus 29:5 (Pym 72, 6528). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Bet, .Shin, .Tav],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Tav, .Nun, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Yod, .Lamed],
    [.He, .Alef, .Pe, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Vav, .Alef, .Pe, .Dalet, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Het, .Shin, .Bet],
    [.He, .Alef, .Pe, .Dalet]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 72 ∧ verseTotal .Hebrew v2_8 = 6528 := ⟨rfl, rfl⟩

/-- Exodus 29:6 (Pym 37, 4706). -/
def v2_9 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.Nun, .Zayin, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 37 ∧ verseTotal .Hebrew v2_9 = 4706 := ⟨rfl, rfl⟩

/-- Exodus 29:7 (Pym 34, 4067). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Yod, .Tsadi, .Qof, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 34 ∧ verseTotal .Hebrew v2_10 = 4067 := ⟨rfl, rfl⟩

/-- Exodus 29:8 (Pym 23, 2840). -/
def v2_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Vav, .He, .Lamed, .Bet, .Shin, .Tav, .MemFinal],
    [.Kaf, .Tav, .Nun, .Tav]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 23 ∧ verseTotal .Hebrew v2_11 = 2840 := ⟨rfl, rfl⟩

/-- Exodus 29:9 (Pym 72, 4856). -/
def v2_12 : VerseOf .Hebrew := [
    [.Vav, .Het, .Gimel, .Resh, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Bet, .Nun, .Tet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Het, .Bet, .Shin, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Gimel, .Bet, .Ayin, .Tav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .He, .Nun, .He],
    [.Lamed, .Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Tav],
    [.Yod, .Dalet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Dalet],
    [.Bet, .Nun, .Yod, .Vav]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 72 ∧ verseTotal .Hebrew v2_12 = 4856 := ⟨rfl, rfl⟩

/-- Exodus 29:10 (Pym 50, 3537). -/
def v2_13 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Resh]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 50 ∧ verseTotal .Hebrew v2_13 = 3537 := ⟨rfl, rfl⟩

/-- Exodus 29:11 (Pym 28, 2249). -/
def v2_14 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet, .Tav],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 28 ∧ verseTotal .Hebrew v2_14 = 2249 := ⟨rfl, rfl⟩

/-- Exodus 29:12 (Pym 56, 4350). -/
def v2_15 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Pe, .Resh],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Tav, .Shin, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 56 ∧ verseTotal .Hebrew v2_15 = 4350 := ⟨rfl, rfl⟩

/-- Exodus 29:13 (Pym 76, 6918). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Bet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Vav, .He, .Qof, .Tet, .Resh, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .He]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 76 ∧ verseTotal .Hebrew v2_16 = 6918 := ⟨rfl, rfl⟩

/-- Exodus 29:14 (Pym 45, 4860). -/
def v2_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.He, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Shin, .Vav],
    [.Tav, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 45 ∧ verseTotal .Hebrew v2_17 = 4860 := ⟨rfl, rfl⟩

/-- Exodus 29:15 (Pym 44, 2558). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Het, .Dalet],
    [.Tav, .Qof, .Het],
    [.Vav, .Samekh, .Mem, .Kaf, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Alef, .Yod, .Lamed]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 44 ∧ verseTotal .Hebrew v2_18 = 2558 := ⟨rfl, rfl⟩

/-- Exodus 29:16 (Pym 37, 3114). -/
def v2_19 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Vav, .Zayin, .Resh, .Qof, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 37 ∧ verseTotal .Hebrew v2_19 = 3114 := ⟨rfl, rfl⟩

/-- Exodus 29:17 (Pym 50, 5182). -/
def v2_20 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Tav, .Nun, .Tav, .Het],
    [.Lamed, .Nun, .Tav, .Het, .Yod, .Vav],
    [.Vav, .Resh, .Het, .Tsadi, .Tav],
    [.Qof, .Resh, .Bet, .Vav],
    [.Vav, .Kaf, .Resh, .Ayin, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .Tav],
    [.Ayin, .Lamed],
    [.Nun, .Tav, .Het, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 50 ∧ verseTotal .Hebrew v2_20 = 5182 := ⟨rfl, rfl⟩

/-- Exodus 29:18 (Pym 50, 2131). -/
def v2_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Resh, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Yod, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Vav, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 50 ∧ verseTotal .Hebrew v2_21 = 2131 := ⟨rfl, rfl⟩

/-- Exodus 29:19 (Pym 44, 2929). -/
def v2_22 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Alef, .Yod, .Lamed]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 44 ∧ verseTotal .Hebrew v2_22 = 2929 := ⟨rfl, rfl⟩

/-- Exodus 29:20 (Pym 110, 7860). -/
def v2_23 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Dalet, .Mem, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Tav, .Nun, .Vav, .KafFinal],
    [.Alef, .Zayin, .NunFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Resh, .Gimel, .Lamed, .MemFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Zayin, .Resh, .Qof, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 110 ∧ verseTotal .Hebrew v2_23 = 7860 := ⟨rfl, rfl⟩

/-- Exodus 29:21 (Pym 100, 4856). -/
def v2_24 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Mem, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .He, .Zayin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 100 ∧ verseTotal .Hebrew v2_24 = 4856 := ⟨rfl, rfl⟩

/-- Exodus 29:22 (Pym 99, 7342). -/
def v2_25 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Yod, .Lamed],
    [.He, .Het, .Lamed, .Bet],
    [.Vav, .He, .Alef, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh, .Tav],
    [.He, .Kaf, .Bet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Kaf, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Qof],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Lamed],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 99 ∧ verseTotal .Hebrew v2_25 = 7342 := ⟨rfl, rfl⟩

/-- Exodus 29:23 (Pym 50, 3851). -/
def v2_26 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .Resh],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Het, .Lamed, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Mem, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Resh, .Qof, .Yod, .Qof],
    [.Alef, .Het, .Dalet],
    [.Mem, .Samekh, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 50 ∧ verseTotal .Hebrew v2_26 = 3851 := ⟨rfl, rfl⟩

/-- Exodus 29:24 (Pym 47, 3270). -/
def v2_27 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.He, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .He, .Nun, .Pe, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 47 ∧ verseTotal .Hebrew v2_27 = 3270 := ⟨rfl, rfl⟩

/-- Exodus 29:25 (Pym 58, 2976). -/
def v2_28 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Qof, .Tet, .Resh, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Vav, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 58 ∧ verseTotal .Hebrew v2_28 = 2976 := ⟨rfl, rfl⟩

/-- Exodus 29:26 (Pym 60, 3850). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Zayin, .He],
    [.Mem, .Alef, .Yod, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .He, .Nun, .Pe, .Tav],
    [.Alef, .Tav, .Vav],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Nun, .He]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 60 ∧ verseTotal .Hebrew v2_29 = 3850 := ⟨rfl, rfl⟩

/-- Exodus 29:27 (Pym 72, 6325). -/
def v2_30 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav],
    [.Het, .Zayin, .He],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Qof],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Nun, .PeFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .MemFinal],
    [.Mem, .Alef, .Yod, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Mem, .Alef, .Shin, .Resh],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Nun, .Yod, .Vav]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 72 ∧ verseTotal .Hebrew v2_30 = 6325 := ⟨rfl, rfl⟩

/-- Exodus 29:28 (Pym 86, 5802). -/
def v2_31 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Resh, .Vav, .Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .He, .MemFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 86 ∧ verseTotal .Hebrew v2_31 = 5802 := ⟨rfl, rfl⟩

/-- Exodus 29:29 (Pym 51, 2609). -/
def v2_32 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Mem, .Shin, .Het, .He],
    [.Bet, .He, .MemFinal],
    [.Vav, .Lamed, .Mem, .Lamed, .Alef],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 51 ∧ verseTotal .Hebrew v2_32 = 2609 := ⟨rfl, rfl⟩

/-- Exodus 29:30 (Pym 50, 4303). -/
def v2_33 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Lamed, .Bet, .Shin, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Mem, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Qof, .Dalet, .Shin]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 50 ∧ verseTotal .Hebrew v2_33 = 4303 := ⟨rfl, rfl⟩

/-- Exodus 29:31 (Pym 33, 3315). -/
def v2_34 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Tav, .Qof, .Het],
    [.Vav, .Bet, .Shin, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Qof, .MemFinal],
    [.Qof, .Dalet, .Shin]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 33 ∧ verseTotal .Hebrew v2_34 = 3315 := ⟨rfl, rfl⟩

/-- Exodus 29:32 (Pym 45, 3063). -/
def v2_35 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.He, .Alef, .Yod, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Samekh, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 45 ∧ verseTotal .Hebrew v2_35 = 3063 := ⟨rfl, rfl⟩

/-- Exodus 29:33 (Pym 49, 3567). -/
def v2_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Pe, .Resh],
    [.Bet, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Zayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .MemFinal]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 49 ∧ verseTotal .Hebrew v2_36 = 3567 := ⟨rfl, rfl⟩

/-- Exodus 29:34 (Pym 59, 4780). -/
def v2_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Vav, .Tav, .Resh],
    [.Mem, .Bet, .Shin, .Resh],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Lamed, .Het, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Shin, .Resh, .Pe, .Tav],
    [.Alef, .Tav],
    [.He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Alef, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 59 ∧ verseTotal .Hebrew v2_37 = 4780 := ⟨rfl, rfl⟩

/-- Exodus 29:35 (Pym 49, 4131). -/
def v2_38 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Kaf, .Kaf, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Mem, .Lamed, .Alef],
    [.Yod, .Dalet, .MemFinal]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 49 ∧ verseTotal .Hebrew v2_38 = 4131 := ⟨rfl, rfl⟩

/-- Exodus 29:36 (Pym 57, 4645). -/
def v2_39 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Kaf, .Pe, .Resh, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Qof, .Dalet, .Shin, .Vav]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 57 ∧ verseTotal .Hebrew v2_39 = 4645 := ⟨rfl, rfl⟩

/-- Exodus 29:37 (Pym 59, 4548). -/
def v2_40 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Yod, .He],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Mem, .Zayin, .Bet, .Het],
    [.Yod, .Qof, .Dalet, .Shin]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 59 ∧ verseTotal .Hebrew v2_40 = 4548 := ⟨rfl, rfl⟩

/-- Exodus 29:38 (Pym 40, 3185). -/
def v2_41 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 40 ∧ verseTotal .Hebrew v2_41 = 3185 := ⟨rfl, rfl⟩

/-- Exodus 29:39 (Pym 42, 4088). -/
def v2_42 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 42 ∧ verseTotal .Hebrew v2_42 = 4088 := ⟨rfl, rfl⟩

/-- Exodus 29:40 (Pym 51, 4076). -/
def v2_43 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh, .NunFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Kaf, .Tav, .Yod, .Tav],
    [.Resh, .Bet, .Ayin],
    [.He, .He, .Yod, .NunFinal],
    [.Vav, .Nun, .Samekh, .KafFinal],
    [.Resh, .Bet, .Ayin, .Yod, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Yod, .Yod, .NunFinal],
    [.Lamed, .Kaf, .Bet, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 51 ∧ verseTotal .Hebrew v2_43 = 4076 := ⟨rfl, rfl⟩

/-- Exodus 29:41 (Pym 61, 4745). -/
def v2_44 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Mem, .Nun, .Het, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Kaf, .Nun, .Samekh, .Kaf, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .He],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 61 ∧ verseTotal .Hebrew v2_44 = 4745 := ⟨rfl, rfl⟩

/-- Exodus 29:42 (Pym 55, 4152). -/
def v2_45 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Vav, .Ayin, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .MemFinal]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 55 ∧ verseTotal .Hebrew v2_45 = 4152 := ⟨rfl, rfl⟩

/-- Exodus 29:43 (Pym 28, 2016). -/
def v2_46 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Dalet, .Tav, .Yod],
    [.Shin, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Qof, .Dalet, .Shin],
    [.Bet, .Kaf, .Bet, .Dalet, .Yod]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 28 ∧ verseTotal .Hebrew v2_46 = 2016 := ⟨rfl, rfl⟩

/-- Exodus 29:44 (Pym 47, 3534). -/
def v2_47 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Qof, .Dalet, .Shin],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 47 ∧ verseTotal .Hebrew v2_47 = 3534 := ⟨rfl, rfl⟩

/-- Exodus 29:45 (Pym 33, 2449). -/
def v2_48 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 33 ∧ verseTotal .Hebrew v2_48 = 2449 := ⟨rfl, rfl⟩

/-- Exodus 29:46 (Pym 64, 3525). -/
def v2_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 64 ∧ verseTotal .Hebrew v2_49 = 3525 := ⟨rfl, rfl⟩

/-- Exodus 30:1 (Pym 31, 3612). -/
def v2_50 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Mem, .Qof, .Tet, .Resh],
    [.Qof, .Tet, .Resh, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 31 ∧ verseTotal .Hebrew v2_50 = 3612 := ⟨rfl, rfl⟩

/-- Exodus 30:2 (Pym 43, 2794). -/
def v2_51 : VerseOf .Hebrew := [
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Resh, .Bet, .Vav, .Ayin],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Qof, .Mem, .Tav, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 43 ∧ verseTotal .Hebrew v2_51 = 2794 := ⟨rfl, rfl⟩

/-- Exodus 30:3 (Pym 58, 5137). -/
def v2_52 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Alef, .Tav],
    [.Gimel, .Gimel, .Vav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Yod, .Resh, .Tav, .Yod, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 58 ∧ verseTotal .Hebrew v2_52 = 5137 := ⟨rfl, rfl⟩

/-- Exodus 30:4 (Pym 74, 7658). -/
def v2_53 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Zayin, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Tsadi, .Lamed, .Ayin, .Tav, .Yod, .Vav],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Tsadi, .Dalet, .Yod, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .Mem, .He]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 74 ∧ verseTotal .Hebrew v2_53 = 7658 := ⟨rfl, rfl⟩

/-- Exodus 30:5 (Pym 30, 2818). -/
def v2_54 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 30 ∧ verseTotal .Hebrew v2_54 = 2818 := ⟨rfl, rfl⟩

/-- Exodus 30:6 (Pym 59, 6406). -/
def v2_55 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Pe, .Resh, .Kaf, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Dalet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Vav, .Ayin, .Dalet],
    [.Lamed, .KafFinal],
    [.Shin, .Mem, .He]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 59 ∧ verseTotal .Hebrew v2_55 = 6406 := ⟨rfl, rfl⟩

/-- Exodus 30:7 (Pym 50, 3653). -/
def v2_56 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Tet, .Resh, .Tav],
    [.Samekh, .Mem, .Yod, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Resh, .Tav],
    [.Yod, .Qof, .Tet, .Yod, .Resh, .Nun, .He]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 50 ∧ verseTotal .Hebrew v2_56 = 3653 := ⟨rfl, rfl⟩

/-- Exodus 30:8 (Pym 55, 4661). -/
def v2_57 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Ayin, .Lamed, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Resh, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Qof, .Tet, .Yod, .Resh, .Nun, .He],
    [.Qof, .Tet, .Resh, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 55 ∧ verseTotal .Hebrew v2_57 = 4661 := ⟨rfl, rfl⟩

/-- Exodus 30:9 (Pym 40, 2563). -/
def v2_58 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Qof, .Tet, .Resh, .Tav],
    [.Zayin, .Resh, .He],
    [.Vav, .Ayin, .Lamed, .He],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Nun, .Samekh, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Kaf, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 40 ∧ verseTotal .Hebrew v2_58 = 2563 := ⟨rfl, rfl⟩

/-- Exodus 30:10 (Pym 74, 5873). -/
def v2_59 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Alef, .Het, .Tav],
    [.Bet, .Shin, .Nun, .He],
    [.Mem, .Dalet, .MemFinal],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Bet, .Shin, .Nun, .He],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 74 ∧ verseTotal .Hebrew v2_59 = 5873 := ⟨rfl, rfl⟩

/-- Exodus 30:11 (Pym 18, 895). -/
def v2_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 18 ∧ verseTotal .Hebrew v2_60 = 895 := ⟨rfl, rfl⟩

/-- Exodus 30:12 (Pym 72, 5621). -/
def v2_61 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .He, .MemFinal],
    [.Nun, .Gimel, .PeFinal],
    [.Bet, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 72 ∧ verseTotal .Hebrew v2_61 = 5621 := ⟨rfl, rfl⟩

/-- Exodus 30:13 (Pym 68, 5921). -/
def v2_62 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Yod, .Tav, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Mem, .Het, .Tsadi, .Yod, .Tav],
    [.He, .Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Resh, .He],
    [.He, .Shin, .Qof, .Lamed],
    [.Mem, .Het, .Tsadi, .Yod, .Tav],
    [.He, .Shin, .Qof, .Lamed],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 68 ∧ verseTotal .Hebrew v2_62 = 5921 := ⟨rfl, rfl⟩

/-- Exodus 30:14 (Pym 42, 3416). -/
def v2_63 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Yod, .Tav, .NunFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 42 ∧ verseTotal .Hebrew v2_63 = 3416 := ⟨rfl, rfl⟩

/-- Exodus 30:15 (Pym 59, 5704). -/
def v2_64 : VerseOf .Hebrew := [
    [.He, .Ayin, .Shin, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Bet, .He],
    [.Vav, .He, .Dalet, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Ayin, .Yod, .Tet],
    [.Mem, .Mem, .Het, .Tsadi, .Yod, .Tav],
    [.He, .Shin, .Qof, .Lamed],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 59 ∧ verseTotal .Hebrew v2_64 = 5704 := ⟨rfl, rfl⟩

/-- Exodus 30:16 (Pym 87, 6997). -/
def v2_65 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.He, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 87 ∧ verseTotal .Hebrew v2_65 = 6997 := ⟨rfl, rfl⟩

/-- Exodus 30:17 (Pym 18, 895). -/
def v2_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 18 ∧ verseTotal .Hebrew v2_66 = 895 := ⟨rfl, rfl⟩

/-- Exodus 30:18 (Pym 62, 5855). -/
def v2_67 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Yod, .Vav, .Resh],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Kaf, .Nun, .Vav],
    [.Nun, .Het, .Shin, .Tav],
    [.Lamed, .Resh, .Het, .Tsadi, .He],
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Nun, .Tav, .Tav],
    [.Shin, .Mem, .He],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 62 ∧ verseTotal .Hebrew v2_67 = 5855 := ⟨rfl, rfl⟩

/-- Exodus 30:19 (Pym 34, 1941). -/
def v2_68 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Tsadi, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 34 ∧ verseTotal .Hebrew v2_68 = 1941 := ⟨rfl, rfl⟩

/-- Exodus 30:20 (Pym 60, 3620). -/
def v2_69 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Yod, .Resh, .Het, .Tsadi, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tav, .Vav],
    [.Alef, .Vav],
    [.Bet, .Gimel, .Shin, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 60 ∧ verseTotal .Hebrew v2_69 = 3620 := ⟨rfl, rfl⟩

/-- Exodus 30:21 (Pym 51, 2950). -/
def v2_70 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Tsadi, .Vav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tav, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 51 ∧ verseTotal .Hebrew v2_70 = 2950 := ⟨rfl, rfl⟩

/-- Exodus 30:22 (Pym 18, 895). -/
def v2_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 18 ∧ verseTotal .Hebrew v2_71 = 895 := ⟨rfl, rfl⟩

/-- Exodus 30:23 (Pym 72, 6343). -/
def v2_72 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin],
    [.Mem, .Resh],
    [.Dalet, .Resh, .Vav, .Resh],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Qof, .Nun, .Mem, .NunFinal],
    [.Bet, .Shin, .MemFinal],
    [.Mem, .Het, .Tsadi, .Yod, .Tav, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Qof, .Nun, .He],
    [.Bet, .Shin, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 72 ∧ verseTotal .Hebrew v2_72 = 6343 := ⟨rfl, rfl⟩

/-- Exodus 30:24 (Pym 29, 2629). -/
def v2_73 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .He],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Zayin, .Yod, .Tav],
    [.He, .Yod, .NunFinal]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 29 ∧ verseTotal .Hebrew v2_73 = 2629 := ⟨rfl, rfl⟩

/-- Exodus 30:25 (Pym 47, 6086). -/
def v2_74 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav, .Vav],
    [.Shin, .Mem, .NunFinal],
    [.Mem, .Shin, .Het, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Resh, .Qof, .Het],
    [.Mem, .Resh, .Qof, .Het, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .Het],
    [.Shin, .Mem, .NunFinal],
    [.Mem, .Shin, .Het, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 47 ∧ verseTotal .Hebrew v2_74 = 6086 := ⟨rfl, rfl⟩

/-- Exodus 30:26 (Pym 27, 2462). -/
def v2_75 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Bet, .Vav],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 27 ∧ verseTotal .Hebrew v2_75 = 2462 := ⟨rfl, rfl⟩

/-- Exodus 30:27 (Pym 44, 3680). -/
def v2_76 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 44 ∧ verseTotal .Hebrew v2_76 = 3680 := ⟨rfl, rfl⟩

/-- Exodus 30:28 (Pym 33, 2222). -/
def v2_77 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Nun, .Vav]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 33 ∧ verseTotal .Hebrew v2_77 = 2222 := ⟨rfl, rfl⟩

/-- Exodus 30:29 (Pym 33, 2775). -/
def v2_78 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .He, .MemFinal],
    [.Yod, .Qof, .Dalet, .Shin]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 33 ∧ verseTotal .Hebrew v2_78 = 2775 := ⟨rfl, rfl⟩

/-- Exodus 30:30 (Pym 32, 3282). -/
def v2_79 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Tav, .Mem, .Shin, .Het],
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 32 ∧ verseTotal .Hebrew v2_79 = 3282 := ⟨rfl, rfl⟩

/-- Exodus 30:31 (Pym 44, 3845). -/
def v2_80 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .NunFinal],
    [.Mem, .Shin, .Het, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .He],
    [.Lamed, .Yod],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 44 ∧ verseTotal .Hebrew v2_80 = 3845 := ⟨rfl, rfl⟩

/-- Exodus 30:32 (Pym 48, 3520). -/
def v2_81 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Samekh, .KafFinal],
    [.Vav, .Bet, .Mem, .Tav, .Kaf, .Nun, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Kaf, .Mem, .He, .Vav],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 48 ∧ verseTotal .Hebrew v2_81 = 3520 := ⟨rfl, rfl⟩

/-- Exodus 30:33 (Pym 39, 3453). -/
def v2_82 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Qof, .Het],
    [.Kaf, .Mem, .He, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Zayin, .Resh],
    [.Vav, .Nun, .Kaf, .Resh, .Tav],
    [.Mem, .Ayin, .Mem, .Yod, .Vav]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 39 ∧ verseTotal .Hebrew v2_82 = 3453 := ⟨rfl, rfl⟩

/-- Exodus 30:34 (Pym 57, 2270). -/
def v2_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Samekh, .Mem, .Yod, .MemFinal],
    [.Nun, .Tet, .PeFinal],
    [.Vav, .Shin, .Het, .Lamed, .Tav],
    [.Vav, .Het, .Lamed, .Bet, .Nun, .He],
    [.Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .He],
    [.Zayin, .Kaf, .He],
    [.Bet, .Dalet],
    [.Bet, .Bet, .Dalet],
    [.Yod, .He, .Yod, .He]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 57 ∧ verseTotal .Hebrew v2_83 = 2270 := ⟨rfl, rfl⟩

/-- Exodus 30:35 (Pym 34, 3680). -/
def v2_84 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav, .He],
    [.Qof, .Tet, .Resh, .Tav],
    [.Resh, .Qof, .Het],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Vav, .Qof, .Het],
    [.Mem, .Mem, .Lamed, .Het],
    [.Tet, .He, .Vav, .Resh],
    [.Qof, .Dalet, .Shin]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 34 ∧ verseTotal .Hebrew v2_84 = 3680 := ⟨rfl, rfl⟩

/-- Exodus 30:36 (Pym 64, 5206). -/
def v2_85 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Qof, .Tav],
    [.Mem, .Mem, .Nun, .He],
    [.He, .Dalet, .Qof],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Mem, .Mem, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .Tav],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Vav, .Ayin, .Dalet],
    [.Lamed, .KafFinal],
    [.Shin, .Mem, .He],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 64 ∧ verseTotal .Hebrew v2_85 = 5206 := ⟨rfl, rfl⟩

/-- Exodus 30:37 (Pym 43, 4740). -/
def v2_86 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Tet, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Mem, .Tav, .Kaf, .Nun, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 43 ∧ verseTotal .Hebrew v2_86 = 4740 := ⟨rfl, rfl⟩

/-- Exodus 30:38 (Pym 31, 2370). -/
def v2_87 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Kaf, .Mem, .Vav, .He],
    [.Lamed, .He, .Resh, .Yod, .Het],
    [.Bet, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav],
    [.Mem, .Ayin, .Mem, .Yod, .Vav]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 31 ∧ verseTotal .Hebrew v2_87 = 2370 := ⟨rfl, rfl⟩

/-- Exodus 31:1 (Pym 18, 895). -/
def v2_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 18 ∧ verseTotal .Hebrew v2_88 = 895 := ⟨rfl, rfl⟩

/-- Exodus 31:2 (Pym 36, 2061). -/
def v2_89 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Bet, .Shin, .MemFinal],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 36 ∧ verseTotal .Hebrew v2_89 = 2061 := ⟨rfl, rfl⟩

/-- Exodus 31:3 (Pym 42, 1967). -/
def v2_90 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Lamed, .Alef],
    [.Alef, .Tav, .Vav],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Vav, .Bet, .Tav, .Bet, .Vav, .Nun, .He],
    [.Vav, .Bet, .Dalet, .Ayin, .Tav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 42 ∧ verseTotal .Hebrew v2_90 = 1967 := ⟨rfl, rfl⟩

/-- Exodus 31:4 (Pym 29, 2846). -/
def v2_91 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Shin, .Bet],
    [.Mem, .Het, .Shin, .Bet, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Nun, .Het, .Shin, .Tav]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 29 ∧ verseTotal .Hebrew v2_91 = 2846 := ⟨rfl, rfl⟩

/-- Exodus 31:5 (Pym 35, 3500). -/
def v2_92 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Resh, .Shin, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Alef, .Tav],
    [.Vav, .Bet, .Het, .Resh, .Shin, .Tav],
    [.Ayin, .TsadiFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 35 ∧ verseTotal .Hebrew v2_92 = 3500 := ⟨rfl, rfl⟩

/-- Exodus 31:6 (Pym 71, 5156). -/
def v2_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Samekh, .Mem, .KafFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Dalet, .NunFinal],
    [.Vav, .Bet, .Lamed, .Bet],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Nun, .Tav, .Tav, .Yod],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .KafFinal]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 71 ∧ verseTotal .Hebrew v2_93 = 5156 := ⟨rfl, rfl⟩

/-- Exodus 31:7 (Pym 47, 4011). -/
def v2_94 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Lamed, .Ayin, .Dalet, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 47 ∧ verseTotal .Hebrew v2_94 = 4011 := ⟨rfl, rfl⟩

/-- Exodus 31:8 (Pym 49, 3904). -/
def v2_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.He, .Tet, .He, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 49 ∧ verseTotal .Hebrew v2_95 = 3904 := ⟨rfl, rfl⟩

/-- Exodus 31:9 (Pym 34, 2228). -/
def v2_96 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Yod, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Nun, .Vav]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 34 ∧ verseTotal .Hebrew v2_96 = 2228 := ⟨rfl, rfl⟩

/-- Exodus 31:10 (Pym 46, 2735). -/
def v2_97 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Shin, .Resh, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 46 ∧ verseTotal .Hebrew v2_97 = 2735 := ⟨rfl, rfl⟩

/-- Exodus 31:11 (Pym 42, 4343). -/
def v2_98 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .KafFinal],
    [.Yod, .Ayin, .Shin, .Vav]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 42 ∧ verseTotal .Hebrew v2_98 = 4343 := ⟨rfl, rfl⟩

/-- Exodus 31:12 (Pym 18, 930). -/
def v2_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 18 ∧ verseTotal .Hebrew v2_99 = 930 := ⟨rfl, rfl⟩

/-- Exodus 31:13 (Pym 80, 6491). -/
def v2_100 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .Kaf, .MemFinal]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 80 ∧ verseTotal .Hebrew v2_100 = 6491 := ⟨rfl, rfl⟩

/-- Exodus 31:14 (Pym 73, 5818). -/
def v2_101 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Tav],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Het, .Lamed, .Lamed, .Yod, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Shin, .He],
    [.Bet, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .Yod, .He]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 73 ∧ verseTotal .Hebrew v2_101 = 5818 := ⟨rfl, rfl⟩

/-- Exodus 31:15 (Pym 69, 6155). -/
def v2_102 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 69 ∧ verseTotal .Hebrew v2_102 = 6155 := ⟨rfl, rfl⟩

/-- Exodus 31:16 (Pym 43, 5609). -/
def v2_103 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Tav],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 43 ∧ verseTotal .Hebrew v2_103 = 5609 := ⟨rfl, rfl⟩

/-- Exodus 31:17 (Pym 75, 5971). -/
def v2_104 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Bet, .Tav],
    [.Vav, .Yod, .Nun, .Pe, .Shin]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 75 ∧ verseTotal .Hebrew v2_104 = 5971 := ⟨rfl, rfl⟩

/-- Exodus 31:18 (Pym 59, 4789). -/
def v2_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.He, .Ayin, .Dalet, .Tav],
    [.Lamed, .Het, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 59 ∧ verseTotal .Hebrew v2_105 = 4789 := ⟨rfl, rfl⟩

/-- Exodus 32:1 (Pym 117, 7009). -/
def v2_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Shin],
    [.Mem, .Shin, .He],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Qof, .Vav, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.Mem, .Shin, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Nun, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Mem, .He],
    [.He, .Yod, .He],
    [.Lamed, .Vav]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 117 ∧ verseTotal .Hebrew v2_106 = 7009 := ⟨rfl, rfl⟩

/-- Exodus 32:2 (Pym 59, 2813). -/
def v2_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Pe, .Resh, .Qof, .Vav],
    [.Nun, .Zayin, .Mem, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 59 ∧ verseTotal .Hebrew v2_107 = 2813 := ⟨rfl, rfl⟩

/-- Exodus 32:3 (Pym 44, 2432). -/
def v2_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Resh, .Qof, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Zayin, .Mem, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 44 ∧ verseTotal .Hebrew v2_108 = 2432 := ⟨rfl, rfl⟩

/-- Exodus 32:4 (Pym 68, 4024). -/
def v2_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Het, .Resh, .Tet],
    [.Vav, .Yod, .Ayin, .Shin, .He, .Vav],
    [.Ayin, .Gimel, .Lamed],
    [.Mem, .Samekh, .Kaf, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Vav, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 68 ∧ verseTotal .Hebrew v2_109 = 4024 := ⟨rfl, rfl⟩

/-- Exodus 32:5 (Pym 45, 1919). -/
def v2_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Gimel],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Het, .Resh]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 45 ∧ verseTotal .Hebrew v2_110 = 1919 := ⟨rfl, rfl⟩

/-- Exodus 32:6 (Pym 54, 4063). -/
def v2_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Tav],
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Lamed, .Tsadi, .Het, .Qof]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 54 ∧ verseTotal .Hebrew v2_111 = 4063 := ⟨rfl, rfl⟩

/-- Exodus 32:7 (Pym 43, 3473). -/
def v2_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Resh, .Dalet],
    [.Kaf, .Yod],
    [.Shin, .Het, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 43 ∧ verseTotal .Hebrew v2_112 = 3473 := ⟨rfl, rfl⟩

/-- Exodus 32:8 (Pym 86, 5652). -/
def v2_113 : VerseOf .Hebrew := [
    [.Samekh, .Resh, .Vav],
    [.Mem, .He, .Resh],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Gimel, .Lamed],
    [.Mem, .Samekh, .Kaf, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Vav, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 86 ∧ verseTotal .Hebrew v2_113 = 5652 := ⟨rfl, rfl⟩

/-- Exodus 32:9 (Pym 42, 2756). -/
def v2_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Qof, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.He, .Vav, .Alef]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 42 ∧ verseTotal .Hebrew v2_114 = 2756 := ⟨rfl, rfl⟩

/-- Exodus 32:10 (Pym 43, 1959). -/
def v2_115 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .Yod, .Het, .He],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .Yod],
    [.Bet, .He, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 43 ∧ verseTotal .Hebrew v2_115 = 1959 := ⟨rfl, rfl⟩

/-- Exodus 32:11 (Pym 76, 3761). -/
def v2_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Resh, .He],
    [.Alef, .Pe, .KafFinal],
    [.Bet, .Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 76 ∧ verseTotal .Hebrew v2_116 = 3761 := ⟨rfl, rfl⟩

/-- Exodus 32:12 (Pym 82, 4571). -/
def v2_117 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Ayin, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Lamed, .He, .Resh, .Gimel],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Shin, .Vav, .Bet],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .KafFinal],
    [.Vav, .He, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Lamed, .Ayin, .Mem, .KafFinal]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 82 ∧ verseTotal .Hebrew v2_117 = 4571 := ⟨rfl, rfl⟩

/-- Exodus 32:13 (Pym 107, 7958). -/
def v2_118 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .KafFinal],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .He],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Kaf, .MemFinal],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Zayin, .Resh, .Ayin, .Kaf, .MemFinal],
    [.Vav, .Nun, .Het, .Lamed, .Vav],
    [.Lamed, .Ayin, .Lamed, .MemFinal]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 107 ∧ verseTotal .Hebrew v2_118 = 7958 := ⟨rfl, rfl⟩

/-- Exodus 32:14 (Pym 30, 2179). -/
def v2_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Ayin, .Mem, .Vav]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 30 ∧ verseTotal .Hebrew v2_119 = 2179 := ⟨rfl, rfl⟩

/-- Exodus 32:15 (Pym 63, 4580). -/
def v2_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Vav, .Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.He, .Ayin, .Dalet, .Tav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Lamed, .Het, .Tav],
    [.Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Mem, .Shin, .Nun, .Yod],
    [.Ayin, .Bet, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Bet, .Yod, .MemFinal]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 63 ∧ verseTotal .Hebrew v2_120 = 4580 := ⟨rfl, rfl⟩

/-- Exodus 32:16 (Pym 45, 3190). -/
def v2_121 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Het, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .He, .Mem, .Kaf, .Tav, .Bet],
    [.Mem, .Kaf, .Tav, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Het, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 45 ∧ verseTotal .Hebrew v2_121 = 3190 := ⟨rfl, rfl⟩

/-- Exodus 32:17 (Pym 45, 2743). -/
def v2_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Qof, .Vav, .Lamed],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 45 ∧ verseTotal .Hebrew v2_122 = 2743 := ⟨rfl, rfl⟩

/-- Exodus 32:18 (Pym 50, 3427). -/
def v2_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Qof, .Vav, .Lamed],
    [.Ayin, .Nun, .Vav, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Vav, .Lamed],
    [.Ayin, .Nun, .Vav, .Tav],
    [.Het, .Lamed, .Vav, .Shin, .He],
    [.Qof, .Vav, .Lamed],
    [.Ayin, .Nun, .Vav, .Tav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Mem, .Ayin]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 50 ∧ verseTotal .Hebrew v2_123 = 3427 := ⟨rfl, rfl⟩

/-- Exodus 32:19 (Pym 71, 6100). -/
def v2_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed],
    [.Vav, .Mem, .Het, .Lamed, .Tav],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Lamed, .Het, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .He, .Resh]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 71 ∧ verseTotal .Hebrew v2_124 = 6100 := ⟨rfl, rfl⟩

/-- Exodus 32:20 (Pym 63, 5149). -/
def v2_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Tet, .Het, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Qof],
    [.Vav, .Yod, .Zayin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Qof],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 63 ∧ verseTotal .Hebrew v2_125 = 5149 := ⟨rfl, rfl⟩

/-- Exodus 32:21 (Pym 45, 2110). -/
def v2_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.He, .Bet, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Tet, .Alef, .He],
    [.Gimel, .Dalet, .Lamed, .He]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 45 ∧ verseTotal .Hebrew v2_126 = 2110 := ⟨rfl, rfl⟩

/-- Exodus 32:22 (Pym 40, 2628). -/
def v2_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Ayin],
    [.He, .Vav, .Alef]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 40 ∧ verseTotal .Hebrew v2_127 = 2628 := ⟨rfl, rfl⟩

/-- Exodus 32:23 (Pym 74, 3991). -/
def v2_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.Mem, .Shin, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Nun, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Mem, .He],
    [.He, .Yod, .He],
    [.Lamed, .Vav]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 74 ∧ verseTotal .Hebrew v2_128 = 3991 := ⟨rfl, rfl⟩

/-- Exodus 32:24 (Pym 47, 2622). -/
def v2_129 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Yod],
    [.Zayin, .He, .Bet],
    [.He, .Tav, .Pe, .Resh, .Qof, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Lamed, .Kaf, .He, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Ayin, .Gimel, .Lamed],
    [.He, .Zayin, .He]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 47 ∧ verseTotal .Hebrew v2_129 = 2622 := ⟨rfl, rfl⟩

/-- Exodus 32:25 (Pym 41, 2773). -/
def v2_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Pe, .Resh, .Ayin],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Shin, .Mem, .Tsadi, .He],
    [.Bet, .Qof, .Mem, .Yod, .He, .MemFinal]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 41 ∧ verseTotal .Hebrew v2_130 = 2773 := ⟨rfl, rfl⟩

/-- Exodus 32:26 (Pym 50, 1927). -/
def v2_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Shin, .He],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 50 ∧ verseTotal .Hebrew v2_131 = 1927 := ⟨rfl, rfl⟩

/-- Exodus 32:27 (Pym 99, 7325). -/
def v2_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Yod, .Mem, .Vav],
    [.Alef, .Yod, .Shin],
    [.Het, .Resh, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Kaf, .Vav],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Shin, .Vav, .Bet, .Vav],
    [.Mem, .Shin, .Ayin, .Resh],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Vav, .He, .Resh, .Gimel, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .Vav]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 99 ∧ verseTotal .Hebrew v2_132 = 7325 := ⟨rfl, rfl⟩

/-- Exodus 32:28 (Pym 47, 2959). -/
def v2_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Alef, .Yod, .Shin]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 47 ∧ verseTotal .Hebrew v2_133 = 2959 := ⟨rfl, rfl⟩

/-- Exodus 32:29 (Pym 57, 2598). -/
def v2_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Dalet, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Bet, .Bet, .Nun, .Vav],
    [.Vav, .Bet, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Resh, .Kaf, .He]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 57 ∧ verseTotal .Hebrew v2_134 = 2598 := ⟨rfl, rfl⟩

/-- Exodus 32:30 (Pym 70, 3982). -/
def v2_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Het, .Tet, .Alef, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Alef, .Kaf, .Pe, .Resh, .He],
    [.Bet, .Ayin, .Dalet],
    [.Het, .Tet, .Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 70 ∧ verseTotal .Hebrew v2_135 = 3982 := ⟨rfl, rfl⟩

/-- Exodus 32:31 (Pym 53, 1771). -/
def v2_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Alef],
    [.Het, .Tet, .Alef],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Het, .Tet, .Alef, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Zayin, .He, .Bet]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 53 ∧ verseTotal .Hebrew v2_136 = 1771 := ⟨rfl, rfl⟩

/-- Exodus 32:32 (Pym 38, 3671). -/
def v2_137 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Alef],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Nun, .Yod],
    [.Nun, .Alef],
    [.Mem, .Samekh, .Pe, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet, .Tav]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 38 ∧ verseTotal .Hebrew v2_137 = 3671 := ⟨rfl, rfl⟩

/-- Exodus 32:33 (Pym 34, 1763). -/
def v2_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Mem, .Het, .Nun, .Vav],
    [.Mem, .Samekh, .Pe, .Resh, .Yod]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 34 ∧ verseTotal .Hebrew v2_138 = 1763 := ⟨rfl, rfl⟩

/-- Exodus 32:34 (Pym 67, 4190). -/
def v2_139 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Yod, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Pe, .Qof, .Dalet, .Yod],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Tet, .Alef, .Tav, .MemFinal]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 67 ∧ verseTotal .Hebrew v2_139 = 4190 := ⟨rfl, rfl⟩

/-- Exodus 32:35 (Pym 37, 3259). -/
def v2_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 37 ∧ verseTotal .Hebrew v2_140 = 3259 := ⟨rfl, rfl⟩

/-- Exodus 33:1 (Pym 92, 6583). -/
def v2_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed, .He],
    [.Mem, .Zayin, .He],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav, .Nun, .Nun, .He]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 92 ∧ verseTotal .Hebrew v2_141 = 6583 := ⟨rfl, rfl⟩

/-- Exodus 33:2 (Pym 56, 3681). -/
def v2_142 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Gimel, .Resh, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 56 ∧ verseTotal .Hebrew v2_142 = 3681 := ⟨rfl, rfl⟩

/-- Exodus 33:3 (Pym 51, 3302). -/
def v2_143 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Lamed, .He],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Qof, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.Alef, .Tav, .He],
    [.Pe, .NunFinal],
    [.Alef, .Kaf, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 51 ∧ verseTotal .Hebrew v2_143 = 3302 := ⟨rfl, rfl⟩

/-- Exodus 33:4 (Pym 44, 3160). -/
def v2_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Tav, .Vav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Dalet, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 44 ∧ verseTotal .Hebrew v2_144 = 3160 := ⟨rfl, rfl⟩

/-- Exodus 33:5 (Pym 90, 5579). -/
def v2_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Qof, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.Resh, .Gimel, .Ayin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Ayin, .Lamed, .He],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Vav, .Kaf, .Lamed, .Yod, .Tav, .Yod, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Vav, .Resh, .Dalet],
    [.Ayin, .Dalet, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Dalet, .Ayin, .He],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 90 ∧ verseTotal .Hebrew v2_145 = 5579 := ⟨rfl, rfl⟩

/-- Exodus 33:6 (Pym 28, 2181). -/
def v2_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Tsadi, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Mem, .He, .Resh],
    [.Het, .Vav, .Resh, .Bet]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 28 ∧ verseTotal .Hebrew v2_146 = 2181 := ⟨rfl, rfl⟩

/-- Exodus 33:7 (Pym 90, 3914). -/
def v2_147 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .He],
    [.Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Nun, .Tet, .He],
    [.Lamed, .Vav],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.He, .Resh, .Het, .Qof],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Qof, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 90 ∧ verseTotal .Hebrew v2_147 = 3914 := ⟨rfl, rfl⟩

/-- Exodus 33:8 (Pym 65, 3007). -/
def v2_148 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Tsadi, .Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .He, .Lamed],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Nun, .Tsadi, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed, .Vav],
    [.Vav, .He, .Bet, .Yod, .Tet, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Shin, .He],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Vav],
    [.He, .Alef, .He, .Lamed, .He]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 65 ∧ verseTotal .Hebrew v2_148 = 3007 := ⟨rfl, rfl⟩

/-- Exodus 33:9 (Pym 46, 2265). -/
def v2_149 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.He, .Alef, .He, .Lamed, .He],
    [.Yod, .Resh, .Dalet],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Mem, .Shin, .He]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 46 ∧ verseTotal .Hebrew v2_149 = 2265 := ⟨rfl, rfl⟩

/-- Exodus 33:10 (Pym 54, 3599). -/
def v2_150 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Qof, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Alef, .Yod, .Shin],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed, .Vav]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 54 ∧ verseTotal .Hebrew v2_150 = 3599 := ⟨rfl, rfl⟩

/-- Exodus 33:11 (Pym 83, 5531). -/
def v2_151 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Shin, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Mem, .Shin, .Resh, .Tav, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Nun, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Shin],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 83 ∧ verseTotal .Hebrew v2_151 = 5531 := ⟨rfl, rfl⟩

/-- Exodus 33:12 (Pym 93, 7628). -/
def v2_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .He],
    [.Alef, .Tav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Ayin, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.He, .Vav, .Dalet, .Ayin, .Tav, .Nun, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Lamed, .Het],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Mem, .Resh, .Tav],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod, .KafFinal],
    [.Bet, .Shin, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 93 ∧ verseTotal .Hebrew v2_152 = 7628 := ⟨rfl, rfl⟩

/-- Exodus 33:13 (Pym 72, 3231). -/
def v2_153 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.He, .Vav, .Dalet, .Ayin, .Nun, .Yod],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Alef, .Dalet, .Ayin, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .Zayin, .He]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 72 ∧ verseTotal .Hebrew v2_153 = 3231 := ⟨rfl, rfl⟩

/-- Exodus 33:14 (Pym 20, 992). -/
def v2_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Nun, .Yod],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .He, .Nun, .Het, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 20 ∧ verseTotal .Hebrew v2_154 = 992 := ⟨rfl, rfl⟩

/-- Exodus 33:15 (Pym 33, 1310). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Lamed, .Nun, .Vav],
    [.Mem, .Zayin, .He]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 33 ∧ verseTotal .Hebrew v2_155 = 1310 := ⟨rfl, rfl⟩

/-- Exodus 33:16 (Pym 80, 3329). -/
def v2_156 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .He],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Alef, .Pe, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Yod],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 80 ∧ verseTotal .Hebrew v2_156 = 3329 := ⟨rfl, rfl⟩

/-- Exodus 33:17 (Pym 57, 4018). -/
def v2_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef, .Tav],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Dalet, .Ayin, .KafFinal],
    [.Bet, .Shin, .MemFinal]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 57 ∧ verseTotal .Hebrew v2_157 = 4018 := ⟨rfl, rfl⟩

/-- Exodus 33:18 (Pym 18, 1021). -/
def v2_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Dalet, .KafFinal]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 18 ∧ verseTotal .Hebrew v2_158 = 1021 := ⟨rfl, rfl⟩

/-- Exodus 33:19 (Pym 71, 5463). -/
def v2_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Bet, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Tet, .Vav, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Het, .Nun, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .NunFinal],
    [.Vav, .Resh, .Het, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Het, .MemFinal]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 71 ∧ verseTotal .Hebrew v2_159 = 5463 := ⟨rfl, rfl⟩

/-- Exodus 33:20 (Pym 36, 2322). -/
def v2_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Yod]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 36 ∧ verseTotal .Hebrew v2_160 = 2322 := ⟨rfl, rfl⟩

/-- Exodus 33:21 (Pym 30, 1889). -/
def v2_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Nun, .Tsadi, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Vav, .Resh]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 30 ∧ verseTotal .Hebrew v2_161 = 1889 := ⟨rfl, rfl⟩

/-- Exodus 33:22 (Pym 45, 3497). -/
def v2_162 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Kaf, .Bet, .Dalet, .Yod],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .KafFinal],
    [.Bet, .Nun, .Qof, .Resh, .Tav],
    [.He, .Tsadi, .Vav, .Resh],
    [.Vav, .Shin, .Kaf, .Tav, .Yod],
    [.Kaf, .Pe, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Bet, .Resh, .Yod]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 45 ∧ verseTotal .Hebrew v2_162 = 3497 := ⟨rfl, rfl⟩

/-- Exodus 33:23 (Pym 32, 2823). -/
def v2_163 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Pe, .Yod],
    [.Vav, .Resh, .Alef, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 32 ∧ verseTotal .Hebrew v2_163 = 2823 := ⟨rfl, rfl⟩

/-- Exodus 34:1 (Pym 83, 7518). -/
def v2_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Pe, .Samekh, .Lamed],
    [.Lamed, .KafFinal],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Tav, .Bet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .Resh, .Tav]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 83 ∧ verseTotal .Hebrew v2_164 = 7518 := ⟨rfl, rfl⟩

/-- Exodus 34:2 (Pym 46, 3409). -/
def v2_165 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Lamed, .Yod, .Tav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Vav, .Nun, .Tsadi, .Bet, .Tav],
    [.Lamed, .Yod],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 46 ∧ verseTotal .Hebrew v2_165 = 3409 := ⟨rfl, rfl⟩

/-- Exodus 34:3 (Pym 59, 2610). -/
def v2_166 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.He, .He, .Resh],
    [.Gimel, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.He, .He, .Resh],
    [.He, .He, .Vav, .Alef]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 59 ∧ verseTotal .Hebrew v2_166 = 2610 := ⟨rfl, rfl⟩

/-- Exodus 34:4 (Pym 80, 5317). -/
def v2_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Samekh, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 80 ∧ verseTotal .Hebrew v2_167 = 5317 := ⟨rfl, rfl⟩

/-- Exodus 34:5 (Pym 35, 2077). -/
def v2_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 35 ∧ verseTotal .Hebrew v2_168 = 2077 := ⟨rfl, rfl⟩

/-- Exodus 34:6 (Pym 56, 2413). -/
def v2_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Vav, .Het, .Nun, .Vav, .NunFinal],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 56 ∧ verseTotal .Hebrew v2_169 = 2413 := ⟨rfl, rfl⟩

/-- Exodus 34:7 (Pym 78, 4321). -/
def v2_170 : VerseOf .Hebrew := [
    [.Nun, .Tsadi, .Resh],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Pe, .Shin, .Ayin],
    [.Vav, .Het, .Tet, .Alef, .He],
    [.Vav, .Nun, .Qof, .He],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Bet, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 78 ∧ verseTotal .Hebrew v2_170 = 4321 := ⟨rfl, rfl⟩

/-- Exodus 34:8 (Pym 22, 1752). -/
def v2_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Qof, .Dalet],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 22 ∧ verseTotal .Hebrew v2_171 = 1752 := ⟨rfl, rfl⟩

/-- Exodus 34:9 (Pym 80, 4394). -/
def v2_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Lamed, .KafFinal],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Qof, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Ayin, .Vav, .Nun, .Nun, .Vav],
    [.Vav, .Lamed, .Het, .Tet, .Alef, .Tav, .Nun, .Vav],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .Nun, .Vav]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 80 ∧ verseTotal .Hebrew v2_172 = 4394 := ⟨rfl, rfl⟩

/-- Exodus 34:10 (Pym 113, 7867). -/
def v2_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Resh, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Nun, .Pe, .Lamed, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Bet, .Resh, .Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Vav, .Resh, .Alef],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 113 ∧ verseTotal .Hebrew v2_173 = 7867 := ⟨rfl, rfl⟩

/-- Exodus 34:11 (Pym 71, 4347). -/
def v2_174 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Gimel, .Resh, .Shin],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 71 ∧ verseTotal .Hebrew v2_174 = 4347 := ⟨rfl, rfl⟩

/-- Exodus 34:12 (Pym 53, 4986). -/
def v2_175 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Kaf, .Resh, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Pe, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Mem, .Vav, .Qof, .Shin],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 53 ∧ verseTotal .Hebrew v2_175 = 4986 := ⟨rfl, rfl⟩

/-- Exodus 34:13 (Pym 43, 5811). -/
def v2_176 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .MemFinal],
    [.Tav, .Tav, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tsadi, .Bet, .Tav, .MemFinal],
    [.Tav, .Shin, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh, .Yod, .Vav],
    [.Tav, .Kaf, .Resh, .Tav, .Vav, .NunFinal]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 43 ∧ verseTotal .Hebrew v2_176 = 5811 := ⟨rfl, rfl⟩

/-- Exodus 34:14 (Pym 36, 2197). -/
def v2_177 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .Alef, .Lamed],
    [.Alef, .Het, .Resh],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Nun, .Alef],
    [.Shin, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Nun, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 36 ∧ verseTotal .Hebrew v2_177 = 2197 := ⟨rfl, rfl⟩

/-- Exodus 34:15 (Pym 61, 3812). -/
def v2_178 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Tav, .Kaf, .Resh, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Zayin, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 61 ∧ verseTotal .Hebrew v2_178 = 3812 := ⟨rfl, rfl⟩

/-- Exodus 34:16 (Pym 56, 2898). -/
def v2_179 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Bet, .Nun, .Tav, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Zayin, .Nun, .Vav],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He, .NunFinal],
    [.Vav, .He, .Zayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He, .NunFinal]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 56 ∧ verseTotal .Hebrew v2_179 = 2898 := ⟨rfl, rfl⟩

/-- Exodus 34:17 (Pym 16, 1027). -/
def v2_180 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Samekh, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 16 ∧ verseTotal .Hebrew v2_180 = 1027 := ⟨rfl, rfl⟩

/-- Exodus 34:18 (Pym 71, 6546). -/
def v2_181 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Tav, .Shin, .Mem, .Resh],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .KafFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Het, .Dalet, .Shin],
    [.He, .Alef, .Bet, .Yod, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Alef, .Bet, .Yod, .Bet],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 71 ∧ verseTotal .Hebrew v2_181 = 6546 := ⟨rfl, rfl⟩

/-- Exodus 34:19 (Pym 30, 2626). -/
def v2_182 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Pe, .Tet, .Resh],
    [.Resh, .Het, .MemFinal],
    [.Lamed, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Qof, .Nun, .KafFinal],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Pe, .Tet, .Resh],
    [.Shin, .Vav, .Resh],
    [.Vav, .Shin, .He]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 30 ∧ verseTotal .Hebrew v2_182 = 2626 := ⟨rfl, rfl⟩

/-- Exodus 34:20 (Pym 58, 4267). -/
def v2_183 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Tet, .Resh],
    [.Het, .Mem, .Vav, .Resh],
    [.Tav, .Pe, .Dalet, .He],
    [.Bet, .Shin, .He],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Dalet, .He],
    [.Vav, .Ayin, .Resh, .Pe, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Tav, .Pe, .Dalet, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Pe, .Nun, .Yod],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 58 ∧ verseTotal .Hebrew v2_183 = 4267 := ⟨rfl, rfl⟩

/-- Exodus 34:21 (Pym 41, 5169). -/
def v2_184 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Tav, .Shin, .Bet, .Tav],
    [.Bet, .Het, .Resh, .Yod, .Shin],
    [.Vav, .Bet, .Qof, .Tsadi, .Yod, .Resh],
    [.Tav, .Shin, .Bet, .Tav]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 41 ∧ verseTotal .Hebrew v2_184 = 5169 := ⟨rfl, rfl⟩

/-- Exodus 34:22 (Pym 43, 3838). -/
def v2_185 : VerseOf .Hebrew := [
    [.Vav, .Het, .Gimel],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Het, .Gimel],
    [.He, .Alef, .Samekh, .Yod, .PeFinal],
    [.Tav, .Qof, .Vav, .Pe, .Tav],
    [.He, .Shin, .Nun, .He]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 43 ∧ verseTotal .Hebrew v2_185 = 3838 := ⟨rfl, rfl⟩

/-- Exodus 34:23 (Pym 45, 2960). -/
def v2_186 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.Yod, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Vav, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 45 ∧ verseTotal .Hebrew v2_186 = 2960 := ⟨rfl, rfl⟩

/-- Exodus 34:24 (Pym 82, 6040). -/
def v2_187 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Vav, .Resh, .Yod, .Shin],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Resh, .Het, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Mem, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Bet, .Ayin, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 82 ∧ verseTotal .Hebrew v2_187 = 6040 := ⟨rfl, rfl⟩

/-- Exodus 34:25 (Pym 37, 1707). -/
def v2_188 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Het, .Tet],
    [.Ayin, .Lamed],
    [.Het, .Mem, .TsadiFinal],
    [.Dalet, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Zayin, .Bet, .Het],
    [.Het, .Gimel],
    [.He, .Pe, .Samekh, .Het]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 37 ∧ verseTotal .Hebrew v2_188 = 1707 := ⟨rfl, rfl⟩

/-- Exodus 34:26 (Pym 47, 3400). -/
def v2_189 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Tav, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Shin, .Lamed],
    [.Gimel, .Dalet, .Yod],
    [.Bet, .Het, .Lamed, .Bet],
    [.Alef, .Mem, .Vav]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 47 ∧ verseTotal .Hebrew v2_189 = 3400 := ⟨rfl, rfl⟩

/-- Exodus 34:27 (Pym 66, 4967). -/
def v2_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .Tav, .Bet],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 66 ∧ verseTotal .Hebrew v2_190 = 4967 := ⟨rfl, rfl⟩

/-- Exodus 34:28 (Pym 81, 5728). -/
def v2_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Tav, .He],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 81 ∧ verseTotal .Hebrew v2_191 = 5728 := ⟨rfl, rfl⟩

/-- Exodus 34:29 (Pym 74, 5802). -/
def v2_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Resh, .Dalet, .Tav],
    [.Mem, .Shin, .He],
    [.Mem, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Vav, .Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.He, .Ayin, .Dalet, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Bet, .Resh, .Dalet, .Tav, .Vav],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Vav, .Mem, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Qof, .Resh, .NunFinal],
    [.Ayin, .Vav, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 74 ∧ verseTotal .Hebrew v2_192 = 5802 := ⟨rfl, rfl⟩

/-- Exodus 34:30 (Pym 52, 3739). -/
def v2_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .He, .Nun, .He],
    [.Qof, .Resh, .NunFinal],
    [.Ayin, .Vav, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Gimel, .Shin, .Tav],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 52 ∧ verseTotal .Hebrew v2_193 = 3739 := ⟨rfl, rfl⟩

/-- Exodus 34:31 (Pym 50, 2551). -/
def v2_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Bet, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed, .He, .MemFinal]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 50 ∧ verseTotal .Hebrew v2_194 = 2551 := ⟨rfl, rfl⟩

/-- Exodus 34:32 (Pym 50, 3387). -/
def v2_195 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Nun, .Gimel, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 50 ∧ verseTotal .Hebrew v2_195 = 3387 := ⟨rfl, rfl⟩

/-- Exodus 34:33 (Pym 28, 1921). -/
def v2_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Mem, .Shin, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Mem, .Samekh, .Vav, .He]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 28 ∧ verseTotal .Hebrew v2_196 = 1921 := ⟨rfl, rfl⟩

/-- Exodus 34:34 (Pym 66, 4529). -/
def v2_197 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Yod, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Samekh, .Vav, .He],
    [.Ayin, .Dalet],
    [.Tsadi, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Vav, .He]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 66 ∧ verseTotal .Hebrew v2_197 = 4529 := ⟨rfl, rfl⟩

/-- Exodus 34:35 (Pym 67, 5000). -/
def v2_198 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Kaf, .Yod],
    [.Qof, .Resh, .NunFinal],
    [.Ayin, .Vav, .Resh],
    [.Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Samekh, .Vav, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 67 ∧ verseTotal .Hebrew v2_198 = 5000 := ⟨rfl, rfl⟩

/-- Exodus 35:1 (Pym 58, 4523). -/
def v2_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .He],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 58 ∧ verseTotal .Hebrew v2_199 = 4523 := ⟨rfl, rfl⟩

/-- Exodus 35:2 (Pym 67, 5462). -/
def v2_200 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Shin, .He],
    [.Bet, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 67 ∧ verseTotal .Hebrew v2_200 = 5462 := ⟨rfl, rfl⟩

/-- Exodus 35:3 (Pym 27, 2639). -/
def v2_201 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Bet, .Ayin, .Resh, .Vav],
    [.Alef, .Shin],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 27 ∧ verseTotal .Hebrew v2_201 = 2639 := ⟨rfl, rfl⟩

/-- Exodus 35:4 (Pym 47, 3153). -/
def v2_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 47 ∧ verseTotal .Hebrew v2_202 = 3153 := ⟨rfl, rfl⟩

/-- Exodus 35:5 (Pym 55, 3921). -/
def v2_203 : VerseOf .Hebrew := [
    [.Qof, .Het, .Vav],
    [.Mem, .Alef, .Tav, .Kaf, .MemFinal],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Lamed, .Bet, .Vav],
    [.Yod, .Bet, .Yod, .Alef, .He],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Het, .Shin, .Tav]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 55 ∧ verseTotal .Hebrew v2_203 = 3921 := ⟨rfl, rfl⟩

/-- Exodus 35:6 (Pym 28, 3167). -/
def v2_204 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Vav, .Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 28 ∧ verseTotal .Hebrew v2_204 = 3167 := ⟨rfl, rfl⟩

/-- Exodus 35:7 (Pym 31, 2861). -/
def v2_205 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Tav],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Mem, .Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Resh, .Tav],
    [.Tav, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 31 ∧ verseTotal .Hebrew v2_205 = 2861 := ⟨rfl, rfl⟩

/-- Exodus 35:8 (Pym 35, 2749). -/
def v2_206 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Alef, .Vav, .Resh],
    [.Vav, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Lamed, .Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 35 ∧ verseTotal .Hebrew v2_206 = 2749 := ⟨rfl, rfl⟩

/-- Exodus 35:9 (Pym 28, 1119). -/
def v2_207 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Shin, .He, .MemFinal],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Lamed, .Het, .Shin, .NunFinal]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 28 ∧ verseTotal .Hebrew v2_207 = 1119 := ⟨rfl, rfl⟩

/-- Exodus 35:10 (Pym 34, 1708). -/
def v2_208 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Bet, .Kaf, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 34 ∧ verseTotal .Hebrew v2_208 = 1708 := ⟨rfl, rfl⟩

/-- Exodus 35:11 (Pym 58, 5233). -/
def v2_209 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Samekh, .He, .Vav],
    [.Alef, .Tav],
    [.Qof, .Resh, .Samekh, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Shin, .Yod, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 58 ∧ verseTotal .Hebrew v2_209 = 5233 := ⟨rfl, rfl⟩

/-- Exodus 35:12 (Pym 31, 3424). -/
def v2_210 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Kaf, .Tav],
    [.He, .Mem, .Samekh, .KafFinal]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 31 ∧ verseTotal .Hebrew v2_210 = 3424 := ⟨rfl, rfl⟩

/-- Exodus 35:13 (Pym 34, 2416). -/
def v2_211 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.He, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 34 ∧ verseTotal .Hebrew v2_211 = 2416 := ⟨rfl, rfl⟩

/-- Exodus 35:14 (Pym 38, 3942). -/
def v2_212 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Resh, .Tav],
    [.He, .Mem, .Alef, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Alef, .Vav, .Resh]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 38 ∧ verseTotal .Hebrew v2_212 = 3942 := ⟨rfl, rfl⟩

/-- Exodus 35:15 (Pym 61, 5986). -/
def v2_213 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.He, .Pe, .Tav, .Het],
    [.Lamed, .Pe, .Tav, .Het],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 61 ∧ verseTotal .Hebrew v2_213 = 5986 := ⟨rfl, rfl⟩

/-- Exodus 35:16 (Pym 54, 4602). -/
def v2_214 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Bet, .Resh],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Nun, .Vav]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 54 ∧ verseTotal .Hebrew v2_214 = 4602 := ⟨rfl, rfl⟩

/-- Exodus 35:17 (Pym 38, 3322). -/
def v2_215 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Qof, .Lamed, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 38 ∧ verseTotal .Hebrew v2_215 = 3322 := ⟨rfl, rfl⟩

/-- Exodus 35:18 (Pym 32, 4266). -/
def v2_216 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .Tav, .Dalet, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Dalet, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Tav, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 32 ∧ verseTotal .Hebrew v2_216 = 4266 := ⟨rfl, rfl⟩

/-- Exodus 35:19 (Pym 52, 4059). -/
def v2_217 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Shin, .Resh, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 52 ∧ verseTotal .Hebrew v2_217 = 4059 := ⟨rfl, rfl⟩

/-- Exodus 35:20 (Pym 26, 1795). -/
def v2_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .He]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 26 ∧ verseTotal .Hebrew v2_218 = 1795 := ⟨rfl, rfl⟩

/-- Exodus 35:21 (Pym 85, 5733). -/
def v2_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Vav],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Bet, .He],
    [.Resh, .Vav, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Vav, .Lamed, .Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 85 ∧ verseTotal .Hebrew v2_219 = 5733 := ⟨rfl, rfl⟩

/-- Exodus 35:22 (Pym 81, 3936). -/
def v2_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Lamed, .Bet],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Het, .Het],
    [.Vav, .Nun, .Zayin, .MemFinal],
    [.Vav, .Tet, .Bet, .Ayin, .Tav],
    [.Vav, .Kaf, .Vav, .Mem, .Zayin],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Yod, .PeFinal],
    [.Tav, .Nun, .Vav, .Pe, .Tav],
    [.Zayin, .He, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 81 ∧ verseTotal .Hebrew v2_220 = 3936 := ⟨rfl, rfl⟩

/-- Exodus 35:23 (Pym 71, 6967). -/
def v2_221 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Vav, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Resh, .Tav],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Mem, .Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Resh, .Tav],
    [.Tav, .Het, .Shin, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 71 ∧ verseTotal .Hebrew v2_221 = 6967 := ⟨rfl, rfl⟩

/-- Exodus 35:24 (Pym 73, 6162). -/
def v2_222 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Het, .Shin, .Tav],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.He, .Bet, .Yod, .Alef, .Vav]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 73 ∧ verseTotal .Hebrew v2_222 = 6162 := ⟨rfl, rfl⟩

/-- Exodus 35:25 (Pym 63, 5655). -/
def v2_223 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .He],
    [.Het, .Kaf, .Mem, .Tav],
    [.Lamed, .Bet],
    [.Bet, .Yod, .Dalet, .Yod, .He],
    [.Tet, .Vav, .Vav],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Mem, .Tet, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Shin]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 63 ∧ verseTotal .Hebrew v2_223 = 5655 := ⟨rfl, rfl⟩

/-- Exodus 35:26 (Pym 36, 2480). -/
def v2_224 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Tav, .Nun, .He],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Tet, .Vav, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 36 ∧ verseTotal .Hebrew v2_224 = 2480 := ⟨rfl, rfl⟩

/-- Exodus 35:27 (Pym 44, 2351). -/
def v2_225 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Alef, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.He, .Shin, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Lamed, .Het, .Shin, .NunFinal]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 44 ∧ verseTotal .Hebrew v2_225 = 2351 := ⟨rfl, rfl⟩

/-- Exodus 35:28 (Pym 40, 3517). -/
def v2_226 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Shin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Alef, .Vav, .Resh],
    [.Vav, .Lamed, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Lamed, .Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 40 ∧ verseTotal .Hebrew v2_226 = 3517 := ⟨rfl, rfl⟩

/-- Exodus 35:29 (Pym 78, 4511). -/
def v2_227 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Bet],
    [.Lamed, .Bet, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Dalet, .Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 78 ∧ verseTotal .Hebrew v2_227 = 4511 := ⟨rfl, rfl⟩

/-- Exodus 35:30 (Pym 56, 2914). -/
def v2_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Vav],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .MemFinal],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 56 ∧ verseTotal .Hebrew v2_228 = 2914 := ⟨rfl, rfl⟩

/-- Exodus 35:31 (Pym 41, 1970). -/
def v2_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav, .Vav],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Bet, .Tav, .Bet, .Vav, .Nun, .He],
    [.Vav, .Bet, .Dalet, .Ayin, .Tav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 41 ∧ verseTotal .Hebrew v2_229 = 1970 := ⟨rfl, rfl⟩

/-- Exodus 35:32 (Pym 29, 2846). -/
def v2_230 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .Shin, .Bet],
    [.Mem, .Het, .Shin, .Bet, .Tav],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Bet, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Nun, .Het, .Shin, .Tav]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 29 ∧ verseTotal .Hebrew v2_230 = 2846 := ⟨rfl, rfl⟩

/-- Exodus 35:33 (Pym 40, 4645). -/
def v2_231 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Resh, .Shin, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Alef, .Tav],
    [.Vav, .Bet, .Het, .Resh, .Shin, .Tav],
    [.Ayin, .TsadiFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Mem, .Het, .Shin, .Bet, .Tav]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 40 ∧ verseTotal .Hebrew v2_231 = 4645 := ⟨rfl, rfl⟩

/-- Exodus 35:34 (Pym 37, 1583). -/
def v2_232 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Vav, .Resh, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Lamed, .Bet, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .He, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Samekh, .Mem, .KafFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Dalet, .NunFinal]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 37 ∧ verseTotal .Hebrew v2_232 = 1583 := ⟨rfl, rfl⟩

/-- Exodus 35:35 (Pym 85, 8376). -/
def v2_233 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Kaf, .Mem, .Tav],
    [.Lamed, .Bet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Het, .Resh, .Shin],
    [.Vav, .Het, .Shin, .Bet],
    [.Vav, .Resh, .Qof, .MemFinal],
    [.Bet, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Bet, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Bet, .Shin, .Shin],
    [.Vav, .Alef, .Resh, .Gimel],
    [.Ayin, .Shin, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Het, .Shin, .Bet, .Yod],
    [.Mem, .Het, .Shin, .Bet, .Tav]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 85 ∧ verseTotal .Hebrew v2_233 = 8376 := ⟨rfl, rfl⟩

/-- Exodus 36:1 (Pym 89, 6516). -/
def v2_234 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Vav, .Alef, .He, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Tav, .Bet, .Vav, .Nun, .He],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 89 ∧ verseTotal .Hebrew v2_234 = 6516 := ⟨rfl, rfl⟩

/-- Exodus 36:2 (Pym 87, 5191). -/
def v2_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Vav],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Qof, .Resh, .Bet, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Alef, .Tav, .He]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 87 ∧ verseTotal .Hebrew v2_235 = 5191 := ⟨rfl, rfl⟩

/-- Exodus 36:3 (Pym 87, 6403). -/
def v2_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .He, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Dalet, .Bet, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 87 ∧ verseTotal .Hebrew v2_236 = 6403 := ⟨rfl, rfl⟩

/-- Exodus 36:4 (Pym 54, 4104). -/
def v2_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.He, .Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Ayin, .Shin, .Yod, .MemFinal]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 54 ∧ verseTotal .Hebrew v2_237 = 4104 := ⟨rfl, rfl⟩

/-- Exodus 36:5 (Pym 59, 3465). -/
def v2_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Resh, .Bet, .Yod, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Mem, .Dalet, .Yod],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Alef, .Tav, .He]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 59 ∧ verseTotal .Hebrew v2_238 = 3465 := ⟨rfl, rfl⟩

/-- Exodus 36:6 (Pym 70, 4214). -/
def v2_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Yod, .Kaf, .Lamed, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Mem, .He, .Bet, .Yod, .Alef]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 70 ∧ verseTotal .Hebrew v2_239 = 4214 := ⟨rfl, rfl⟩

/-- Exodus 36:7 (Pym 36, 2591). -/
def v2_240 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Yod, .Tav, .He],
    [.Dalet, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Vav, .Tav, .Resh]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 36 ∧ verseTotal .Hebrew v2_240 = 2591 := ⟨rfl, rfl⟩

/-- Exodus 36:8 (Pym 81, 8489). -/
def v2_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Bet, .Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Vav, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 81 ∧ verseTotal .Hebrew v2_241 = 8489 := ⟨rfl, rfl⟩

/-- Exodus 36:9 (Pym 64, 4488). -/
def v2_242 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Bet, .Alef, .Mem, .He],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 64 ∧ verseTotal .Hebrew v2_242 = 4488 := ⟨rfl, rfl⟩

/-- Exodus 36:10 (Pym 44, 4622). -/
def v2_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Bet, .Resh],
    [.Alef, .Tav],
    [.Het, .Mem, .Shin],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.Vav, .Het, .Mem, .Shin],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Het, .Bet, .Resh],
    [.Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 44 ∧ verseTotal .Hebrew v2_243 = 4622 := ⟨rfl, rfl⟩

/-- Exodus 36:11 (Pym 70, 7388). -/
def v2_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .Qof, .Tsadi, .He],
    [.Bet, .Mem, .Het, .Bet, .Resh, .Tav],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Bet, .Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Qof, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Bet, .Mem, .Het, .Bet, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 70 ∧ verseTotal .Hebrew v2_244 = 7388 := ⟨rfl, rfl⟩

/-- Exodus 36:12 (Pym 78, 7497). -/
def v2_245 : VerseOf .Hebrew := [
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Ayin, .Shin, .He],
    [.Bet, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Ayin, .Shin, .He],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Het, .Bet, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Mem, .Qof, .Bet, .Yod, .Lamed, .Tav],
    [.He, .Lamed, .Lamed, .Alef, .Tav],
    [.Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 78 ∧ verseTotal .Hebrew v2_245 = 7497 := ⟨rfl, rfl⟩

/-- Exodus 36:13 (Pym 54, 4200). -/
def v2_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Qof, .Resh, .Samekh, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Het, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Ayin, .Tav],
    [.Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.Bet, .Qof, .Resh, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 54 ∧ verseTotal .Hebrew v2_246 = 4200 := ⟨rfl, rfl⟩

/-- Exodus 36:14 (Pym 43, 4645). -/
def v2_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 43 ∧ verseTotal .Hebrew v2_247 = 4645 := ⟨rfl, rfl⟩

/-- Exodus 36:15 (Pym 64, 5846). -/
def v2_248 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Yod, .Resh, .Yod, .Ayin, .Tav]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 64 ∧ verseTotal .Hebrew v2_248 = 5846 := ⟨rfl, rfl⟩

/-- Exodus 36:16 (Pym 33, 3444). -/
def v2_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Bet, .Resh],
    [.Alef, .Tav],
    [.Het, .Mem, .Shin],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Shin],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Lamed, .Bet, .Dalet]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 33 ∧ verseTotal .Hebrew v2_249 = 3444 := ⟨rfl, rfl⟩

/-- Exodus 36:17 (Pym 70, 7137). -/
def v2_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Qof, .Yod, .Tsadi, .Nun, .He],
    [.Bet, .Mem, .Het, .Bet, .Resh, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Ayin, .Shin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Het, .Bet, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 70 ∧ verseTotal .Hebrew v2_250 = 7137 := ⟨rfl, rfl⟩

/-- Exodus 36:18 (Pym 34, 3052). -/
def v2_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Qof, .Resh, .Samekh, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Het, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Lamed, .He, .Yod, .Tav],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 34 ∧ verseTotal .Hebrew v2_251 = 3052 := ⟨rfl, rfl⟩

/-- Exodus 36:19 (Pym 44, 3237). -/
def v2_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Kaf, .Samekh, .He],
    [.Lamed, .Alef, .He, .Lamed],
    [.Ayin, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Resh, .Tav],
    [.Tav, .Het, .Shin, .Yod, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 44 ∧ verseTotal .Hebrew v2_252 = 3237 := ⟨rfl, rfl⟩

/-- Exodus 36:20 (Pym 29, 2575). -/
def v2_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 29 ∧ verseTotal .Hebrew v2_253 = 2575 := ⟨rfl, rfl⟩

/-- Exodus 36:21 (Pym 36, 2887). -/
def v2_254 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Tav],
    [.Alef, .Resh, .KafFinal],
    [.He, .Qof, .Resh, .Shin],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 36 ∧ verseTotal .Hebrew v2_254 = 2887 := ⟨rfl, rfl⟩

/-- Exodus 36:22 (Pym 44, 4943). -/
def v2_255 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Tav],
    [.Lamed, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Mem, .Shin, .Lamed, .Bet, .Tav],
    [.Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .Resh, .Shin, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 44 ∧ verseTotal .Hebrew v2_255 = 4943 := ⟨rfl, rfl⟩

/-- Exodus 36:23 (Pym 39, 4223). -/
def v2_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Tav, .Yod, .Mem, .Nun, .He]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 39 ∧ verseTotal .Hebrew v2_256 = 4223 := ⟨rfl, rfl⟩

/-- Exodus 36:24 (Pym 88, 9150). -/
def v2_257 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Tav, .Yod, .Vav],
    [.Vav, .Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Tav, .Yod, .Vav]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 88 ∧ verseTotal .Hebrew v2_257 = 9150 := ⟨rfl, rfl⟩

/-- Exodus 36:25 (Pym 36, 3788). -/
def v2_258 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 36 ∧ verseTotal .Hebrew v2_258 = 3788 := ⟨rfl, rfl⟩

/-- Exodus 36:26 (Pym 55, 4397). -/
def v2_259 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 55 ∧ verseTotal .Hebrew v2_259 = 4397 := ⟨rfl, rfl⟩

/-- Exodus 36:27 (Pym 26, 2776). -/
def v2_260 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Mem, .He],
    [.Ayin, .Shin, .He],
    [.Shin, .Shin, .He],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 26 ∧ verseTotal .Hebrew v2_260 = 2776 := ⟨rfl, rfl⟩

/-- Exodus 36:28 (Pym 30, 3218). -/
def v2_261 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Yod],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Mem, .Qof, .Tsadi, .Ayin, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod, .MemFinal]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 30 ∧ verseTotal .Hebrew v2_261 = 3218 := ⟨rfl, rfl⟩

/-- Exodus 36:29 (Pym 65, 4637). -/
def v2_262 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Vav, .Alef, .Mem, .MemFinal],
    [.Mem, .Lamed, .Mem, .Tet, .He],
    [.Vav, .Yod, .Het, .Dalet, .Vav],
    [.Yod, .He, .Yod, .Vav],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Het, .Tav],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.He, .Mem, .Qof, .Tsadi, .Ayin, .Tav]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 65 ∧ verseTotal .Hebrew v2_262 = 4637 := ⟨rfl, rfl⟩

/-- Exodus 36:30 (Pym 61, 4989). -/
def v2_263 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Mem, .Nun, .He],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 61 ∧ verseTotal .Hebrew v2_263 = 4989 := ⟨rfl, rfl⟩

/-- Exodus 36:31 (Pym 37, 3157). -/
def v2_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Resh, .Yod, .Het, .Yod],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Lamed, .Qof, .Resh, .Shin, .Yod],
    [.Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Alef, .Het, .Tav]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 37 ∧ verseTotal .Hebrew v2_264 = 3157 := ⟨rfl, rfl⟩

/-- Exodus 36:32 (Pym 58, 5068). -/
def v2_265 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Lamed, .Qof, .Resh, .Shin, .Yod],
    [.Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Lamed, .Qof, .Resh, .Shin, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Yod, .Resh, .Kaf, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .He]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 58 ∧ verseTotal .Hebrew v2_265 = 5068 := ⟨rfl, rfl⟩

/-- Exodus 36:33 (Pym 42, 3341). -/
def v2_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Het],
    [.He, .Tav, .Yod, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Resh, .Het],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Qof, .Tsadi, .He],
    [.Alef, .Lamed],
    [.He, .Qof, .Tsadi, .He]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 42 ∧ verseTotal .Hebrew v2_266 = 3341 := ⟨rfl, rfl⟩

/-- Exodus 36:34 (Pym 54, 4176). -/
def v2_267 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Tsadi, .Pe, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.Tet, .Bet, .Ayin, .Tav, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Zayin, .He, .Bet],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 54 ∧ verseTotal .Hebrew v2_267 = 4176 := ⟨rfl, rfl⟩

/-- Exodus 36:35 (Pym 55, 6845). -/
def v2_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Pe, .Resh, .Kaf, .Tav],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Kaf, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 55 ∧ verseTotal .Hebrew v2_268 = 6845 := ⟨rfl, rfl⟩

/-- Exodus 36:36 (Pym 55, 2293). -/
def v2_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Pe, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Vav, .Yod, .He, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 55 ∧ verseTotal .Hebrew v2_269 = 2293 := ⟨rfl, rfl⟩

/-- Exodus 36:37 (Pym 48, 5395). -/
def v2_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Samekh, .KafFinal],
    [.Lamed, .Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .MemFinal]
  ]
theorem v2_270_pair : verseCount .Hebrew v2_270 = 48 ∧ verseTotal .Hebrew v2_270 = 5395 := ⟨rfl, rfl⟩

/-- Exodus 36:38 (Pym 56, 3817). -/
def v2_271 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .Vav],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Vav, .Vav, .Yod, .He, .MemFinal],
    [.Vav, .Tsadi, .Pe, .He],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v2_271_pair : verseCount .Hebrew v2_271 = 56 ∧ verseTotal .Hebrew v2_271 = 3817 := ⟨rfl, rfl⟩

/-- Exodus 37:1 (Pym 59, 3651). -/
def v2_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Qof, .Mem, .Tav, .Vav]
  ]
theorem v2_272_pair : verseCount .Hebrew v2_272 = 59 ∧ verseTotal .Hebrew v2_272 = 3651 := ⟨rfl, rfl⟩

/-- Exodus 37:2 (Pym 37, 1750). -/
def v2_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Pe, .He, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Bet, .Yod, .Tav],
    [.Vav, .Mem, .Het, .Vav, .TsadiFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_273_pair : verseCount .Hebrew v2_273 = 37 ∧ verseTotal .Hebrew v2_273 = 1750 := ⟨rfl, rfl⟩

/-- Exodus 37:3 (Pym 67, 6160). -/
def v2_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin, .Vav],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin, .Vav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v2_274_pair : verseCount .Hebrew v2_274 = 67 ∧ verseTotal .Hebrew v2_274 = 6160 := ⟨rfl, rfl⟩

/-- Exodus 37:4 (Pym 24, 1572). -/
def v2_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Dalet, .Yod],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v2_275_pair : verseCount .Hebrew v2_275 = 24 ∧ verseTotal .Hebrew v2_275 = 1572 := ⟨rfl, rfl⟩

/-- Exodus 37:5 (Pym 36, 3298). -/
def v2_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .NunFinal]
  ]
theorem v2_276_pair : verseCount .Hebrew v2_276 = 36 ∧ verseTotal .Hebrew v2_276 = 3298 := ⟨rfl, rfl⟩

/-- Exodus 37:6 (Pym 40, 2532). -/
def v2_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Pe, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Alef, .Resh, .Kaf, .He],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Resh, .Het, .Bet, .He]
  ]
theorem v2_277_pair : verseCount .Hebrew v2_277 = 40 ∧ verseTotal .Hebrew v2_277 = 2532 := ⟨rfl, rfl⟩

/-- Exodus 37:7 (Pym 38, 3994). -/
def v2_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Mem, .Qof, .Shin, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav]
  ]
theorem v2_278_pair : verseCount .Hebrew v2_278 = 38 ∧ verseTotal .Hebrew v2_278 = 3994 := ⟨rfl, rfl⟩

/-- Exodus 37:8 (Pym 57, 3918). -/
def v2_279 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Het, .Dalet],
    [.Mem, .Qof, .Tsadi, .He],
    [.Mem, .Zayin, .He],
    [.Vav, .Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Het, .Dalet],
    [.Mem, .Qof, .Tsadi, .He],
    [.Mem, .Zayin, .He],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Vav, .Tav, .Vav]
  ]
theorem v2_279_pair : verseCount .Hebrew v2_279 = 57 ∧ verseTotal .Hebrew v2_279 = 3918 := ⟨rfl, rfl⟩

/-- Exodus 37:9 (Pym 78, 4173). -/
def v2_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Samekh, .Kaf, .Kaf, .Yod, .MemFinal],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.He, .Yod, .Vav],
    [.Pe, .Nun, .Yod],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_280_pair : verseCount .Hebrew v2_280 = 78 ∧ verseTotal .Hebrew v2_280 = 4173 := ⟨rfl, rfl⟩

/-- Exodus 37:10 (Pym 47, 3407). -/
def v2_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Qof, .Mem, .Tav, .Vav]
  ]
theorem v2_281_pair : verseCount .Hebrew v2_281 = 47 ∧ verseTotal .Hebrew v2_281 = 3407 := ⟨rfl, rfl⟩

/-- Exodus 37:11 (Pym 29, 1544). -/
def v2_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_282_pair : verseCount .Hebrew v2_282 = 29 ∧ verseTotal .Hebrew v2_282 = 1544 := ⟨rfl, rfl⟩

/-- Exodus 37:12 (Pym 38, 2716). -/
def v2_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Mem, .Samekh, .Gimel, .Resh, .Tav],
    [.Tet, .Pe, .Het],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Lamed, .Mem, .Samekh, .Gimel, .Resh, .Tav, .Vav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_283_pair : verseCount .Hebrew v2_283 = 38 ∧ verseTotal .Hebrew v2_283 = 2716 := ⟨rfl, rfl⟩

/-- Exodus 37:13 (Pym 51, 4275). -/
def v2_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.He, .Pe, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v2_284_pair : verseCount .Hebrew v2_284 = 51 ∧ verseTotal .Hebrew v2_284 = 4275 := ⟨rfl, rfl⟩

/-- Exodus 37:14 (Pym 38, 3818). -/
def v2_285 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Mem, .Tav],
    [.He, .Mem, .Samekh, .Gimel, .Resh, .Tav],
    [.He, .Yod, .Vav],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal]
  ]
theorem v2_285_pair : verseCount .Hebrew v2_285 = 38 ∧ verseTotal .Hebrew v2_285 = 3818 := ⟨rfl, rfl⟩

/-- Exodus 37:15 (Pym 39, 3543). -/
def v2_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal]
  ]
theorem v2_286_pair : verseCount .Hebrew v2_286 = 39 ∧ verseTotal .Hebrew v2_286 = 3543 := ⟨rfl, rfl⟩

/-- Exodus 37:16 (Pym 71, 7119). -/
def v2_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Alef, .Tav],
    [.Qof, .Ayin, .Resh, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Qof, .Yod, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Shin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Samekh, .KafFinal],
    [.Bet, .He, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v2_287_pair : verseCount .Hebrew v2_287 = 71 ∧ verseTotal .Hebrew v2_287 = 7119 := ⟨rfl, rfl⟩

/-- Exodus 37:17 (Pym 65, 4518). -/
def v2_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Qof, .Shin, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.Yod, .Resh, .Kaf, .He],
    [.Vav, .Qof, .Nun, .He],
    [.Gimel, .Bet, .Yod, .Ayin, .Yod, .He],
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .He],
    [.Vav, .Pe, .Resh, .Het, .Yod, .He],
    [.Mem, .Mem, .Nun, .He],
    [.He, .Yod, .Vav]
  ]
theorem v2_288_pair : verseCount .Hebrew v2_288 = 65 ∧ verseTotal .Hebrew v2_288 = 4518 := ⟨rfl, rfl⟩

/-- Exodus 37:18 (Pym 57, 3958). -/
def v2_289 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Shin, .He],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Dalet, .Yod, .He],
    [.Shin, .Lamed, .Shin, .He],
    [.Qof, .Nun, .Yod],
    [.Mem, .Nun, .Resh, .He],
    [.Mem, .Tsadi, .Dalet, .He],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Qof, .Nun, .Yod],
    [.Mem, .Nun, .Resh, .He],
    [.Mem, .Tsadi, .Dalet, .He],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v2_289_pair : verseCount .Hebrew v2_289 = 57 ∧ verseTotal .Hebrew v2_289 = 3958 := ⟨rfl, rfl⟩

/-- Exodus 37:19 (Pym 86, 6698). -/
def v2_290 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .He],
    [.Gimel, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Alef, .Het, .Dalet],
    [.Kaf, .Pe, .Tav, .Resh],
    [.Vav, .Pe, .Resh, .Het],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Gimel, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Pe, .Tav, .Resh],
    [.Vav, .Pe, .Resh, .Het],
    [.Kaf, .NunFinal],
    [.Lamed, .Shin, .Shin, .Tav],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Nun, .Resh, .He]
  ]
theorem v2_290_pair : verseCount .Hebrew v2_290 = 86 ∧ verseTotal .Hebrew v2_290 = 6698 := ⟨rfl, rfl⟩

/-- Exodus 37:20 (Pym 34, 2224). -/
def v2_291 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Nun, .Resh, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Gimel, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .He],
    [.Vav, .Pe, .Resh, .Het, .Yod, .He]
  ]
theorem v2_291_pair : verseCount .Hebrew v2_291 = 34 ∧ verseTotal .Hebrew v2_291 = 2224 := ⟨rfl, rfl⟩

/-- Exodus 37:21 (Pym 79, 8168). -/
def v2_292 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Tav, .Resh],
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Kaf, .Pe, .Tav, .Resh],
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Kaf, .Pe, .Tav, .Resh],
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Lamed, .Shin, .Shin, .Tav],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v2_292_pair : verseCount .Hebrew v2_292 = 79 ∧ verseTotal .Hebrew v2_292 = 8168 := ⟨rfl, rfl⟩

/-- Exodus 37:22 (Pym 36, 2650). -/
def v2_293 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Qof, .Nun, .Tav, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.He, .Yod, .Vav],
    [.Kaf, .Lamed, .He],
    [.Mem, .Qof, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v2_293_pair : verseCount .Hebrew v2_293 = 36 ∧ verseTotal .Hebrew v2_293 = 2650 := ⟨rfl, rfl⟩

/-- Exodus 37:23 (Pym 36, 3131). -/
def v2_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Mem, .Lamed, .Qof, .Het, .Yod, .He],
    [.Vav, .Mem, .Het, .Tav, .Tav, .Yod, .He],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v2_294_pair : verseCount .Hebrew v2_294 = 36 ∧ verseTotal .Hebrew v2_294 = 3131 := ⟨rfl, rfl⟩

/-- Exodus 37:24 (Pym 25, 1777). -/
def v2_295 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .He]
  ]
theorem v2_295_pair : verseCount .Hebrew v2_295 = 25 ∧ verseTotal .Hebrew v2_295 = 1777 := ⟨rfl, rfl⟩

/-- Exodus 37:25 (Pym 64, 4872). -/
def v2_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Resh, .Bet, .Vav, .Ayin],
    [.Vav, .Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Qof, .Mem, .Tav, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.He, .Yod, .Vav],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v2_296_pair : verseCount .Hebrew v2_296 = 64 ∧ verseTotal .Hebrew v2_296 = 4872 := ⟨rfl, rfl⟩

/-- Exodus 37:26 (Pym 56, 4337). -/
def v2_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Alef, .Tav],
    [.Gimel, .Gimel, .Vav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Yod, .Resh, .Tav, .Yod, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_297_pair : verseCount .Hebrew v2_297 = 56 ∧ verseTotal .Hebrew v2_297 = 4337 := ⟨rfl, rfl⟩

/-- Exodus 37:27 (Pym 64, 6452). -/
def v2_298 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Zayin, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Tsadi, .Lamed, .Ayin, .Tav, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Tsadi, .Dalet, .Yod, .Vav],
    [.Lamed, .Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v2_298_pair : verseCount .Hebrew v2_298 = 64 ∧ verseTotal .Hebrew v2_298 = 6452 := ⟨rfl, rfl⟩

/-- Exodus 37:28 (Pym 28, 2018). -/
def v2_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v2_299_pair : verseCount .Hebrew v2_299 = 28 ∧ verseTotal .Hebrew v2_299 = 2018 := ⟨rfl, rfl⟩

/-- Exodus 37:29 (Pym 40, 4153). -/
def v2_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .Het]
  ]
theorem v2_300_pair : verseCount .Hebrew v2_300 = 40 ∧ verseTotal .Hebrew v2_300 = 4153 := ⟨rfl, rfl⟩

/-- Exodus 38:1 (Pym 60, 5429). -/
def v2_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet, .Vav],
    [.Resh, .Bet, .Vav, .Ayin],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Mem, .Tav, .Vav]
  ]
theorem v2_301_pair : verseCount .Hebrew v2_301 = 60 ∧ verseTotal .Hebrew v2_301 = 5429 := ⟨rfl, rfl⟩

/-- Exodus 38:2 (Pym 45, 4345). -/
def v2_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Nun, .Tav, .Yod, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.He, .Yod, .Vav],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v2_302_pair : verseCount .Hebrew v2_302 = 45 ∧ verseTotal .Hebrew v2_302 = 4345 := ⟨rfl, rfl⟩

/-- Exodus 38:3 (Pym 69, 7131). -/
def v2_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.He, .Samekh, .Yod, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Lamed, .Gimel, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Het, .Tav, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Ayin, .Shin, .He],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v2_303_pair : verseCount .Hebrew v2_303 = 69 ∧ verseTotal .Hebrew v2_303 = 7131 := ⟨rfl, rfl⟩

/-- Exodus 38:4 (Pym 43, 4176). -/
def v2_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Mem, .Kaf, .Bet, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Shin, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Tav, .Het, .Tav],
    [.Kaf, .Resh, .Kaf, .Bet, .Vav],
    [.Mem, .Lamed, .Mem, .Tet, .He],
    [.Ayin, .Dalet],
    [.Het, .Tsadi, .Yod, .Vav]
  ]
theorem v2_304_pair : verseCount .Hebrew v2_304 = 43 ∧ verseTotal .Hebrew v2_304 = 4176 := ⟨rfl, rfl⟩

/-- Exodus 38:5 (Pym 41, 3429). -/
def v2_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Bet, .Alef, .Resh, .Bet, .Ayin],
    [.He, .Qof, .Tsadi, .Vav, .Tav],
    [.Lamed, .Mem, .Kaf, .Bet, .Resh],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_305_pair : verseCount .Hebrew v2_305 = 41 ∧ verseTotal .Hebrew v2_305 = 3429 := ⟨rfl, rfl⟩

/-- Exodus 38:6 (Pym 29, 2762). -/
def v2_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v2_306_pair : verseCount .Hebrew v2_306 = 29 ∧ verseTotal .Hebrew v2_306 = 2762 := ⟨rfl, rfl⟩

/-- Exodus 38:7 (Pym 50, 4181). -/
def v2_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .MemFinal],
    [.Nun, .Bet, .Vav, .Bet],
    [.Lamed, .Het, .Tav],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_307_pair : verseCount .Hebrew v2_307 = 50 ∧ verseTotal .Hebrew v2_307 = 4181 := ⟨rfl, rfl⟩

/-- Exodus 38:8 (Pym 52, 5412). -/
def v2_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Kaf, .Yod, .Vav, .Resh],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Nun, .Vav],
    [.Nun, .Het, .Shin, .Tav],
    [.Bet, .Mem, .Resh, .Alef, .Tav],
    [.He, .Tsadi, .Bet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_308_pair : verseCount .Hebrew v2_308 = 52 ∧ verseTotal .Hebrew v2_308 = 5412 := ⟨rfl, rfl⟩

/-- Exodus 38:9 (Pym 43, 3915). -/
def v2_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Qof, .Lamed, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Alef, .He],
    [.Bet, .Alef, .Mem, .He]
  ]
theorem v2_309_pair : verseCount .Hebrew v2_309 = 43 ∧ verseTotal .Hebrew v2_309 = 3915 := ⟨rfl, rfl⟩

/-- Exodus 38:10 (Pym 47, 3109). -/
def v2_310 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Vav, .Yod],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_310_pair : verseCount .Hebrew v2_310 = 47 ∧ verseTotal .Hebrew v2_310 = 3109 := ⟨rfl, rfl⟩

/-- Exodus 38:11 (Pym 64, 3952). -/
def v2_311 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Mem, .Alef, .He],
    [.Bet, .Alef, .Mem, .He],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Vav, .Yod],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_311_pair : verseCount .Hebrew v2_311 = 64 ∧ verseTotal .Hebrew v2_311 = 3952 := ⟨rfl, rfl⟩

/-- Exodus 38:12 (Pym 63, 3530). -/
def v2_312 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Vav, .Yod],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Shin, .Vav, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_312_pair : verseCount .Hebrew v2_312 = 63 ∧ verseTotal .Hebrew v2_312 = 3530 := ⟨rfl, rfl⟩

/-- Exodus 38:13 (Pym 22, 1370). -/
def v2_313 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_313_pair : verseCount .Hebrew v2_313 = 22 ∧ verseTotal .Hebrew v2_313 = 1370 := ⟨rfl, rfl⟩

/-- Exodus 38:14 (Pym 43, 3316). -/
def v2_314 : VerseOf .Hebrew := [
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .Tav, .PeFinal],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v2_314_pair : verseCount .Hebrew v2_314 = 43 ∧ verseTotal .Hebrew v2_314 = 3316 := ⟨rfl, rfl⟩

/-- Exodus 38:15 (Pym 61, 5088). -/
def v2_315 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .Tav, .PeFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Ayin, .Mem, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v2_315_pair : verseCount .Hebrew v2_315 = 61 ∧ verseTotal .Hebrew v2_315 = 5088 := ⟨rfl, rfl⟩

/-- Exodus 38:16 (Pym 20, 1784). -/
def v2_316 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Lamed, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh]
  ]
theorem v2_316_pair : verseCount .Hebrew v2_316 = 20 ∧ verseTotal .Hebrew v2_316 = 1784 := ⟨rfl, rfl⟩

/-- Exodus 38:17 (Pym 74, 3994). -/
def v2_317 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Vav, .Yod],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Shin, .Vav, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Tsadi, .Pe, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .MemFinal],
    [.Mem, .Het, .Shin, .Qof, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.He, .Het, .Tsadi, .Resh]
  ]
theorem v2_317_pair : verseCount .Hebrew v2_317 = 74 ∧ verseTotal .Hebrew v2_317 = 3994 := ⟨rfl, rfl⟩

/-- Exodus 38:18 (Pym 84, 8439). -/
def v2_318 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Samekh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .MemFinal],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Qof, .Vav, .Mem, .He],
    [.Bet, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Qof, .Lamed, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh]
  ]
theorem v2_318_pair : verseCount .Hebrew v2_318 = 84 ∧ verseTotal .Hebrew v2_318 = 8439 := ⟨rfl, rfl⟩

/-- Exodus 38:19 (Pym 57, 3209). -/
def v2_319 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Vav, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Tsadi, .Pe, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_319_pair : verseCount .Hebrew v2_319 = 57 ∧ verseTotal .Hebrew v2_319 = 3209 := ⟨rfl, rfl⟩

/-- Exodus 38:20 (Pym 26, 2481). -/
def v2_320 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Yod, .Tav, .Dalet, .Tav],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Lamed, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v2_320_pair : verseCount .Hebrew v2_320 = 26 ∧ verseTotal .Hebrew v2_320 = 2481 := ⟨rfl, rfl⟩

/-- Exodus 38:21 (Pym 61, 4382). -/
def v2_321 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v2_321_pair : verseCount .Hebrew v2_321 = 61 ∧ verseTotal .Hebrew v2_321 = 4382 := ⟨rfl, rfl⟩

/-- Exodus 38:22 (Pym 48, 3008). -/
def v2_322 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_322_pair : verseCount .Hebrew v2_322 = 48 ∧ verseTotal .Hebrew v2_322 = 3008 := ⟨rfl, rfl⟩

/-- Exodus 38:23 (Pym 62, 5002). -/
def v2_323 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Vav],
    [.Alef, .He, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Samekh, .Mem, .KafFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Dalet, .NunFinal],
    [.Het, .Resh, .Shin],
    [.Vav, .Het, .Shin, .Bet],
    [.Vav, .Resh, .Qof, .MemFinal],
    [.Bet, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Bet, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Bet, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Bet, .Shin, .Shin]
  ]
theorem v2_323_pair : verseCount .Hebrew v2_323 = 62 ∧ verseTotal .Hebrew v2_323 = 5002 := ⟨rfl, rfl⟩

/-- Exodus 38:24 (Pym 79, 6547). -/
def v2_324 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Zayin, .He, .Bet],
    [.He, .Ayin, .Shin, .Vav, .Yod],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Yod, .He, .Yod],
    [.Zayin, .He, .Bet],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Tav, .Shin, .Ayin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v2_324_pair : verseCount .Hebrew v2_324 = 79 ∧ verseTotal .Hebrew v2_324 = 6547 := ⟨rfl, rfl⟩

/-- Exodus 38:25 (Pym 53, 4131). -/
def v2_325 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Mem, .Alef, .Tav],
    [.Kaf, .Kaf, .Resh],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v2_325_pair : verseCount .Hebrew v2_325 = 53 ∧ verseTotal .Hebrew v2_325 = 4131 := ⟨rfl, rfl⟩

/-- Exodus 38:26 (Pym 91, 7996). -/
def v2_326 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Ayin],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav],
    [.Mem, .Het, .Tsadi, .Yod, .Tav],
    [.He, .Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Qof, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v2_326_pair : verseCount .Hebrew v2_326 = 91 ∧ verseTotal .Hebrew v2_326 = 7996 := ⟨rfl, rfl⟩

/-- Exodus 38:27 (Pym 63, 5136). -/
def v2_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Alef, .Tav],
    [.Kaf, .Kaf, .Resh],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Tsadi, .Qof, .Tav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Pe, .Resh, .Kaf, .Tav],
    [.Mem, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Alef, .Tav],
    [.He, .Kaf, .Kaf, .Resh],
    [.Kaf, .Kaf, .Resh],
    [.Lamed, .Alef, .Dalet, .NunFinal]
  ]
theorem v2_327_pair : verseCount .Hebrew v2_327 = 63 ∧ verseTotal .Hebrew v2_327 = 5136 := ⟨rfl, rfl⟩

/-- Exodus 38:28 (Pym 58, 4369). -/
def v2_328 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Vav, .Vav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .He],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Shin, .Qof],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_328_pair : verseCount .Hebrew v2_328 = 58 ∧ verseTotal .Hebrew v2_328 = 4369 := ⟨rfl, rfl⟩

/-- Exodus 38:29 (Pym 37, 3295). -/
def v2_329 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Shin, .Tav],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Vav, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Qof, .Lamed]
  ]
theorem v2_329_pair : verseCount .Hebrew v2_329 = 37 ∧ verseTotal .Hebrew v2_329 = 3295 := ⟨rfl, rfl⟩

/-- Exodus 38:30 (Pym 64, 5278). -/
def v2_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .He],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Bet, .Resh],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v2_330_pair : verseCount .Hebrew v2_330 = 64 ∧ verseTotal .Hebrew v2_330 = 5278 := ⟨rfl, rfl⟩

/-- Exodus 38:31 (Pym 60, 5528). -/
def v2_331 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Tav, .Dalet, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Tav, .Dalet, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_331_pair : verseCount .Hebrew v2_331 = 60 ∧ verseTotal .Hebrew v2_331 = 5528 := ⟨rfl, rfl⟩

/-- Exodus 39:1 (Pym 82, 8170). -/
def v2_332 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .He, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Shin, .Resh, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_332_pair : verseCount .Hebrew v2_332 = 82 ∧ verseTotal .Hebrew v2_332 = 8170 := ⟨rfl, rfl⟩

/-- Exodus 39:2 (Pym 39, 4466). -/
def v2_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Zayin, .He, .Bet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh]
  ]
theorem v2_333_pair : verseCount .Hebrew v2_333 = 39 ∧ verseTotal .Hebrew v2_333 = 4466 := ⟨rfl, rfl⟩

/-- Exodus 39:3 (Pym 78, 8047). -/
def v2_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Qof, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Pe, .Het, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Qof, .Tsadi, .TsadiFinal],
    [.Pe, .Tav, .Yod, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.He, .Shin, .Shin],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet]
  ]
theorem v2_334_pair : verseCount .Hebrew v2_334 = 78 ∧ verseTotal .Hebrew v2_334 = 8047 := ⟨rfl, rfl⟩

/-- Exodus 39:4 (Pym 27, 3200). -/
def v2_335 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Pe, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Vav],
    [.Het, .Bet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Vav, .Tav, .Vav],
    [.Het, .Bet, .Resh]
  ]
theorem v2_335_pair : verseCount .Hebrew v2_335 = 27 ∧ verseTotal .Hebrew v2_335 = 3200 := ⟨rfl, rfl⟩

/-- Exodus 39:5 (Pym 74, 6996). -/
def v2_336 : VerseOf .Hebrew := [
    [.Vav, .Het, .Shin, .Bet],
    [.Alef, .Pe, .Dalet, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Kaf, .Mem, .Ayin, .Shin, .He, .Vav],
    [.Zayin, .He, .Bet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_336_pair : verseCount .Hebrew v2_336 = 74 ∧ verseTotal .Hebrew v2_336 = 6996 := ⟨rfl, rfl⟩

/-- Exodus 39:6 (Pym 55, 5889). -/
def v2_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.He, .Shin, .He, .MemFinal],
    [.Mem, .Samekh, .Bet, .Tav],
    [.Mem, .Shin, .Bet, .Tsadi, .Tav],
    [.Zayin, .He, .Bet],
    [.Mem, .Pe, .Tav, .Het, .Tav],
    [.Pe, .Tav, .Vav, .Het, .Yod],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_337_pair : verseCount .Hebrew v2_337 = 55 ∧ verseTotal .Hebrew v2_337 = 5889 := ⟨rfl, rfl⟩

/-- Exodus 39:7 (Pym 51, 4260). -/
def v2_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .Pe, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Alef, .Bet, .Nun, .Yod],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_338_pair : verseCount .Hebrew v2_338 = 51 ∧ verseTotal .Hebrew v2_338 = 4260 := ⟨rfl, rfl⟩

/-- Exodus 39:8 (Pym 54, 5984). -/
def v2_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Pe, .Dalet],
    [.Zayin, .He, .Bet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh]
  ]
theorem v2_339_pair : verseCount .Hebrew v2_339 = 54 ∧ verseTotal .Hebrew v2_339 = 5984 := ⟨rfl, rfl⟩

/-- Exodus 39:9 (Pym 39, 3373). -/
def v2_340 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Vav, .Ayin],
    [.He, .Yod, .He],
    [.Kaf, .Pe, .Vav, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Zayin, .Resh, .Tav],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Zayin, .Resh, .Tav],
    [.Resh, .Het, .Bet, .Vav],
    [.Kaf, .Pe, .Vav, .Lamed]
  ]
theorem v2_340_pair : verseCount .Hebrew v2_340 = 39 ∧ verseTotal .Hebrew v2_340 = 3373 := ⟨rfl, rfl⟩

/-- Exodus 39:10 (Pym 43, 1961). -/
def v2_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Bet, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Tet, .Vav, .Resh, .Yod],
    [.Alef, .Bet, .NunFinal],
    [.Tet, .Vav, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Pe, .Tet, .Dalet, .He],
    [.Vav, .Bet, .Resh, .Qof, .Tav],
    [.He, .Tet, .Vav, .Resh],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v2_341_pair : verseCount .Hebrew v2_341 = 43 ∧ verseTotal .Hebrew v2_341 = 1961 := ⟨rfl, rfl⟩

/-- Exodus 39:11 (Pym 21, 1182). -/
def v2_342 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Vav, .Resh],
    [.He, .Shin, .Nun, .Yod],
    [.Nun, .Pe, .KafFinal],
    [.Samekh, .Pe, .Yod, .Resh],
    [.Vav, .Yod, .He, .Lamed, .MemFinal]
  ]
theorem v2_342_pair : verseCount .Hebrew v2_342 = 21 ∧ verseTotal .Hebrew v2_342 = 1182 := ⟨rfl, rfl⟩

/-- Exodus 39:12 (Pym 23, 1649). -/
def v2_343 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Vav, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Shin, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Vav, .Alef, .Het, .Lamed, .Mem, .He]
  ]
theorem v2_343_pair : verseCount .Hebrew v2_343 = 23 ∧ verseTotal .Hebrew v2_343 = 1649 := ⟨rfl, rfl⟩

/-- Exodus 39:13 (Pym 44, 4352). -/
def v2_344 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Vav, .Resh],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Shin, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .He],
    [.Mem, .Vav, .Samekh, .Bet, .Tav],
    [.Mem, .Shin, .Bet, .Tsadi, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Bet, .Mem, .Lamed, .Alef, .Tav, .MemFinal]
  ]
theorem v2_344_pair : verseCount .Hebrew v2_344 = 44 ∧ verseTotal .Hebrew v2_344 = 4352 := ⟨rfl, rfl⟩

/-- Exodus 39:14 (Pym 64, 6842). -/
def v2_345 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .He],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Tav, .MemFinal],
    [.Pe, .Tav, .Vav, .Het, .Yod],
    [.Het, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Bet, .Tet]
  ]
theorem v2_345_pair : verseCount .Hebrew v2_345 = 64 ∧ verseTotal .Hebrew v2_345 = 6842 := ⟨rfl, rfl⟩

/-- Exodus 39:15 (Pym 34, 3811). -/
def v2_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .Lamed],
    [.He, .Het, .Shin, .NunFinal],
    [.Shin, .Resh, .Shin, .Resh, .Tav],
    [.Gimel, .Bet, .Lamed, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Ayin, .Bet, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v2_346_pair : verseCount .Hebrew v2_346 = 34 ∧ verseTotal .Hebrew v2_346 = 3811 := ⟨rfl, rfl⟩

/-- Exodus 39:16 (Pym 55, 6647). -/
def v2_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Shin, .Tav, .Yod],
    [.Mem, .Shin, .Bet, .Tsadi, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Het, .Shin, .NunFinal]
  ]
theorem v2_347_pair : verseCount .Hebrew v2_347 = 55 ∧ verseTotal .Hebrew v2_347 = 6647 := ⟨rfl, rfl⟩

/-- Exodus 39:17 (Pym 37, 4433). -/
def v2_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Shin, .Tav, .Yod],
    [.He, .Ayin, .Bet, .Tav, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Het, .Shin, .NunFinal]
  ]
theorem v2_348_pair : verseCount .Hebrew v2_348 = 37 ∧ verseTotal .Hebrew v2_348 = 4433 := ⟨rfl, rfl⟩

/-- Exodus 39:18 (Pym 57, 7302). -/
def v2_349 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Ayin, .Bet, .Tav, .Tav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Mem, .Shin, .Bet, .Tsadi, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .Pe, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod, .Vav]
  ]
theorem v2_349_pair : verseCount .Hebrew v2_349 = 57 ∧ verseTotal .Hebrew v2_349 = 7302 := ⟨rfl, rfl⟩

/-- Exodus 39:19 (Pym 56, 5585). -/
def v2_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.He, .Alef, .Pe, .Dalet],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v2_350_pair : verseCount .Hebrew v2_350 = 56 ∧ verseTotal .Hebrew v2_350 = 5585 := ⟨rfl, rfl⟩

/-- Exodus 39:20 (Pym 68, 6095). -/
def v2_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Kaf, .Tav, .Pe, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Mem, .Lamed, .Mem, .Tet, .He],
    [.Mem, .Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Mem, .Het, .Bet, .Resh, .Tav, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Het, .Shin, .Bet],
    [.He, .Alef, .Pe, .Dalet]
  ]
theorem v2_351_pair : verseCount .Hebrew v2_351 = 68 ∧ verseTotal .Hebrew v2_351 = 6095 := ⟨rfl, rfl⟩

/-- Exodus 39:21 (Pym 84, 6571). -/
def v2_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Samekh, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Mem, .Tet, .Bet, .Ayin, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Tet, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Bet, .Pe, .Tav, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Lamed, .He, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Het, .Shin, .Bet],
    [.He, .Alef, .Pe, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Het],
    [.He, .Het, .Shin, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Pe, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_352_pair : verseCount .Hebrew v2_352 = 84 ∧ verseTotal .Hebrew v2_352 = 6571 := ⟨rfl, rfl⟩

/-- Exodus 39:22 (Pym 29, 2586). -/
def v2_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Yod, .Lamed],
    [.He, .Alef, .Pe, .Dalet],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Resh, .Gimel],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav]
  ]
theorem v2_353_pair : verseCount .Hebrew v2_353 = 29 ∧ verseTotal .Hebrew v2_353 = 2586 := ⟨rfl, rfl⟩

/-- Exodus 39:23 (Pym 37, 2400). -/
def v2_354 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Yod],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Bet, .Tav, .Vav, .Kaf, .Vav],
    [.Kaf, .Pe, .Yod],
    [.Tav, .Het, .Resh, .Alef],
    [.Shin, .Pe, .He],
    [.Lamed, .Pe, .Yod, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Ayin]
  ]
theorem v2_354_pair : verseCount .Hebrew v2_354 = 37 ∧ verseTotal .Hebrew v2_354 = 2400 := ⟨rfl, rfl⟩

/-- Exodus 39:24 (Pym 44, 4268). -/
def v2_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Lamed, .Yod],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Resh, .Mem, .Vav, .Nun, .Yod],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Mem, .Shin, .Zayin, .Resh]
  ]
theorem v2_355_pair : verseCount .Hebrew v2_355 = 44 ∧ verseTotal .Hebrew v2_355 = 4268 := ⟨rfl, rfl⟩

/-- Exodus 39:25 (Pym 66, 4265). -/
def v2_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Pe, .Ayin, .Mem, .Nun, .Yod],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Ayin, .Mem, .Nun, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Lamed, .Yod],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Resh, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v2_356_pair : verseCount .Hebrew v2_356 = 66 ∧ verseTotal .Hebrew v2_356 = 4265 := ⟨rfl, rfl⟩

/-- Exodus 39:26 (Pym 51, 4071). -/
def v2_357 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Mem, .NunFinal],
    [.Vav, .Resh, .Mem, .NunFinal],
    [.Pe, .Ayin, .Mem, .NunFinal],
    [.Vav, .Resh, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Lamed, .Yod],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_357_pair : verseCount .Hebrew v2_357 = 51 ∧ verseTotal .Hebrew v2_357 = 4071 := ⟨rfl, rfl⟩

/-- Exodus 39:27 (Pym 32, 3277). -/
def v2_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Tav, .Nun, .Tav],
    [.Shin, .Shin],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Resh, .Gimel],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav]
  ]
theorem v2_358_pair : verseCount .Hebrew v2_358 = 32 ∧ verseTotal .Hebrew v2_358 = 3277 := ⟨rfl, rfl⟩

/-- Exodus 39:28 (Pym 43, 5235). -/
def v2_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Shin, .Shin],
    [.Vav, .Alef, .Tav],
    [.Pe, .Alef, .Resh, .Yod],
    [.He, .Mem, .Gimel, .Bet, .Ayin, .Tav],
    [.Shin, .Shin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Nun, .Samekh, .Yod],
    [.He, .Bet, .Dalet],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh]
  ]
theorem v2_359_pair : verseCount .Hebrew v2_359 = 43 ∧ verseTotal .Hebrew v2_359 = 5235 := ⟨rfl, rfl⟩

/-- Exodus 39:29 (Pym 57, 6198). -/
def v2_360 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Bet, .Nun, .Tet],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Vav, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_360_pair : verseCount .Hebrew v2_360 = 57 ∧ verseTotal .Hebrew v2_360 = 6198 := ⟨rfl, rfl⟩

/-- Exodus 39:30 (Pym 55, 4323). -/
def v2_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Yod, .TsadiFinal],
    [.Nun, .Zayin, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Yod, .Kaf, .Tav, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Kaf, .Tav, .Bet],
    [.Pe, .Tav, .Vav, .Het, .Yod],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_361_pair : verseCount .Hebrew v2_361 = 55 ∧ verseTotal .Hebrew v2_361 = 4323 := ⟨rfl, rfl⟩

/-- Exodus 39:31 (Pym 50, 5162). -/
def v2_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Pe, .Tav, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Lamed, .Tav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_362_pair : verseCount .Hebrew v2_362 = 50 ∧ verseTotal .Hebrew v2_362 = 5162 := ⟨rfl, rfl⟩

/-- Exodus 39:32 (Pym 57, 4433). -/
def v2_363 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_363_pair : verseCount .Hebrew v2_363 = 57 ∧ verseTotal .Hebrew v2_363 = 4433 := ⟨rfl, rfl⟩

/-- Exodus 39:33 (Pym 60, 3623). -/
def v2_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Qof, .Resh, .Samekh, .Yod, .Vav],
    [.Qof, .Resh, .Shin, .Yod, .Vav],
    [.Bet, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Ayin, .Mem, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v2_364_pair : verseCount .Hebrew v2_364 = 60 ∧ verseTotal .Hebrew v2_364 = 3623 := ⟨rfl, rfl⟩

/-- Exodus 39:34 (Pym 50, 4631). -/
def v2_365 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Vav, .Resh, .Tav],
    [.He, .Alef, .Yod, .Lamed, .MemFinal],
    [.He, .Mem, .Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Resh, .Tav],
    [.He, .Tav, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Kaf, .Tav],
    [.He, .Mem, .Samekh, .KafFinal]
  ]
theorem v2_365_pair : verseCount .Hebrew v2_365 = 50 ∧ verseTotal .Hebrew v2_365 = 4631 := ⟨rfl, rfl⟩

/-- Exodus 39:35 (Pym 24, 2672). -/
def v2_366 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Resh, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav]
  ]
theorem v2_366_pair : verseCount .Hebrew v2_366 = 24 ∧ verseTotal .Hebrew v2_366 = 2672 := ⟨rfl, rfl⟩

/-- Exodus 39:36 (Pym 26, 1981). -/
def v2_367 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.He, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v2_367_pair : verseCount .Hebrew v2_367 = 26 ∧ verseTotal .Hebrew v2_367 = 1981 := ⟨rfl, rfl⟩

/-- Exodus 39:37 (Pym 48, 4552). -/
def v2_368 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.He, .Tet, .He, .Resh, .He],
    [.Alef, .Tav],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Nun, .Resh, .Tav],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Alef, .Vav, .Resh]
  ]
theorem v2_368_pair : verseCount .Hebrew v2_368 = 48 ∧ verseTotal .Hebrew v2_368 = 4552 := ⟨rfl, rfl⟩

/-- Exodus 39:38 (Pym 47, 3965). -/
def v2_369 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v2_369_pair : verseCount .Hebrew v2_369 = 47 ∧ verseTotal .Hebrew v2_369 = 3965 := ⟨rfl, rfl⟩

/-- Exodus 39:39 (Pym 55, 5255). -/
def v2_370 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Bet, .Resh],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Nun, .Vav]
  ]
theorem v2_370_pair : verseCount .Hebrew v2_370 = 55 ∧ verseTotal .Hebrew v2_370 = 5255 := ⟨rfl, rfl⟩

/-- Exodus 39:40 (Pym 80, 6852). -/
def v2_371 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Qof, .Lamed, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Samekh, .KafFinal],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.Mem, .Yod, .Tav, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Dalet, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_371_pair : verseCount .Hebrew v2_371 = 80 ∧ verseTotal .Hebrew v2_371 = 6852 := ⟨rfl, rfl⟩

/-- Exodus 39:41 (Pym 52, 4059). -/
def v2_372 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Shin, .Resh, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v2_372_pair : verseCount .Hebrew v2_372 = 52 ∧ verseTotal .Hebrew v2_372 = 4059 := ⟨rfl, rfl⟩

/-- Exodus 39:42 (Pym 40, 3030). -/
def v2_373 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Bet, .Dalet, .He]
  ]
theorem v2_373_pair : verseCount .Hebrew v2_373 = 40 ∧ verseTotal .Hebrew v2_373 = 3030 := ⟨rfl, rfl⟩

/-- Exodus 39:43 (Pym 54, 4080). -/
def v2_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .He]
  ]
theorem v2_374_pair : verseCount .Hebrew v2_374 = 54 ∧ verseTotal .Hebrew v2_374 = 4080 := ⟨rfl, rfl⟩

/-- Exodus 40:1 (Pym 18, 895). -/
def v2_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_375_pair : verseCount .Hebrew v2_375 = 18 ∧ verseTotal .Hebrew v2_375 = 895 := ⟨rfl, rfl⟩

/-- Exodus 40:2 (Pym 39, 2811). -/
def v2_376 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Tav, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_376_pair : verseCount .Hebrew v2_376 = 39 ∧ verseTotal .Hebrew v2_376 = 2811 := ⟨rfl, rfl⟩

/-- Exodus 40:3 (Pym 34, 4177). -/
def v2_377 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .Samekh, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Resh, .Kaf, .Tav]
  ]
theorem v2_377_pair : verseCount .Hebrew v2_377 = 34 ∧ verseTotal .Hebrew v2_377 = 4177 := ⟨rfl, rfl⟩

/-- Exodus 40:4 (Pym 48, 5303). -/
def v2_378 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Ayin, .Resh, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Kaf, .Vav],
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav],
    [.Alef, .Tav],
    [.Nun, .Resh, .Tav, .Yod, .He]
  ]
theorem v2_378_pair : verseCount .Hebrew v2_378 = 48 ∧ verseTotal .Hebrew v2_378 = 5303 := ⟨rfl, rfl⟩

/-- Exodus 40:5 (Pym 50, 5183). -/
def v2_379 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Zayin, .He, .Bet],
    [.Lamed, .Qof, .Tet, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.He, .Pe, .Tav, .Het],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v2_379_pair : verseCount .Hebrew v2_379 = 50 ∧ verseTotal .Hebrew v2_379 = 5183 := ⟨rfl, rfl⟩

/-- Exodus 40:6 (Pym 33, 2653). -/
def v2_380 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Tav, .Het],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_380_pair : verseCount .Hebrew v2_380 = 33 ∧ verseTotal .Hebrew v2_380 = 2653 := ⟨rfl, rfl⟩

/-- Exodus 40:7 (Pym 38, 3126). -/
def v2_381 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Nun, .Tav, .Tav],
    [.Shin, .MemFinal],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_381_pair : verseCount .Hebrew v2_381 = 38 ∧ verseTotal .Hebrew v2_381 = 3126 := ⟨rfl, rfl⟩

/-- Exodus 40:8 (Pym 30, 3774). -/
def v2_382 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh]
  ]
theorem v2_382_pair : verseCount .Hebrew v2_382 = 30 ∧ verseTotal .Hebrew v2_382 = 3774 := ⟨rfl, rfl⟩

/-- Exodus 40:9 (Pym 61, 6399). -/
def v2_383 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin]
  ]
theorem v2_383_pair : verseCount .Hebrew v2_383 = 61 ∧ verseTotal .Hebrew v2_383 = 6399 := ⟨rfl, rfl⟩

/-- Exodus 40:10 (Pym 53, 4064). -/
def v2_384 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .He, .Yod, .He],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_384_pair : verseCount .Hebrew v2_384 = 53 ∧ verseTotal .Hebrew v2_384 = 4064 := ⟨rfl, rfl⟩

/-- Exodus 40:11 (Pym 25, 3090). -/
def v2_385 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Nun, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_385_pair : verseCount .Hebrew v2_385 = 25 ∧ verseTotal .Hebrew v2_385 = 3090 := ⟨rfl, rfl⟩

/-- Exodus 40:12 (Pym 43, 3757). -/
def v2_386 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Resh, .Het, .Tsadi, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v2_386_pair : verseCount .Hebrew v2_386 = 43 ∧ verseTotal .Hebrew v2_386 = 3757 := ⟨rfl, rfl⟩

/-- Exodus 40:13 (Pym 44, 4728). -/
def v2_387 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Bet, .Shin, .Tav],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Tav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v2_387_pair : verseCount .Hebrew v2_387 = 44 ∧ verseTotal .Hebrew v2_387 = 4728 := ⟨rfl, rfl⟩

/-- Exodus 40:14 (Pym 25, 3241). -/
def v2_388 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Vav, .He, .Lamed, .Bet, .Shin, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Tav, .Nun, .Tav]
  ]
theorem v2_388_pair : verseCount .Hebrew v2_388 = 25 ∧ verseTotal .Hebrew v2_388 = 3241 := ⟨rfl, rfl⟩

/-- Exodus 40:15 (Pym 61, 6109). -/
def v2_389 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .He, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .He, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Het, .Tav, .MemFinal],
    [.Lamed, .Kaf, .He, .Nun, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal]
  ]
theorem v2_389_pair : verseCount .Hebrew v2_389 = 61 ∧ verseTotal .Hebrew v2_389 = 6109 := ⟨rfl, rfl⟩

/-- Exodus 40:16 (Pym 28, 2281). -/
def v2_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v2_390_pair : verseCount .Hebrew v2_390 = 28 ∧ verseTotal .Hebrew v2_390 = 2281 := ⟨rfl, rfl⟩

/-- Exodus 40:17 (Pym 40, 2952). -/
def v2_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Vav, .Qof, .MemFinal],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v2_391_pair : verseCount .Hebrew v2_391 = 40 ∧ verseTotal .Hebrew v2_391 = 2952 := ⟨rfl, rfl⟩

/-- Exodus 40:18 (Pym 60, 5424). -/
def v2_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .Vav]
  ]
theorem v2_392_pair : verseCount .Hebrew v2_392 = 60 ∧ verseTotal .Hebrew v2_392 = 5424 := ⟨rfl, rfl⟩

/-- Exodus 40:19 (Pym 58, 4201). -/
def v2_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Samekh, .He],
    [.He, .Alef, .He, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_393_pair : verseCount .Hebrew v2_393 = 58 ∧ verseTotal .Hebrew v2_393 = 4201 := ⟨rfl, rfl⟩

/-- Exodus 40:20 (Pym 60, 5074). -/
def v2_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Dalet, .Tav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v2_394_pair : verseCount .Hebrew v2_394 = 60 ∧ verseTotal .Hebrew v2_394 = 5074 := ⟨rfl, rfl⟩

/-- Exodus 40:21 (Pym 62, 5036). -/
def v2_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Resh, .Kaf, .Tav],
    [.He, .Mem, .Samekh, .KafFinal],
    [.Vav, .Yod, .Samekh, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_395_pair : verseCount .Hebrew v2_395 = 62 ∧ verseTotal .Hebrew v2_395 = 5036 := ⟨rfl, rfl⟩

/-- Exodus 40:22 (Pym 42, 3262). -/
def v2_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Tsadi, .Pe, .Nun, .He],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav]
  ]
theorem v2_396_pair : verseCount .Hebrew v2_396 = 42 ∧ verseTotal .Hebrew v2_396 = 3262 := ⟨rfl, rfl⟩

/-- Exodus 40:23 (Pym 39, 2380). -/
def v2_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Resh, .KafFinal],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_397_pair : verseCount .Hebrew v2_397 = 39 ∧ verseTotal .Hebrew v2_397 = 2380 := ⟨rfl, rfl⟩

/-- Exodus 40:24 (Pym 41, 2491). -/
def v2_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Nun, .Kaf, .Het],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Nun, .Gimel, .Bet, .He]
  ]
theorem v2_398_pair : verseCount .Hebrew v2_398 = 41 ∧ verseTotal .Hebrew v2_398 = 2491 := ⟨rfl, rfl⟩

/-- Exodus 40:25 (Pym 32, 2361). -/
def v2_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Nun, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_399_pair : verseCount .Hebrew v2_399 = 32 ∧ verseTotal .Hebrew v2_399 = 2361 := ⟨rfl, rfl⟩
