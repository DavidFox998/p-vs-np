/-!
# The Tapestry — Tanakh 21-Nah, part 1 of 1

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


/-- Nahum 1:1 (Pym 25, 1423). -/
def v0_0 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Samekh, .Pe, .Resh],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Nun, .Het, .Vav, .MemFinal],
    [.He, .Alef, .Lamed, .Qof, .Shin, .Yod]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 25 ∧ verseTotal .Hebrew v0_0 = 1423 := ⟨rfl, rfl⟩

/-- Nahum 1:2 (Pym 54, 1681). -/
def v0_1 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Qof, .Nun, .Vav, .Alef],
    [.Vav, .Nun, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.Het, .Mem, .He],
    [.Nun, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tsadi, .Resh, .Yod, .Vav],
    [.Vav, .Nun, .Vav, .Tet, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 54 ∧ verseTotal .Hebrew v0_1 = 1681 := ⟨rfl, rfl⟩

/-- Nahum 1:3 (Pym 59, 2332). -/
def v0_2 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Het],
    [.Vav, .Nun, .Qof, .He],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Samekh, .Vav, .Pe, .He],
    [.Vav, .Bet, .Shin, .Ayin, .Resh, .He],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Ayin, .Nun, .NunFinal],
    [.Alef, .Bet, .Qof],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 59 ∧ verseTotal .Hebrew v0_2 = 2332 := ⟨rfl, rfl⟩

/-- Nahum 1:4 (Pym 52, 2889). -/
def v0_3 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Ayin, .Resh],
    [.Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Shin, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .He, .Resh, .Vav, .Tav],
    [.He, .Het, .Resh, .Yod, .Bet],
    [.Alef, .Mem, .Lamed, .Lamed],
    [.Bet, .Shin, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Pe, .Resh, .Het],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .Mem, .Lamed, .Lamed]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 52 ∧ verseTotal .Hebrew v0_3 = 2889 := ⟨rfl, rfl⟩

/-- Nahum 1:5 (Pym 51, 3928). -/
def v0_4 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .MemFinal],
    [.Resh, .Ayin, .Shin, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.He, .Tav, .Mem, .Gimel, .Gimel, .Vav],
    [.Vav, .Tav, .Shin, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 51 ∧ verseTotal .Hebrew v0_4 = 3928 := ⟨rfl, rfl⟩

/-- Nahum 1:6 (Pym 55, 3321). -/
def v0_5 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod],
    [.Zayin, .Ayin, .Mem, .Vav],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Mem, .Vav, .Dalet],
    [.Vav, .Mem, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Bet, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Het, .Mem, .Tav, .Vav],
    [.Nun, .Tav, .Kaf, .He],
    [.Kaf, .Alef, .Shin],
    [.Vav, .He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .Tsadi, .Vav],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 55 ∧ verseTotal .Hebrew v0_5 = 3321 := ⟨rfl, rfl⟩

/-- Nahum 1:7 (Pym 28, 725). -/
def v0_6 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Ayin, .Vav, .Zayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Het, .Samekh, .Yod],
    [.Bet, .Vav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 28 ∧ verseTotal .Hebrew v0_6 = 725 := ⟨rfl, rfl⟩

/-- Nahum 1:8 (Pym 33, 1957). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Tet, .PeFinal],
    [.Ayin, .Bet, .Resh],
    [.Kaf, .Lamed, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Qof, .Vav, .Mem, .He],
    [.Vav, .Alef, .Yod, .Bet, .Yod, .Vav],
    [.Yod, .Resh, .Dalet, .PeFinal],
    [.Het, .Shin, .KafFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 33 ∧ verseTotal .Hebrew v0_7 = 1957 := ⟨rfl, rfl⟩

/-- Nahum 1:9 (Pym 37, 2422). -/
def v0_8 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Tsadi, .Resh, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 37 ∧ verseTotal .Hebrew v0_8 = 2422 := ⟨rfl, rfl⟩

/-- Nahum 1:10 (Pym 39, 1664). -/
def v0_9 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Dalet],
    [.Samekh, .Yod, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Kaf, .Yod, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Bet, .Alef, .MemFinal],
    [.Samekh, .Bet, .Vav, .Alef, .Yod, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Kaf, .Qof, .Shin],
    [.Yod, .Bet, .Shin],
    [.Mem, .Lamed, .Alef]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 39 ∧ verseTotal .Hebrew v0_9 = 1664 := ⟨rfl, rfl⟩

/-- Nahum 1:11 (Pym 26, 1224). -/
def v0_10 : VerseOf .Hebrew := [
    [.Mem, .Mem, .KafFinal],
    [.Yod, .Tsadi, .Alef],
    [.Het, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Ayin, .He],
    [.Yod, .Ayin, .TsadiFinal],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 26 ∧ verseTotal .Hebrew v0_10 = 1224 := ⟨rfl, rfl⟩

/-- Nahum 1:12 (Pym 48, 2299). -/
def v0_11 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .NunFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Kaf, .NunFinal],
    [.Nun, .Gimel, .Zayin, .Vav],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Vav, .Ayin, .Nun, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Nun, .KafFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 48 ∧ verseTotal .Hebrew v0_11 = 2299 := ⟨rfl, rfl⟩

/-- Nahum 1:13 (Pym 29, 2507). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Shin, .Bet, .Resh],
    [.Mem, .Tet, .He, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Mem, .Vav, .Samekh, .Resh, .Tav, .Yod, .KafFinal],
    [.Alef, .Nun, .Tav, .Qof]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 29 ∧ verseTotal .Hebrew v0_12 = 2507 := ⟨rfl, rfl⟩

/-- Nahum 1:14 (Pym 61, 3750). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Resh, .Ayin],
    [.Mem, .Shin, .Mem, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Kaf, .Resh, .Yod, .Tav],
    [.Pe, .Samekh, .Lamed],
    [.Vav, .Mem, .Samekh, .Kaf, .He],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Qof, .Bet, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.Qof, .Lamed, .Vav, .Tav]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 61 ∧ verseTotal .Hebrew v0_13 = 3750 := ⟨rfl, rfl⟩

/-- Nahum 2:1 (Pym 79, 4301). -/
def v0_14 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Mem, .Bet, .Shin, .Resh],
    [.Mem, .Shin, .Mem, .Yod, .Ayin],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Het, .Gimel, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Het, .Gimel, .Yod, .KafFinal],
    [.Shin, .Lamed, .Mem, .Yod],
    [.Nun, .Dalet, .Resh, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Bet, .Vav, .Resh],
    [.Bet, .KafFinal],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Nun, .Kaf, .Resh, .Tav]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 79 ∧ verseTotal .Hebrew v0_14 = 4301 := ⟨rfl, rfl⟩

/-- Nahum 2:2 (Pym 43, 2524). -/
def v0_15 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Mem, .Pe, .Yod, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Nun, .Tsadi, .Vav, .Resh],
    [.Mem, .Tsadi, .Resh, .He],
    [.Tsadi, .Pe, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Het, .Zayin, .Qof],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Alef, .Mem, .TsadiFinal],
    [.Kaf, .Het],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 43 ∧ verseTotal .Hebrew v0_15 = 2524 := ⟨rfl, rfl⟩

/-- Nahum 2:3 (Pym 51, 3174). -/
def v0_16 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Qof, .Qof, .Vav, .MemFinal],
    [.Bet, .Qof, .Qof, .Yod, .MemFinal],
    [.Vav, .Zayin, .Mem, .Resh, .Yod, .He, .MemFinal],
    [.Shin, .Het, .Tav, .Vav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 51 ∧ verseTotal .Hebrew v0_16 = 3174 := ⟨rfl, rfl⟩

/-- Nahum 2:4 (Pym 59, 3476). -/
def v0_17 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .NunFinal],
    [.Gimel, .Bet, .Resh, .Yod, .He, .Vav],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Mem, .Tav, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Pe, .Lamed, .Dalet, .Vav, .Tav],
    [.He, .Resh, .Kaf, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Vav, .He, .Bet, .Resh, .Shin, .Yod, .MemFinal],
    [.He, .Resh, .Ayin, .Lamed, .Vav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 59 ∧ verseTotal .Hebrew v0_17 = 3476 := ⟨rfl, rfl⟩

/-- Nahum 2:5 (Pym 55, 4374). -/
def v0_18 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Yod, .Tav, .He, .Vav, .Lamed, .Lamed, .Vav],
    [.He, .Resh, .Kaf, .Bet],
    [.Yod, .Shin, .Tav, .Qof, .Shin, .Qof, .Vav, .NunFinal],
    [.Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Mem, .Resh, .Alef, .Yod, .He, .NunFinal],
    [.Kaf, .Lamed, .Pe, .Yod, .Dalet, .MemFinal],
    [.Kaf, .Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Yod, .Resh, .Vav, .Tsadi, .Tsadi, .Vav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 55 ∧ verseTotal .Hebrew v0_18 = 4374 := ⟨rfl, rfl⟩

/-- Nahum 2:6 (Pym 40, 2243). -/
def v0_19 : VerseOf .Hebrew := [
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Alef, .Dalet, .Yod, .Resh, .Yod, .Vav],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .He, .Lamed, .Kaf, .Vav, .Tav, .MemFinal],
    [.Yod, .Mem, .He, .Resh, .Vav],
    [.Het, .Vav, .Mem, .Tav, .He],
    [.Vav, .He, .Kaf, .NunFinal],
    [.He, .Samekh, .Kaf, .KafFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 40 ∧ verseTotal .Hebrew v0_19 = 2243 := ⟨rfl, rfl⟩

/-- Nahum 2:7 (Pym 25, 1965). -/
def v0_20 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Resh, .Yod],
    [.He, .Nun, .He, .Resh, .Vav, .Tav],
    [.Nun, .Pe, .Tav, .Het, .Vav],
    [.Vav, .He, .He, .Yod, .Kaf, .Lamed],
    [.Nun, .Mem, .Vav, .Gimel]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 25 ∧ verseTotal .Hebrew v0_20 = 1965 := ⟨rfl, rfl⟩

/-- Nahum 2:8 (Pym 47, 3483). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Bet],
    [.Gimel, .Lamed, .Tav, .He],
    [.He, .Ayin, .Lamed, .Tav, .He],
    [.Vav, .Alef, .Mem, .He, .Tav, .Yod, .He],
    [.Mem, .Nun, .He, .Gimel, .Vav, .Tav],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Tav, .Pe, .Pe, .Tav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Bet, .He, .NunFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 47 ∧ verseTotal .Hebrew v0_21 = 3483 := ⟨rfl, rfl⟩

/-- Nahum 2:9 (Pym 45, 1673). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Yod, .Nun, .Vav, .He],
    [.Kaf, .Bet, .Resh, .Kaf, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Yod, .Mem, .Yod],
    [.He, .Yod, .Alef],
    [.Vav, .He, .Mem, .He],
    [.Nun, .Samekh, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Pe, .Nun, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 45 ∧ verseTotal .Hebrew v0_22 = 1673 := ⟨rfl, rfl⟩

/-- Nahum 2:10 (Pym 38, 1210). -/
def v0_23 : VerseOf .Hebrew := [
    [.Bet, .Zayin, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Zayin, .Vav],
    [.Zayin, .He, .Bet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Tsadi, .He],
    [.Lamed, .Tav, .Kaf, .Vav, .Nun, .He],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Dalet, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 38 ∧ verseTotal .Hebrew v0_23 = 1210 := ⟨rfl, rfl⟩

/-- Nahum 2:11 (Pym 60, 2701). -/
def v0_24 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Qof, .He],
    [.Vav, .Mem, .Bet, .Vav, .Qof, .He],
    [.Vav, .Mem, .Bet, .Lamed, .Qof, .He],
    [.Vav, .Lamed, .Bet],
    [.Nun, .Mem, .Samekh],
    [.Vav, .Pe, .Qof],
    [.Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Vav, .Het, .Lamed, .Het, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Qof, .Bet, .Tsadi, .Vav],
    [.Pe, .Alef, .Resh, .Vav, .Resh]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 60 ∧ verseTotal .Hebrew v0_24 = 2701 := ⟨rfl, rfl⟩

/-- Nahum 2:12 (Pym 58, 3421). -/
def v0_25 : VerseOf .Hebrew := [
    [.Alef, .Yod, .He],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Mem, .Resh, .Ayin, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Resh, .Yod, .He],
    [.Lamed, .Bet, .Yod, .Alef],
    [.Shin, .MemFinal],
    [.Gimel, .Vav, .Resh],
    [.Alef, .Resh, .Yod, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 58 ∧ verseTotal .Hebrew v0_25 = 3421 := ⟨rfl, rfl⟩

/-- Nahum 2:13 (Pym 51, 3305). -/
def v0_26 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Yod, .He],
    [.Tet, .Resh, .PeFinal],
    [.Bet, .Dalet, .Yod],
    [.Gimel, .Resh, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Het, .Nun, .Qof],
    [.Lamed, .Lamed, .Bet, .Alef, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Tet, .Resh, .PeFinal],
    [.Het, .Resh, .Yod, .Vav],
    [.Vav, .Mem, .Ayin, .Nun, .Tav, .Yod, .Vav],
    [.Tet, .Resh, .Pe, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 51 ∧ verseTotal .Hebrew v0_26 = 3305 := ⟨rfl, rfl⟩

/-- Nahum 2:14 (Pym 82, 5211). -/
def v0_27 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .He, .Bet, .Ayin, .Resh, .Tav, .Yod],
    [.Bet, .Ayin, .Shin, .NunFinal],
    [.Resh, .Kaf, .Bet, .He],
    [.Vav, .Kaf, .Pe, .Yod, .Resh, .Yod, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Het, .Resh, .Bet],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tet, .Resh, .Pe, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Vav, .Dalet],
    [.Qof, .Vav, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Kaf, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 82 ∧ verseTotal .Hebrew v0_27 = 5211 := ⟨rfl, rfl⟩

/-- Nahum 3:1 (Pym 32, 1914). -/
def v0_28 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Kaf, .Het, .Shin],
    [.Pe, .Resh, .Qof],
    [.Mem, .Lamed, .Alef, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Shin],
    [.Tet, .Resh, .PeFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 32 ∧ verseTotal .Hebrew v0_28 = 1914 := ⟨rfl, rfl⟩

/-- Nahum 3:2 (Pym 35, 2263). -/
def v0_29 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Tet],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Resh, .Ayin, .Shin],
    [.Alef, .Vav, .Pe, .NunFinal],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Dalet, .He, .Resh],
    [.Vav, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Mem, .Resh, .Qof, .Dalet, .He]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 35 ∧ verseTotal .Hebrew v0_29 = 2263 := ⟨rfl, rfl⟩

/-- Nahum 3:3 (Pym 58, 3488). -/
def v0_30 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Shin],
    [.Mem, .Ayin, .Lamed, .He],
    [.Vav, .Lamed, .He, .Bet],
    [.Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Qof],
    [.Het, .Nun, .Yod, .Tav],
    [.Vav, .Resh, .Bet],
    [.Het, .Lamed, .Lamed],
    [.Vav, .Kaf, .Bet, .Dalet],
    [.Pe, .Gimel, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Tsadi, .He],
    [.Lamed, .Gimel, .Vav, .Yod, .He],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .Tav, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 58 ∧ verseTotal .Hebrew v0_30 = 3488 := ⟨rfl, rfl⟩

/-- Nahum 3:4 (Pym 56, 3971). -/
def v0_31 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Bet],
    [.Zayin, .Nun, .Vav, .Nun, .Yod],
    [.Zayin, .Vav, .Nun, .He],
    [.Tet, .Vav, .Bet, .Tav],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Kaf, .Shin, .Pe, .Yod, .MemFinal],
    [.He, .Mem, .Kaf, .Resh, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Zayin, .Nun, .Vav, .Nun, .Yod, .He],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Kaf, .Shin, .Pe, .Yod, .He]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 56 ∧ verseTotal .Hebrew v0_31 = 3971 := ⟨rfl, rfl⟩

/-- Nahum 3:5 (Pym 64, 3646). -/
def v0_32 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Shin, .Vav, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .KafFinal],
    [.Vav, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Qof, .Lamed, .Vav, .Nun, .KafFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 64 ∧ verseTotal .Hebrew v0_32 = 3646 := ⟨rfl, rfl⟩

/-- Nahum 3:6 (Pym 33, 2966). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Lamed, .Kaf, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Shin, .Qof, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Nun, .Bet, .Lamed, .Tav, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .KafFinal],
    [.Kaf, .Resh, .Alef, .Yod]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 33 ∧ verseTotal .Hebrew v0_33 = 2966 := ⟨rfl, rfl⟩

/-- Nahum 3:7 (Pym 54, 2009). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Yod, .KafFinal],
    [.Yod, .Dalet, .Vav, .Dalet],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Shin, .Dalet, .Dalet, .He],
    [.Nun, .Yod, .Nun, .Vav, .He],
    [.Mem, .Yod],
    [.Yod, .Nun, .Vav, .Dalet],
    [.Lamed, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Bet, .Qof, .Shin],
    [.Mem, .Nun, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 54 ∧ verseTotal .Hebrew v0_34 = 2009 := ⟨rfl, rfl⟩

/-- Nahum 3:8 (Pym 49, 2556). -/
def v0_35 : VerseOf .Hebrew := [
    [.He, .Tav, .Yod, .Tet, .Bet, .Yod],
    [.Mem, .Nun, .Alef],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.He, .Yod, .Shin, .Bet, .He],
    [.Bet, .Yod, .Alef, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Yod, .Lamed],
    [.Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Vav, .Mem, .Tav, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 49 ∧ verseTotal .Hebrew v0_35 = 2556 := ⟨rfl, rfl⟩

/-- Nahum 3:9 (Pym 38, 2088). -/
def v0_36 : VerseOf .Hebrew := [
    [.Kaf, .Vav, .Shin],
    [.Ayin, .Tsadi, .Mem, .He],
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Tsadi, .He],
    [.Pe, .Vav, .Tet],
    [.Vav, .Lamed, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Bet, .Ayin, .Zayin, .Resh, .Tav, .KafFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 38 ∧ verseTotal .Hebrew v0_36 = 2088 := ⟨rfl, rfl⟩

/-- Nahum 3:10 (Pym 74, 3712). -/
def v0_37 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.He, .Yod, .Alef],
    [.Lamed, .Gimel, .Lamed, .He],
    [.He, .Lamed, .Kaf, .He],
    [.Bet, .Shin, .Bet, .Yod],
    [.Gimel, .MemFinal],
    [.Ayin, .Lamed, .Lamed, .Yod, .He],
    [.Yod, .Resh, .Tet, .Shin, .Vav],
    [.Bet, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Kaf, .Bet, .Dalet, .Yod, .He],
    [.Yod, .Dalet, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed, .Yod, .He],
    [.Resh, .Tav, .Qof, .Vav],
    [.Bet, .Zayin, .Qof, .Yod, .MemFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 74 ∧ verseTotal .Hebrew v0_37 = 3712 := ⟨rfl, rfl⟩

/-- Nahum 3:11 (Pym 35, 3422). -/
def v0_38 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Shin, .Kaf, .Resh, .Yod],
    [.Tav, .He, .Yod],
    [.Nun, .Ayin, .Lamed, .Mem, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Bet, .Qof, .Shin, .Yod],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Mem, .Alef, .Vav, .Yod, .Bet]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 35 ∧ verseTotal .Hebrew v0_38 = 3422 := ⟨rfl, rfl⟩

/-- Nahum 3:12 (Pym 41, 1903). -/
def v0_39 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Nun, .Vav, .Ayin, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Alef, .Vav, .Kaf, .Lamed]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 41 ∧ verseTotal .Hebrew v0_39 = 1903 := ⟨rfl, rfl⟩

/-- Nahum 3:13 (Pym 50, 3523). -/
def v0_40 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Pe, .Tav, .Vav, .Het],
    [.Nun, .Pe, .Tav, .Het, .Vav],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Kaf, .Lamed, .He],
    [.Alef, .Shin],
    [.Bet, .Resh, .Yod, .Het, .Yod, .KafFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 50 ∧ verseTotal .Hebrew v0_40 = 3523 := ⟨rfl, rfl⟩

/-- Nahum 3:14 (Pym 48, 2107). -/
def v0_41 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Shin, .Alef, .Bet, .Yod],
    [.Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Bet, .Alef, .Yod],
    [.Bet, .Tet, .Yod, .Tet],
    [.Vav, .Resh, .Mem, .Samekh, .Yod],
    [.Bet, .Het, .Mem, .Resh],
    [.He, .Het, .Zayin, .Yod, .Qof, .Yod],
    [.Mem, .Lamed, .Bet, .NunFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 48 ∧ verseTotal .Hebrew v0_41 = 2107 := ⟨rfl, rfl⟩

/-- Nahum 3:15 (Pym 47, 4263). -/
def v0_42 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .KafFinal],
    [.Alef, .Shin],
    [.Tav, .Kaf, .Resh, .Yod, .Tav, .KafFinal],
    [.Het, .Resh, .Bet],
    [.Tav, .Alef, .Kaf, .Lamed, .KafFinal],
    [.Kaf, .Yod, .Lamed, .Qof],
    [.He, .Tav, .Kaf, .Bet, .Dalet],
    [.Kaf, .Yod, .Lamed, .Qof],
    [.He, .Tav, .Kaf, .Bet, .Dalet, .Yod],
    [.Kaf, .Alef, .Resh, .Bet, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 47 ∧ verseTotal .Hebrew v0_42 = 4263 := ⟨rfl, rfl⟩

/-- Nahum 3:16 (Pym 31, 2085). -/
def v0_43 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .Yod, .Tav],
    [.Resh, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Mem, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Lamed, .Qof],
    [.Pe, .Shin, .Tet],
    [.Vav, .Yod, .Ayin, .PeFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 31 ∧ verseTotal .Hebrew v0_43 = 2085 := ⟨rfl, rfl⟩

/-- Nahum 3:17 (Pym 71, 3423). -/
def v0_44 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Zayin, .Resh, .Yod, .KafFinal],
    [.Kaf, .Alef, .Resh, .Bet, .He],
    [.Vav, .Tet, .Pe, .Samekh, .Resh, .Yod, .KafFinal],
    [.Kaf, .Gimel, .Vav, .Bet],
    [.Gimel, .Bet, .Yod],
    [.He, .Het, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .He],
    [.Shin, .Mem, .Shin],
    [.Zayin, .Resh, .Het, .He],
    [.Vav, .Nun, .Vav, .Dalet, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .Yod, .MemFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 71 ∧ verseTotal .Hebrew v0_44 = 3423 := ⟨rfl, rfl⟩

/-- Nahum 3:18 (Pym 47, 2849). -/
def v0_45 : VerseOf .Hebrew := [
    [.Nun, .Mem, .Vav],
    [.Resh, .Ayin, .Yod, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Alef, .Dalet, .Yod, .Resh, .Yod, .KafFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Bet, .TsadiFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 47 ∧ verseTotal .Hebrew v0_45 = 2849 := ⟨rfl, rfl⟩

/-- Nahum 3:19 (Pym 59, 4554). -/
def v0_46 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .He, .He],
    [.Lamed, .Shin, .Bet, .Resh, .KafFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Kaf, .Tav, .KafFinal],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Shin, .Mem, .Ayin, .KafFinal],
    [.Tav, .Qof, .Ayin, .Vav],
    [.Kaf, .PeFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Resh, .He],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 59 ∧ verseTotal .Hebrew v0_46 = 4554 := ⟨rfl, rfl⟩
