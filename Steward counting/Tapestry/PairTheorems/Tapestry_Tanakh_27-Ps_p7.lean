/-!
# The Tapestry — Tanakh 27-Ps, part 7 of 7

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


/-- Psalms 140:13 (Pym 30, 1661). -/
def v6_0 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Yod, .NunFinal],
    [.Ayin, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Bet, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v6_0_pair : verseCount .Hebrew v6_0 = 30 ∧ verseTotal .Hebrew v6_0 = 1661 := ⟨rfl, rfl⟩

/-- Psalms 140:14 (Pym 31, 2130). -/
def v6_1 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Vav, .Dalet, .Vav],
    [.Lamed, .Shin, .Mem, .KafFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v6_1_pair : verseCount .Hebrew v6_1 = 31 ∧ verseTotal .Hebrew v6_1 = 2130 := ⟨rfl, rfl⟩

/-- Psalms 141:1 (Pym 42, 2040). -/
def v6_2 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Het, .Vav, .Shin, .He],
    [.Lamed, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Bet, .Qof, .Resh, .Alef, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v6_2_pair : verseCount .Hebrew v6_2 = 42 ∧ verseTotal .Hebrew v6_2 = 2040 := ⟨rfl, rfl⟩

/-- Psalms 141:2 (Pym 32, 3916). -/
def v6_3 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Qof, .Tet, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Shin, .Alef, .Tav],
    [.Kaf, .Pe, .Yod],
    [.Mem, .Nun, .Het, .Tav],
    [.Ayin, .Resh, .Bet]
  ]
theorem v6_3_pair : verseCount .Hebrew v6_3 = 32 ∧ verseTotal .Hebrew v6_3 = 3916 := ⟨rfl, rfl⟩

/-- Psalms 141:3 (Pym 27, 2675). -/
def v6_4 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Resh, .He],
    [.Lamed, .Pe, .Yod],
    [.Nun, .Tsadi, .Resh, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Lamed],
    [.Shin, .Pe, .Tav, .Yod]
  ]
theorem v6_4_pair : verseCount .Hebrew v6_4 = 27 ∧ verseTotal .Hebrew v6_4 = 2675 := ⟨rfl, rfl⟩

/-- Psalms 141:4 (Pym 58, 4050). -/
def v6_5 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tet],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Resh, .Ayin],
    [.Lamed, .He, .Tav, .Ayin, .Vav, .Lamed, .Lamed],
    [.Ayin, .Lamed, .Lamed, .Vav, .Tav],
    [.Bet, .Resh, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin, .Yod, .MemFinal],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Bet, .Lamed],
    [.Alef, .Lamed, .Het, .MemFinal],
    [.Bet, .Mem, .Nun, .Ayin, .Mem, .Yod, .He, .MemFinal]
  ]
theorem v6_5_pair : verseCount .Hebrew v6_5 = 58 ∧ verseTotal .Hebrew v6_5 = 4050 := ⟨rfl, rfl⟩

/-- Psalms 141:5 (Pym 55, 3813). -/
def v6_6 : VerseOf .Hebrew := [
    [.Yod, .He, .Lamed, .Mem, .Nun, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Yod, .Vav, .Kaf, .Yod, .Het, .Nun, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.Resh, .Alef, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Nun, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Bet, .Resh, .Ayin, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v6_6_pair : verseCount .Hebrew v6_6 = 55 ∧ verseTotal .Hebrew v6_6 = 3813 := ⟨rfl, rfl⟩

/-- Psalms 141:6 (Pym 33, 1904). -/
def v6_7 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Mem, .Tet, .Vav],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Samekh, .Lamed, .Ayin],
    [.Shin, .Pe, .Tet, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Mem, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Mem, .Vav]
  ]
theorem v6_7_pair : verseCount .Hebrew v6_7 = 33 ∧ verseTotal .Hebrew v6_7 = 1904 := ⟨rfl, rfl⟩

/-- Psalms 141:7 (Pym 32, 1721). -/
def v6_8 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Vav],
    [.Pe, .Lamed, .Het],
    [.Vav, .Bet, .Qof, .Ayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Pe, .Zayin, .Resh, .Vav],
    [.Ayin, .Tsadi, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Yod],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v6_8_pair : verseCount .Hebrew v6_8 = 32 ∧ verseTotal .Hebrew v6_8 = 1721 := ⟨rfl, rfl⟩

/-- Psalms 141:8 (Pym 35, 1978). -/
def v6_9 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Kaf, .He],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Resh],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v6_9_pair : verseCount .Hebrew v6_9 = 35 ∧ verseTotal .Hebrew v6_9 = 1978 := ⟨rfl, rfl⟩

/-- Psalms 141:9 (Pym 30, 2307). -/
def v6_10 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh, .Nun, .Yod],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Pe, .Het],
    [.Yod, .Qof, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Mem, .Qof, .Shin, .Vav, .Tav],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v6_10_pair : verseCount .Hebrew v6_10 = 30 ∧ verseTotal .Hebrew v6_10 = 2307 := ⟨rfl, rfl⟩

/-- Psalms 141:10 (Pym 30, 1520). -/
def v6_11 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Mem, .Kaf, .Mem, .Resh, .Yod, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Ayin, .Bet, .Vav, .Resh]
  ]
theorem v6_11_pair : verseCount .Hebrew v6_11 = 30 ∧ verseTotal .Hebrew v6_11 = 1520 := ⟨rfl, rfl⟩

/-- Psalms 142:1 (Pym 24, 1705). -/
def v6_12 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .He, .Yod, .Vav, .Tav, .Vav],
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.Tav, .Pe, .Lamed, .He]
  ]
theorem v6_12_pair : verseCount .Hebrew v6_12 = 24 ∧ verseTotal .Hebrew v6_12 = 1705 := ⟨rfl, rfl⟩

/-- Psalms 142:2 (Pym 29, 1093). -/
def v6_13 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Zayin, .Ayin, .Qof],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Het, .Nun, .NunFinal]
  ]
theorem v6_13_pair : verseCount .Hebrew v6_13 = 29 ∧ verseTotal .Hebrew v6_13 = 1093 := ⟨rfl, rfl⟩

/-- Psalms 142:3 (Pym 26, 1799). -/
def v6_14 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Pe, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Shin, .Yod, .Het, .Yod],
    [.Tsadi, .Resh, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Gimel, .Yod, .Dalet]
  ]
theorem v6_14_pair : verseCount .Hebrew v6_14 = 26 ∧ verseTotal .Hebrew v6_14 = 1799 := ⟨rfl, rfl⟩

/-- Psalms 142:4 (Pym 45, 3181). -/
def v6_15 : VerseOf .Hebrew := [
    [.Bet, .He, .Tav, .Ayin, .Tet, .PeFinal],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Vav, .Het, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Nun, .Tav, .Yod, .Bet, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .Het],
    [.Zayin, .Vav],
    [.Alef, .He, .Lamed, .KafFinal],
    [.Tet, .Mem, .Nun, .Vav],
    [.Pe, .Het],
    [.Lamed, .Yod]
  ]
theorem v6_15_pair : verseCount .Hebrew v6_15 = 45 ∧ verseTotal .Hebrew v6_15 = 3181 := ⟨rfl, rfl⟩

/-- Psalms 142:5 (Pym 45, 2069). -/
def v6_16 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Tet],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Alef, .Bet, .Dalet],
    [.Mem, .Nun, .Vav, .Samekh],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Dalet, .Vav, .Resh, .Shin],
    [.Lamed, .Nun, .Pe, .Shin, .Yod]
  ]
theorem v6_16_pair : verseCount .Hebrew v6_16 = 45 ∧ verseTotal .Hebrew v6_16 = 2069 := ⟨rfl, rfl⟩

/-- Psalms 142:6 (Pym 38, 2363). -/
def v6_17 : VerseOf .Hebrew := [
    [.Zayin, .Ayin, .Qof, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Het, .Samekh, .Yod],
    [.Het, .Lamed, .Qof, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v6_17_pair : verseCount .Hebrew v6_17 = 38 ∧ verseTotal .Hebrew v6_17 = 2363 := ⟨rfl, rfl⟩

/-- Psalms 142:7 (Pym 43, 2474). -/
def v6_18 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Alef, .Lamed],
    [.Resh, .Nun, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Dalet, .Lamed, .Vav, .Tav, .Yod],
    [.Mem, .Alef, .Dalet],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Resh, .Dalet, .Pe, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Tsadi, .Vav],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v6_18_pair : verseCount .Hebrew v6_18 = 43 ∧ verseTotal .Hebrew v6_18 = 2474 := ⟨rfl, rfl⟩

/-- Psalms 142:8 (Pym 48, 3627). -/
def v6_19 : VerseOf .Hebrew := [
    [.He, .Vav, .Tsadi, .Yod, .Alef, .He],
    [.Mem, .Mem, .Samekh, .Gimel, .Resh],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .He, .Vav, .Dalet, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Bet, .Yod],
    [.Yod, .Kaf, .Tav, .Resh, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v6_19_pair : verseCount .Hebrew v6_19 = 48 ∧ verseTotal .Hebrew v6_19 = 3627 := ⟨rfl, rfl⟩

/-- Psalms 143:1 (Pym 51, 3635). -/
def v6_20 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Ayin],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Alef, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod],
    [.Bet, .Alef, .Mem, .Nun, .Tav, .KafFinal],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal]
  ]
theorem v6_20_pair : verseCount .Hebrew v6_20 = 51 ∧ verseTotal .Hebrew v6_20 = 3635 := ⟨rfl, rfl⟩

/-- Psalms 143:2 (Pym 35, 1897). -/
def v6_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Dalet, .Qof],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Het, .Yod]
  ]
theorem v6_21_pair : verseCount .Hebrew v6_21 = 35 ∧ verseTotal .Hebrew v6_21 = 1897 := ⟨rfl, rfl⟩

/-- Psalms 143:3 (Pym 46, 2966). -/
def v6_22 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Vav, .Yod, .Bet],
    [.Nun, .Pe, .Shin, .Yod],
    [.Dalet, .Kaf, .Alef],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Tav, .Yod],
    [.He, .Vav, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Bet, .Mem, .Het, .Shin, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Mem, .Tav, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v6_22_pair : verseCount .Hebrew v6_22 = 46 ∧ verseTotal .Hebrew v6_22 = 2966 := ⟨rfl, rfl⟩

/-- Psalms 143:4 (Pym 27, 2575). -/
def v6_23 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .Ayin, .Tet, .PeFinal],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Vav, .Het, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .Yod],
    [.Yod, .Shin, .Tav, .Vav, .Mem, .MemFinal],
    [.Lamed, .Bet, .Yod]
  ]
theorem v6_23_pair : verseCount .Hebrew v6_23 = 27 ∧ verseTotal .Hebrew v6_23 = 2575 := ⟨rfl, rfl⟩

/-- Psalms 143:5 (Pym 39, 2385). -/
def v6_24 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.He, .Gimel, .Yod, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .KafFinal],
    [.Bet, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Alef, .Shin, .Vav, .Het, .Het]
  ]
theorem v6_24_pair : verseCount .Hebrew v6_24 = 39 ∧ verseTotal .Hebrew v6_24 = 2385 := ⟨rfl, rfl⟩

/-- Psalms 143:6 (Pym 29, 2136). -/
def v6_25 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Yod, .Pe, .He],
    [.Lamed, .KafFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v6_25_pair : verseCount .Hebrew v6_25 = 29 ∧ verseTotal .Hebrew v6_25 = 2136 := ⟨rfl, rfl⟩

/-- Psalms 143:7 (Pym 49, 3899). -/
def v6_26 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed, .Tav, .He],
    [.Resh, .Vav, .Het, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Nun, .Mem, .Shin, .Lamed, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v6_26_pair : verseCount .Hebrew v6_26 = 49 ∧ verseTotal .Hebrew v6_26 = 3899 := ⟨rfl, rfl⟩

/-- Psalms 143:8 (Pym 54, 3097). -/
def v6_27 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Yod, .Ayin, .Nun, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .KafFinal],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Zayin, .Vav],
    [.Alef, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v6_27_pair : verseCount .Hebrew v6_27 = 54 ∧ verseTotal .Hebrew v6_27 = 3097 := ⟨rfl, rfl⟩

/-- Psalms 143:9 (Pym 23, 835). -/
def v6_28 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Samekh, .Tav, .Yod]
  ]
theorem v6_28_pair : verseCount .Hebrew v6_28 = 23 ∧ verseTotal .Hebrew v6_28 = 835 := ⟨rfl, rfl⟩

/-- Psalms 143:10 (Pym 47, 3417). -/
def v6_29 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Tsadi, .Vav, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .Vav, .He, .Yod],
    [.Resh, .Vav, .Het, .KafFinal],
    [.Tet, .Vav, .Bet, .He],
    [.Tav, .Nun, .Het, .Nun, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Yod, .Shin, .Vav, .Resh]
  ]
theorem v6_29_pair : verseCount .Hebrew v6_29 = 47 ∧ verseTotal .Hebrew v6_29 = 3417 := ⟨rfl, rfl⟩

/-- Psalms 143:11 (Pym 35, 2952). -/
def v6_30 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Het, .Yod, .Nun, .Yod],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .Tsadi, .Resh, .He],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v6_30_pair : verseCount .Hebrew v6_30 = 35 ∧ verseTotal .Hebrew v6_30 = 2952 := ⟨rfl, rfl⟩

/-- Psalms 143:12 (Pym 40, 2658). -/
def v6_31 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Samekh, .Dalet, .KafFinal],
    [.Tav, .Tsadi, .Mem, .Yod, .Tav],
    [.Alef, .Yod, .Bet, .Yod],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav],
    [.Kaf, .Lamed],
    [.Tsadi, .Resh, .Resh, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v6_31_pair : verseCount .Hebrew v6_31 = 40 ∧ verseTotal .Hebrew v6_31 = 2658 := ⟨rfl, rfl⟩

/-- Psalms 144:1 (Pym 41, 1811). -/
def v6_32 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.He, .Mem, .Lamed, .Mem, .Dalet],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Qof, .Resh, .Bet],
    [.Alef, .Tsadi, .Bet, .Ayin, .Vav, .Tav, .Yod],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v6_32_pair : verseCount .Hebrew v6_32 = 41 ∧ verseTotal .Hebrew v6_32 = 1811 := ⟨rfl, rfl⟩

/-- Psalms 144:2 (Pym 48, 2970). -/
def v6_33 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Dalet, .Tav, .Yod],
    [.Mem, .Shin, .Gimel, .Bet, .Yod],
    [.Vav, .Mem, .Pe, .Lamed, .Tet, .Yod],
    [.Lamed, .Yod],
    [.Mem, .Gimel, .Nun, .Yod],
    [.Vav, .Bet, .Vav],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.He, .Resh, .Vav, .Dalet, .Dalet],
    [.Ayin, .Mem, .Yod],
    [.Tav, .Het, .Tav, .Yod]
  ]
theorem v6_33_pair : verseCount .Hebrew v6_33 = 48 ∧ verseTotal .Hebrew v6_33 = 2970 := ⟨rfl, rfl⟩

/-- Psalms 144:3 (Pym 28, 1743). -/
def v6_34 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Tav, .Dalet, .Ayin, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Nun, .Vav, .Shin],
    [.Vav, .Tav, .Het, .Shin, .Bet, .He, .Vav]
  ]
theorem v6_34_pair : verseCount .Hebrew v6_34 = 28 ∧ verseTotal .Hebrew v6_34 = 1743 := ⟨rfl, rfl⟩

/-- Psalms 144:4 (Pym 21, 645). -/
def v6_35 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .He, .Bet, .Lamed],
    [.Dalet, .Mem, .He],
    [.Yod, .Mem, .Yod, .Vav],
    [.Kaf, .Tsadi, .Lamed],
    [.Ayin, .Vav, .Bet, .Resh]
  ]
theorem v6_35_pair : verseCount .Hebrew v6_35 = 21 ∧ verseTotal .Hebrew v6_35 = 645 := ⟨rfl, rfl⟩

/-- Psalms 144:5 (Pym 27, 1792). -/
def v6_36 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.He, .Tet],
    [.Shin, .Mem, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Dalet],
    [.Gimel, .Ayin],
    [.Bet, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Nun, .Vav]
  ]
theorem v6_36_pair : verseCount .Hebrew v6_36 = 27 ∧ verseTotal .Hebrew v6_36 = 1792 := ⟨rfl, rfl⟩

/-- Psalms 144:6 (Pym 25, 2193). -/
def v6_37 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .Qof],
    [.Bet, .Resh, .Qof],
    [.Vav, .Tav, .Pe, .Yod, .Tsadi, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Het, .Tsadi, .Yod, .KafFinal],
    [.Vav, .Tav, .He, .Mem, .MemFinal]
  ]
theorem v6_37_pair : verseCount .Hebrew v6_37 = 25 ∧ verseTotal .Hebrew v6_37 = 2193 := ⟨rfl, rfl⟩

/-- Psalms 144:7 (Pym 40, 1907). -/
def v6_38 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Pe, .Tsadi, .Nun, .Yod],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh]
  ]
theorem v6_38_pair : verseCount .Hebrew v6_38 = 40 ∧ verseTotal .Hebrew v6_38 = 1907 := ⟨rfl, rfl⟩

/-- Psalms 144:8 (Pym 26, 2015). -/
def v6_39 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Pe, .Yod, .He, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Vav, .Alef],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .MemFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Shin, .Qof, .Resh]
  ]
theorem v6_39_pair : verseCount .Hebrew v6_39 = 26 ∧ verseTotal .Hebrew v6_39 = 2015 := ⟨rfl, rfl⟩

/-- Psalms 144:9 (Pym 33, 2437). -/
def v6_40 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Yod, .Resh],
    [.Het, .Dalet, .Shin],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Nun, .Bet, .Lamed],
    [.Ayin, .Shin, .Vav, .Resh],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Lamed, .KafFinal]
  ]
theorem v6_40_pair : verseCount .Hebrew v6_40 = 33 ∧ verseTotal .Hebrew v6_40 = 2437 := ⟨rfl, rfl⟩

/-- Psalms 144:10 (Pym 37, 2670). -/
def v6_41 : VerseOf .Hebrew := [
    [.He, .Nun, .Vav, .Tav, .NunFinal],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Pe, .Vav, .Tsadi, .He],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Mem, .Het, .Resh, .Bet],
    [.Resh, .Ayin, .He]
  ]
theorem v6_41_pair : verseCount .Hebrew v6_41 = 37 ∧ verseTotal .Hebrew v6_41 = 2670 := ⟨rfl, rfl⟩

/-- Psalms 144:11 (Pym 46, 2832). -/
def v6_42 : VerseOf .Hebrew := [
    [.Pe, .Tsadi, .Nun, .Yod],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Pe, .Yod, .He, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Vav, .Alef],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .MemFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Shin, .Qof, .Resh]
  ]
theorem v6_42_pair : verseCount .Hebrew v6_42 = 46 ∧ verseTotal .Hebrew v6_42 = 2832 := ⟨rfl, rfl⟩

/-- Psalms 144:12 (Pym 55, 3687). -/
def v6_43 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Nun, .Tet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Nun, .Ayin, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Zayin, .Vav, .Yod, .Tav],
    [.Mem, .Het, .Tet, .Bet, .Vav, .Tav],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.He, .Yod, .Kaf, .Lamed]
  ]
theorem v6_43_pair : verseCount .Hebrew v6_43 = 55 ∧ verseTotal .Hebrew v6_43 = 3687 := ⟨rfl, rfl⟩

/-- Psalms 144:13 (Pym 52, 2703). -/
def v6_44 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Vav, .Yod, .Nun, .Vav],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Mem, .Pe, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Zayin, .NunFinal],
    [.Alef, .Lamed],
    [.Zayin, .NunFinal],
    [.Tsadi, .Alef, .Vav, .Nun, .Nun, .Vav],
    [.Mem, .Alef, .Lamed, .Yod, .Pe, .Vav, .Tav],
    [.Mem, .Resh, .Bet, .Bet, .Vav, .Tav],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v6_44_pair : verseCount .Hebrew v6_44 = 52 ∧ verseTotal .Hebrew v6_44 = 2703 := ⟨rfl, rfl⟩

/-- Psalms 144:14 (Pym 44, 2224). -/
def v6_45 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .Pe, .Yod, .Nun, .Vav],
    [.Mem, .Samekh, .Bet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Pe, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Tsadi, .Alef, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tsadi, .Vav, .Het, .He],
    [.Bet, .Resh, .Het, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v6_45_pair : verseCount .Hebrew v6_45 = 44 ∧ verseTotal .Hebrew v6_45 = 2224 := ⟨rfl, rfl⟩

/-- Psalms 144:15 (Pym 30, 2011). -/
def v6_46 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Kaf, .Kaf, .He],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v6_46_pair : verseCount .Hebrew v6_46 = 30 ∧ verseTotal .Hebrew v6_46 = 2011 := ⟨rfl, rfl⟩

/-- Psalms 145:1 (Pym 40, 1788). -/
def v6_47 : VerseOf .Hebrew := [
    [.Tav, .He, .Lamed, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Resh, .Vav, .Mem, .Mem, .KafFinal],
    [.Alef, .Lamed, .Vav, .He, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .He],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v6_47_pair : verseCount .Hebrew v6_47 = 40 ∧ verseTotal .Hebrew v6_47 = 1788 := ⟨rfl, rfl⟩

/-- Psalms 145:2 (Pym 28, 1044). -/
def v6_48 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Bet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Alef, .He, .Lamed, .Lamed, .He],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v6_48_pair : verseCount .Hebrew v6_48 = 28 ∧ verseTotal .Hebrew v6_48 = 1044 := ⟨rfl, rfl⟩

/-- Psalms 145:3 (Pym 29, 1073). -/
def v6_49 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Lamed, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Gimel, .Dalet, .Lamed, .Tav, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Qof, .Resh]
  ]
theorem v6_49_pair : verseCount .Hebrew v6_49 = 29 ∧ verseTotal .Hebrew v6_49 = 1073 := ⟨rfl, rfl⟩

/-- Psalms 145:4 (Pym 29, 1890). -/
def v6_50 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Yod, .Shin, .Bet, .Het],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Yod, .KafFinal],
    [.Yod, .Gimel, .Yod, .Dalet, .Vav]
  ]
theorem v6_50_pair : verseCount .Hebrew v6_50 = 29 ∧ verseTotal .Hebrew v6_50 = 1890 := ⟨rfl, rfl⟩

/-- Psalms 145:5 (Pym 29, 1419). -/
def v6_51 : VerseOf .Hebrew := [
    [.He, .Dalet, .Resh],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.He, .Vav, .Dalet, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Yod, .Het, .He]
  ]
theorem v6_51_pair : verseCount .Hebrew v6_51 = 29 ∧ verseTotal .Hebrew v6_51 = 1419 := ⟨rfl, rfl⟩

/-- Psalms 145:6 (Pym 31, 1915). -/
def v6_52 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Vav, .Zayin],
    [.Nun, .Vav, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed, .Tav, .Yod, .KafFinal],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .He]
  ]
theorem v6_52_pair : verseCount .Hebrew v6_52 = 31 ∧ verseTotal .Hebrew v6_52 = 1915 := ⟨rfl, rfl⟩

/-- Psalms 145:7 (Pym 25, 1500). -/
def v6_53 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Resh, .Bet],
    [.Tet, .Vav, .Bet, .KafFinal],
    [.Yod, .Bet, .Yod, .Ayin, .Vav],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Yod, .Resh, .Nun, .Nun, .Vav]
  ]
theorem v6_53_pair : verseCount .Hebrew v6_53 = 25 ∧ verseTotal .Hebrew v6_53 = 1500 := ⟨rfl, rfl⟩

/-- Psalms 145:8 (Pym 27, 867). -/
def v6_54 : VerseOf .Hebrew := [
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Lamed],
    [.Het, .Samekh, .Dalet]
  ]
theorem v6_54_pair : verseCount .Hebrew v6_54 = 27 ∧ verseTotal .Hebrew v6_54 = 867 := ⟨rfl, rfl⟩

/-- Psalms 145:9 (Pym 25, 969). -/
def v6_55 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Vav, .Resh, .Het, .Mem, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .Vav]
  ]
theorem v6_55_pair : verseCount .Hebrew v6_55 = 25 ∧ verseTotal .Hebrew v6_55 = 969 := ⟨rfl, rfl⟩

/-- Psalms 145:10 (Pym 30, 943). -/
def v6_56 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Het, .Samekh, .Yod, .Dalet, .Yod, .KafFinal],
    [.Yod, .Bet, .Resh, .Kaf, .Vav, .Kaf, .He]
  ]
theorem v6_56_pair : verseCount .Hebrew v6_56 = 30 ∧ verseTotal .Hebrew v6_56 = 943 := ⟨rfl, rfl⟩

/-- Psalms 145:11 (Pym 27, 1664). -/
def v6_57 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal],
    [.Yod, .Dalet, .Bet, .Resh, .Vav]
  ]
theorem v6_57_pair : verseCount .Hebrew v6_57 = 27 ∧ verseTotal .Hebrew v6_57 = 1664 := ⟨rfl, rfl⟩

/-- Psalms 145:12 (Pym 35, 1643). -/
def v6_58 : VerseOf .Hebrew := [
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.He, .Dalet, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav]
  ]
theorem v6_58_pair : verseCount .Hebrew v6_58 = 35 ∧ verseTotal .Hebrew v6_58 = 1643 := ⟨rfl, rfl⟩

/-- Psalms 145:13 (Pym 35, 2566). -/
def v6_59 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Mem, .Shin, .Lamed, .Tav, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh]
  ]
theorem v6_59_pair : verseCount .Hebrew v6_59 = 35 ∧ verseTotal .Hebrew v6_59 = 2566 := ⟨rfl, rfl⟩

/-- Psalms 145:14 (Pym 32, 967). -/
def v6_60 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Vav, .Zayin, .Vav, .Qof, .PeFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Kaf, .Pe, .Vav, .Pe, .Yod, .MemFinal]
  ]
theorem v6_60_pair : verseCount .Hebrew v6_60 = 32 ∧ verseTotal .Hebrew v6_60 = 967 := ⟨rfl, rfl⟩

/-- Psalms 145:15 (Pym 36, 2732). -/
def v6_61 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Nun, .Vav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Kaf, .Lamed, .MemFinal],
    [.Bet, .Ayin, .Tav, .Vav]
  ]
theorem v6_61_pair : verseCount .Hebrew v6_61 = 36 ∧ verseTotal .Hebrew v6_61 = 2732 := ⟨rfl, rfl⟩

/-- Psalms 145:16 (Pym 24, 1801). -/
def v6_62 : VerseOf .Hebrew := [
    [.Pe, .Vav, .Tav, .Het],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Mem, .Shin, .Bet, .Yod, .Ayin],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Yod],
    [.Resh, .Tsadi, .Vav, .NunFinal]
  ]
theorem v6_62_pair : verseCount .Hebrew v6_62 = 24 ∧ verseTotal .Hebrew v6_62 = 1801 := ⟨rfl, rfl⟩

/-- Psalms 145:17 (Pym 29, 1088). -/
def v6_63 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Het, .Samekh, .Yod, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .Vav]
  ]
theorem v6_63_pair : verseCount .Hebrew v6_63 = 29 ∧ verseTotal .Hebrew v6_63 = 1088 := ⟨rfl, rfl⟩

/-- Psalms 145:18 (Pym 32, 2077). -/
def v6_64 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .Resh, .Alef, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef, .He, .Vav],
    [.Bet, .Alef, .Mem, .Tav]
  ]
theorem v6_64_pair : verseCount .Hebrew v6_64 = 32 ∧ verseTotal .Hebrew v6_64 = 2077 := ⟨rfl, rfl⟩

/-- Psalms 145:19 (Pym 32, 3043). -/
def v6_65 : VerseOf .Hebrew := [
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Yod, .Resh, .Alef, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Ayin, .Tav, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal]
  ]
theorem v6_65_pair : verseCount .Hebrew v6_65 = 32 ∧ verseTotal .Hebrew v6_65 = 3043 := ⟨rfl, rfl⟩

/-- Psalms 145:20 (Pym 33, 2493). -/
def v6_66 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .He, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Yod, .Dalet]
  ]
theorem v6_66_pair : verseCount .Hebrew v6_66 = 33 ∧ verseTotal .Hebrew v6_66 = 2493 := ⟨rfl, rfl⟩

/-- Psalms 145:21 (Pym 38, 2963). -/
def v6_67 : VerseOf .Hebrew := [
    [.Tav, .He, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Pe, .Yod],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v6_67_pair : verseCount .Hebrew v6_67 = 38 ∧ verseTotal .Hebrew v6_67 = 2963 := ⟨rfl, rfl⟩

/-- Psalms 146:1 (Pym 20, 1028). -/
def v6_68 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.He, .Lamed, .Lamed, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v6_68_pair : verseCount .Hebrew v6_68 = 20 ∧ verseTotal .Hebrew v6_68 = 1028 := ⟨rfl, rfl⟩

/-- Psalms 146:2 (Pym 28, 548). -/
def v6_69 : VerseOf .Hebrew := [
    [.Alef, .He, .Lamed, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Yod, .Yod],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Bet, .Ayin, .Vav, .Dalet, .Yod]
  ]
theorem v6_69_pair : verseCount .Hebrew v6_69 = 28 ∧ verseTotal .Hebrew v6_69 = 548 := ⟨rfl, rfl⟩

/-- Psalms 146:3 (Pym 31, 1851). -/
def v6_70 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .Tet, .Het, .Vav],
    [.Bet, .Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal],
    [.Bet, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Tav, .Shin, .Vav, .Ayin, .He]
  ]
theorem v6_70_pair : verseCount .Hebrew v6_70 = 31 ∧ verseTotal .Hebrew v6_70 = 1851 := ⟨rfl, rfl⟩

/-- Psalms 146:4 (Pym 35, 2828). -/
def v6_71 : VerseOf .Hebrew := [
    [.Tav, .Tsadi, .Alef],
    [.Resh, .Vav, .Het, .Vav],
    [.Yod, .Shin, .Bet],
    [.Lamed, .Alef, .Dalet, .Mem, .Tav, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Bet, .Dalet, .Vav],
    [.Ayin, .Shin, .Tav, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v6_71_pair : verseCount .Hebrew v6_71 = 35 ∧ verseTotal .Hebrew v6_71 = 2828 := ⟨rfl, rfl⟩

/-- Psalms 146:5 (Pym 31, 1995). -/
def v6_72 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Ayin, .Zayin, .Resh, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v6_72_pair : verseCount .Hebrew v6_72 = 31 ∧ verseTotal .Hebrew v6_72 = 1995 := ⟨rfl, rfl⟩

/-- Psalms 146:6 (Pym 38, 3680). -/
def v6_73 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .MemFinal],
    [.He, .Shin, .Mem, .Resh],
    [.Alef, .Mem, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v6_73_pair : verseCount .Hebrew v6_73 = 38 ∧ verseTotal .Hebrew v6_73 = 3680 := ⟨rfl, rfl⟩

/-- Psalms 146:7 (Pym 40, 3283). -/
def v6_74 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Ayin, .Shin, .Vav, .Qof, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Resh, .Ayin, .Bet, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tav, .Yod, .Resh],
    [.Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v6_74_pair : verseCount .Hebrew v6_74 = 40 ∧ verseTotal .Hebrew v6_74 = 3283 := ⟨rfl, rfl⟩

/-- Psalms 146:8 (Pym 38, 1277). -/
def v6_75 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Pe, .Qof, .Het],
    [.Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Qof, .PeFinal],
    [.Kaf, .Pe, .Vav, .Pe, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v6_75_pair : verseCount .Hebrew v6_75 = 38 ∧ verseTotal .Hebrew v6_75 = 1277 := ⟨rfl, rfl⟩

/-- Psalms 146:9 (Pym 41, 3238). -/
def v6_76 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Yod, .Ayin, .Vav, .Dalet, .Dalet],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Ayin, .Vav, .Tav]
  ]
theorem v6_76_pair : verseCount .Hebrew v6_76 = 41 ∧ verseTotal .Hebrew v6_76 = 3238 := ⟨rfl, rfl⟩

/-- Psalms 146:10 (Pym 34, 1054). -/
def v6_77 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v6_77_pair : verseCount .Hebrew v6_77 = 34 ∧ verseTotal .Hebrew v6_77 = 1054 := ⟨rfl, rfl⟩

/-- Psalms 147:1 (Pym 35, 1189). -/
def v6_78 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Zayin, .Mem, .Resh, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Yod, .MemFinal],
    [.Nun, .Alef, .Vav, .He],
    [.Tav, .He, .Lamed, .He]
  ]
theorem v6_78_pair : verseCount .Hebrew v6_78 = 35 ∧ verseTotal .Hebrew v6_78 = 1189 := ⟨rfl, rfl⟩

/-- Psalms 147:2 (Pym 27, 1428). -/
def v6_79 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Nun, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Dalet, .Het, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Kaf, .Nun, .Samekh]
  ]
theorem v6_79_pair : verseCount .Hebrew v6_79 = 27 ∧ verseTotal .Hebrew v6_79 = 1428 := ⟨rfl, rfl⟩

/-- Psalms 147:3 (Pym 24, 1860). -/
def v6_80 : VerseOf .Hebrew := [
    [.He, .Resh, .Pe, .Alef],
    [.Lamed, .Shin, .Bet, .Vav, .Resh, .Yod],
    [.Lamed, .Bet],
    [.Vav, .Mem, .Het, .Bet, .Shin],
    [.Lamed, .Ayin, .Tsadi, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v6_80_pair : verseCount .Hebrew v6_80 = 24 ∧ verseTotal .Hebrew v6_80 = 1860 := ⟨rfl, rfl⟩

/-- Psalms 147:4 (Pym 27, 1786). -/
def v6_81 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Nun, .He],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Lamed, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Shin, .Mem, .Vav, .Tav],
    [.Yod, .Qof, .Resh, .Alef]
  ]
theorem v6_81_pair : verseCount .Hebrew v6_81 = 27 ∧ verseTotal .Hebrew v6_81 = 1786 := ⟨rfl, rfl⟩

/-- Psalms 147:5 (Pym 30, 1741). -/
def v6_82 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Dalet, .Vav, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Resh, .Bet],
    [.Kaf, .Het],
    [.Lamed, .Tav, .Bet, .Vav, .Nun, .Tav, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v6_82_pair : verseCount .Hebrew v6_82 = 30 ∧ verseTotal .Hebrew v6_82 = 1741 := ⟨rfl, rfl⟩

/-- Psalms 147:6 (Pym 30, 1781). -/
def v6_83 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Vav, .Dalet, .Dalet],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Yod, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v6_83_pair : verseCount .Hebrew v6_83 = 30 ∧ verseTotal .Hebrew v6_83 = 1781 := ⟨rfl, rfl⟩

/-- Psalms 147:7 (Pym 29, 1262). -/
def v6_84 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Vav, .Dalet, .He],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Kaf, .Nun, .Vav, .Resh]
  ]
theorem v6_84_pair : verseCount .Hebrew v6_84 = 29 ∧ verseTotal .Hebrew v6_84 = 1262 := ⟨rfl, rfl⟩

/-- Psalms 147:8 (Pym 40, 2095). -/
def v6_85 : VerseOf .Hebrew := [
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Ayin, .Bet, .Yod, .MemFinal],
    [.He, .Mem, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tet, .Resh],
    [.He, .Mem, .Tsadi, .Mem, .Yod, .Het],
    [.He, .Resh, .Yod, .MemFinal],
    [.Het, .Tsadi, .Yod, .Resh]
  ]
theorem v6_85_pair : verseCount .Hebrew v6_85 = 40 ∧ verseTotal .Hebrew v6_85 = 2095 := ⟨rfl, rfl⟩

/-- Psalms 147:9 (Pym 28, 1853). -/
def v6_86 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Tav, .NunFinal],
    [.Lamed, .Bet, .He, .Mem, .He],
    [.Lamed, .Het, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef, .Vav]
  ]
theorem v6_86_pair : verseCount .Hebrew v6_86 = 28 ∧ verseTotal .Hebrew v6_86 = 1853 := ⟨rfl, rfl⟩

/-- Psalms 147:10 (Pym 31, 2033). -/
def v6_87 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Tav],
    [.He, .Samekh, .Vav, .Samekh],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.Lamed, .Alef],
    [.Bet, .Shin, .Vav, .Qof, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Yod, .Resh, .Tsadi, .He]
  ]
theorem v6_87_pair : verseCount .Hebrew v6_87 = 31 ∧ verseTotal .Hebrew v6_87 = 2033 := ⟨rfl, rfl⟩

/-- Psalms 147:11 (Pym 29, 1607). -/
def v6_88 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Tsadi, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Alef, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .Het, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Het, .Samekh, .Dalet, .Vav]
  ]
theorem v6_88_pair : verseCount .Hebrew v6_88 = 29 ∧ verseTotal .Hebrew v6_88 = 1607 := ⟨rfl, rfl⟩

/-- Psalms 147:12 (Pym 29, 1630). -/
def v6_89 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Het, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v6_89_pair : verseCount .Hebrew v6_89 = 29 ∧ verseTotal .Hebrew v6_89 = 1630 := ⟨rfl, rfl⟩

/-- Psalms 147:13 (Pym 27, 1603). -/
def v6_90 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof],
    [.Bet, .Resh, .Yod, .Het, .Yod],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Bet, .Resh, .KafFinal],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v6_90_pair : verseCount .Hebrew v6_90 = 27 ∧ verseTotal .Hebrew v6_90 = 1603 := ⟨rfl, rfl⟩

/-- Psalms 147:14 (Pym 25, 1301). -/
def v6_91 : VerseOf .Hebrew := [
    [.He, .Shin, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Het, .Lamed, .Bet],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .Ayin, .KafFinal]
  ]
theorem v6_91_pair : verseCount .Hebrew v6_91 = 25 ∧ verseTotal .Hebrew v6_91 = 1301 := ⟨rfl, rfl⟩

/-- Psalms 147:15 (Pym 26, 2123). -/
def v6_92 : VerseOf .Hebrew := [
    [.He, .Shin, .Lamed, .Het],
    [.Alef, .Mem, .Resh, .Tav, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Mem, .He, .Resh, .He],
    [.Yod, .Resh, .Vav, .TsadiFinal],
    [.Dalet, .Bet, .Resh, .Vav]
  ]
theorem v6_92_pair : verseCount .Hebrew v6_92 = 26 ∧ verseTotal .Hebrew v6_92 = 2123 := ⟨rfl, rfl⟩

/-- Psalms 147:16 (Pym 23, 2092). -/
def v6_93 : VerseOf .Hebrew := [
    [.He, .Nun, .Tav, .NunFinal],
    [.Shin, .Lamed, .Gimel],
    [.Kaf, .Tsadi, .Mem, .Resh],
    [.Kaf, .Pe, .Vav, .Resh],
    [.Kaf, .Alef, .Pe, .Resh],
    [.Yod, .Pe, .Zayin, .Resh]
  ]
theorem v6_93_pair : verseCount .Hebrew v6_93 = 23 ∧ verseTotal .Hebrew v6_93 = 2092 := ⟨rfl, rfl⟩

/-- Psalms 147:17 (Pym 28, 2314). -/
def v6_94 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Lamed, .Yod, .KafFinal],
    [.Qof, .Resh, .Het, .Vav],
    [.Kaf, .Pe, .Tav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Qof, .Resh, .Tav, .Vav],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet]
  ]
theorem v6_94_pair : verseCount .Hebrew v6_94 = 28 ∧ verseTotal .Hebrew v6_94 = 2314 := ⟨rfl, rfl⟩

/-- Psalms 147:18 (Pym 27, 1391). -/
def v6_95 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Mem, .Samekh, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Resh, .Vav, .Het, .Vav],
    [.Yod, .Zayin, .Lamed, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v6_95_pair : verseCount .Hebrew v6_95 = 27 ∧ verseTotal .Hebrew v6_95 = 1391 := ⟨rfl, rfl⟩

/-- Psalms 147:19 (Pym 30, 1627). -/
def v6_96 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Het, .Qof, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v6_96_pair : verseCount .Hebrew v6_96 = 30 ∧ verseTotal .Hebrew v6_96 = 1627 := ⟨rfl, rfl⟩

/-- Psalms 147:20 (Pym 33, 1308). -/
def v6_97 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Dalet, .Ayin, .Vav, .MemFinal],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v6_97_pair : verseCount .Hebrew v6_97 = 33 ∧ verseTotal .Hebrew v6_97 = 1308 := ⟨rfl, rfl⟩

/-- Psalms 148:1 (Pym 36, 1489). -/
def v6_98 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Mem, .Resh, .Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v6_98_pair : verseCount .Hebrew v6_98 = 36 ∧ verseTotal .Hebrew v6_98 = 1489 := ⟨rfl, rfl⟩

/-- Psalms 148:2 (Pym 26, 470). -/
def v6_99 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .Vav]
  ]
theorem v6_99_pair : verseCount .Hebrew v6_99 = 26 ∧ verseTotal .Hebrew v6_99 = 470 := ⟨rfl, rfl⟩

/-- Psalms 148:3 (Pym 29, 1343). -/
def v6_100 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Yod, .Resh, .Het],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.Alef, .Vav, .Resh]
  ]
theorem v6_100_pair : verseCount .Hebrew v6_100 = 29 ∧ verseTotal .Hebrew v6_100 = 1343 := ⟨rfl, rfl⟩

/-- Psalms 148:4 (Pym 30, 1964). -/
def v6_101 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Shin, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v6_101_pair : verseCount .Hebrew v6_101 = 30 ∧ verseTotal .Hebrew v6_101 = 1964 := ⟨rfl, rfl⟩

/-- Psalms 148:5 (Pym 27, 1256). -/
def v6_102 : VerseOf .Hebrew := [
    [.Yod, .He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Tsadi, .Vav, .He],
    [.Vav, .Nun, .Bet, .Resh, .Alef, .Vav]
  ]
theorem v6_102_pair : verseCount .Hebrew v6_102 = 27 ∧ verseTotal .Hebrew v6_102 = 1256 := ⟨rfl, rfl⟩

/-- Psalms 148:6 (Pym 28, 1393). -/
def v6_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Qof],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Vav, .Resh]
  ]
theorem v6_103_pair : verseCount .Hebrew v6_103 = 28 ∧ verseTotal .Hebrew v6_103 = 1393 := ⟨rfl, rfl⟩

/-- Psalms 148:7 (Pym 30, 2351). -/
def v6_104 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Nun, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tav, .He, .Mem, .Vav, .Tav]
  ]
theorem v6_104_pair : verseCount .Hebrew v6_104 = 30 ∧ verseTotal .Hebrew v6_104 = 2351 := ⟨rfl, rfl⟩

/-- Psalms 148:8 (Pym 29, 2313). -/
def v6_105 : VerseOf .Hebrew := [
    [.Alef, .Shin],
    [.Vav, .Bet, .Resh, .Dalet],
    [.Shin, .Lamed, .Gimel],
    [.Vav, .Qof, .Yod, .Tet, .Vav, .Resh],
    [.Resh, .Vav, .Het],
    [.Samekh, .Ayin, .Resh, .He],
    [.Ayin, .Shin, .He],
    [.Dalet, .Bet, .Resh, .Vav]
  ]
theorem v6_105_pair : verseCount .Hebrew v6_105 = 29 ∧ verseTotal .Hebrew v6_105 = 2313 := ⟨rfl, rfl⟩

/-- Psalms 148:9 (Pym 26, 1561). -/
def v6_106 : VerseOf .Hebrew := [
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Ayin, .TsadiFinal],
    [.Pe, .Resh, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal]
  ]
theorem v6_106_pair : verseCount .Hebrew v6_106 = 26 ∧ verseTotal .Hebrew v6_106 = 1561 := ⟨rfl, rfl⟩

/-- Psalms 148:10 (Pym 22, 1208). -/
def v6_107 : VerseOf .Hebrew := [
    [.He, .Het, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Resh, .Mem, .Shin],
    [.Vav, .Tsadi, .Pe, .Vav, .Resh],
    [.Kaf, .Nun, .PeFinal]
  ]
theorem v6_107_pair : verseCount .Hebrew v6_107 = 22 ∧ verseTotal .Hebrew v6_107 = 1208 := ⟨rfl, rfl⟩

/-- Psalms 148:11 (Pym 29, 1864). -/
def v6_108 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Pe, .Tet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v6_108_pair : verseCount .Hebrew v6_108 = 29 ∧ verseTotal .Hebrew v6_108 = 1864 := ⟨rfl, rfl⟩

/-- Psalms 148:12 (Pym 27, 1846). -/
def v6_109 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Vav, .Tav],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v6_109_pair : verseCount .Hebrew v6_109 = 27 ∧ verseTotal .Hebrew v6_109 = 1846 := ⟨rfl, rfl⟩

/-- Psalms 148:13 (Pym 40, 2429). -/
def v6_110 : VerseOf .Hebrew := [
    [.Yod, .He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Gimel, .Bet],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.He, .Vav, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v6_110_pair : verseCount .Hebrew v6_110 = 40 ∧ verseTotal .Hebrew v6_110 = 2429 := ⟨rfl, rfl⟩

/-- Psalms 148:14 (Pym 45, 2507). -/
def v6_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Qof, .Resh, .NunFinal],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Tav, .He, .Lamed, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Qof, .Resh, .Bet, .Vav],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v6_111_pair : verseCount .Hebrew v6_111 = 45 ∧ verseTotal .Hebrew v6_111 = 2507 := ⟨rfl, rfl⟩

/-- Psalms 149:1 (Pym 36, 2590). -/
def v6_112 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Yod, .Resh],
    [.Het, .Dalet, .Shin],
    [.Tav, .He, .Lamed, .Tav, .Vav],
    [.Bet, .Qof, .He, .Lamed],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .MemFinal]
  ]
theorem v6_112_pair : verseCount .Hebrew v6_112 = 36 ∧ verseTotal .Hebrew v6_112 = 2590 := ⟨rfl, rfl⟩

/-- Psalms 149:2 (Pym 31, 1696). -/
def v6_113 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Shin, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Gimel, .Yod, .Lamed, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .MemFinal]
  ]
theorem v6_113_pair : verseCount .Hebrew v6_113 = 31 ∧ verseTotal .Hebrew v6_113 = 1696 := ⟨rfl, rfl⟩

/-- Psalms 149:3 (Pym 28, 1576). -/
def v6_114 : VerseOf .Hebrew := [
    [.Yod, .He, .Lamed, .Lamed, .Vav],
    [.Shin, .Mem, .Vav],
    [.Bet, .Mem, .Het, .Vav, .Lamed],
    [.Bet, .Tav, .PeFinal],
    [.Vav, .Kaf, .Nun, .Vav, .Resh],
    [.Yod, .Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Vav]
  ]
theorem v6_114_pair : verseCount .Hebrew v6_114 = 28 ∧ verseTotal .Hebrew v6_114 = 1576 := ⟨rfl, rfl⟩

/-- Psalms 149:4 (Pym 29, 1335). -/
def v6_115 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Vav, .Tsadi, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Mem, .Vav],
    [.Yod, .Pe, .Alef, .Resh],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .He]
  ]
theorem v6_115_pair : verseCount .Hebrew v6_115 = 29 ∧ verseTotal .Hebrew v6_115 = 1335 := ⟨rfl, rfl⟩

/-- Psalms 149:5 (Pym 30, 1513). -/
def v6_116 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Lamed, .Zayin, .Vav],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .MemFinal],
    [.Bet, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .Resh, .Nun, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v6_116_pair : verseCount .Hebrew v6_116 = 30 ∧ verseTotal .Hebrew v6_116 = 1513 := ⟨rfl, rfl⟩

/-- Psalms 149:6 (Pym 28, 1882). -/
def v6_117 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .Mem, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Gimel, .Resh, .Vav, .Nun, .MemFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Pe, .Yod, .Pe, .Yod, .Vav, .Tav],
    [.Bet, .Yod, .Dalet, .MemFinal]
  ]
theorem v6_117_pair : verseCount .Hebrew v6_117 = 28 ∧ verseTotal .Hebrew v6_117 = 1882 := ⟨rfl, rfl⟩

/-- Psalms 149:7 (Pym 25, 2019). -/
def v6_118 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Nun, .Qof, .Mem, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Tav, .Vav, .Kaf, .Het, .Tav],
    [.Bet, .Lamed],
    [.Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v6_118_pair : verseCount .Hebrew v6_118 = 25 ∧ verseTotal .Hebrew v6_118 = 2019 := ⟨rfl, rfl⟩

/-- Psalms 149:8 (Pym 32, 1035). -/
def v6_119 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Bet, .Zayin, .Qof, .Yod, .MemFinal],
    [.Vav, .Nun, .Kaf, .Bet, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .Bet, .Lamed, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v6_119_pair : verseCount .Hebrew v6_119 = 32 ∧ verseTotal .Hebrew v6_119 = 1035 := ⟨rfl, rfl⟩

/-- Psalms 149:9 (Pym 37, 2195). -/
def v6_120 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .He, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Tav, .Vav, .Bet],
    [.He, .Dalet, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .Vav],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v6_120_pair : verseCount .Hebrew v6_120 = 37 ∧ verseTotal .Hebrew v6_120 = 2195 := ⟨rfl, rfl⟩

/-- Psalms 150:1 (Pym 31, 1147). -/
def v6_121 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Qof, .Dalet, .Shin, .Vav],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Resh, .Qof, .Yod, .Ayin],
    [.Ayin, .Zayin, .Vav]
  ]
theorem v6_121_pair : verseCount .Hebrew v6_121 = 31 ∧ verseTotal .Hebrew v6_121 = 1147 := ⟨rfl, rfl⟩

/-- Psalms 150:2 (Pym 27, 1058). -/
def v6_122 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Tav, .Yod, .Vav],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Kaf, .Resh, .Bet],
    [.Gimel, .Dalet, .Lamed, .Vav]
  ]
theorem v6_122_pair : verseCount .Hebrew v6_122 = 27 ∧ verseTotal .Hebrew v6_122 = 1058 := ⟨rfl, rfl⟩

/-- Psalms 150:3 (Pym 29, 1688). -/
def v6_123 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Tav, .Qof, .Ayin],
    [.Shin, .Vav, .Pe, .Resh],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Nun, .Bet, .Lamed],
    [.Vav, .Kaf, .Nun, .Vav, .Resh]
  ]
theorem v6_123_pair : verseCount .Hebrew v6_123 = 29 ∧ verseTotal .Hebrew v6_123 = 1688 := ⟨rfl, rfl⟩

/-- Psalms 150:4 (Pym 30, 965). -/
def v6_124 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Tav, .PeFinal],
    [.Vav, .Mem, .Het, .Vav, .Lamed],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Vav, .Gimel, .Bet]
  ]
theorem v6_124_pair : verseCount .Hebrew v6_124 = 30 ∧ verseTotal .Hebrew v6_124 = 965 := ⟨rfl, rfl⟩

/-- Psalms 150:5 (Pym 32, 1759). -/
def v6_125 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Tsadi, .Lamed, .Tsadi, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Tsadi, .Lamed, .Tsadi, .Lamed, .Yod],
    [.Tav, .Resh, .Vav, .Ayin, .He]
  ]
theorem v6_125_pair : verseCount .Hebrew v6_125 = 32 ∧ verseTotal .Hebrew v6_125 = 1759 := ⟨rfl, rfl⟩

/-- Psalms 150:6 (Pym 19, 1016). -/
def v6_126 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Mem, .He],
    [.Tav, .He, .Lamed, .Lamed],
    [.Yod, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v6_126_pair : verseCount .Hebrew v6_126 = 19 ∧ verseTotal .Hebrew v6_126 = 1016 := ⟨rfl, rfl⟩
