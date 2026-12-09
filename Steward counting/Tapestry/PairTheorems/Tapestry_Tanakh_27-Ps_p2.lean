/-!
# The Tapestry — Tanakh 27-Ps, part 2 of 7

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


/-- Psalms 30:8 (Pym 41, 3187). -/
def v1_0 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Tsadi, .Vav, .Nun, .KafFinal],
    [.He, .Ayin, .Mem, .Dalet, .Tav, .He],
    [.Lamed, .He, .Resh, .Resh, .Yod],
    [.Ayin, .Zayin],
    [.He, .Samekh, .Tav, .Resh, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Nun, .Bet, .He, .Lamed]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 41 ∧ verseTotal .Hebrew v1_0 = 3187 := ⟨rfl, rfl⟩

/-- Psalms 30:9 (Pym 24, 1000). -/
def v1_1 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav, .Het, .Nun, .NunFinal]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 24 ∧ verseTotal .Hebrew v1_1 = 1000 := ⟨rfl, rfl⟩

/-- Psalms 30:10 (Pym 36, 2506). -/
def v1_2 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Bet, .Tsadi, .Ayin],
    [.Bet, .Dalet, .Mem, .Yod],
    [.Bet, .Resh, .Dalet, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Het, .Tav],
    [.He, .Yod, .Vav, .Dalet, .KafFinal],
    [.Ayin, .Pe, .Resh],
    [.He, .Yod, .Gimel, .Yod, .Dalet],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 36 ∧ verseTotal .Hebrew v1_2 = 2506 := ⟨rfl, rfl⟩

/-- Psalms 30:11 (Pym 24, 923). -/
def v1_3 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Ayin, .Zayin, .Resh],
    [.Lamed, .Yod]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 24 ∧ verseTotal .Hebrew v1_3 = 923 := ⟨rfl, rfl⟩

/-- Psalms 30:12 (Pym 34, 3178). -/
def v1_4 : VerseOf .Hebrew := [
    [.He, .Pe, .Kaf, .Tav],
    [.Mem, .Samekh, .Pe, .Dalet, .Yod],
    [.Lamed, .Mem, .Het, .Vav, .Lamed],
    [.Lamed, .Yod],
    [.Pe, .Tav, .Het, .Tav],
    [.Shin, .Qof, .Yod],
    [.Vav, .Tav, .Alef, .Zayin, .Resh, .Nun, .Yod],
    [.Shin, .Mem, .Het, .He]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 34 ∧ verseTotal .Hebrew v1_4 = 3178 := ⟨rfl, rfl⟩

/-- Psalms 30:13 (Pym 36, 869). -/
def v1_5 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Zayin, .Mem, .Resh, .KafFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Vav, .Dalet, .KafFinal]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 36 ∧ verseTotal .Hebrew v1_5 = 869 := ⟨rfl, rfl⟩

/-- Psalms 31:1 (Pym 14, 555). -/
def v1_6 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 14 ∧ verseTotal .Hebrew v1_6 = 555 := ⟨rfl, rfl⟩

/-- Psalms 31:2 (Pym 34, 1852). -/
def v1_7 : VerseOf .Hebrew := [
    [.Bet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Vav, .Shin, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Pe, .Lamed, .Tet, .Nun, .Yod]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 34 ∧ verseTotal .Hebrew v1_7 = 1852 := ⟨rfl, rfl⟩

/-- Psalms 31:3 (Pym 51, 2561). -/
def v1_8 : VerseOf .Hebrew := [
    [.He, .Tet, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Mem, .He, .Resh, .He],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Mem, .Tsadi, .Vav, .Dalet, .Vav, .Tav],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 51 ∧ verseTotal .Hebrew v1_8 = 2561 := ⟨rfl, rfl⟩

/-- Psalms 31:4 (Pym 36, 2787). -/
def v1_9 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Samekh, .Lamed, .Ayin, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Dalet, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal],
    [.Tav, .Nun, .Het, .Nun, .Yod],
    [.Vav, .Tav, .Nun, .He, .Lamed, .Nun, .Yod]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 36 ∧ verseTotal .Hebrew v1_9 = 2787 := ⟨rfl, rfl⟩

/-- Psalms 31:5 (Pym 29, 2234). -/
def v1_10 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Yod],
    [.Mem, .Resh, .Shin, .Tav],
    [.Zayin, .Vav],
    [.Tet, .Mem, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Ayin, .Vav, .Zayin, .Yod]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 29 ∧ verseTotal .Hebrew v1_10 = 2234 := ⟨rfl, rfl⟩

/-- Psalms 31:6 (Pym 31, 1869). -/
def v1_11 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Pe, .Qof, .Yod, .Dalet],
    [.Resh, .Vav, .Het, .Yod],
    [.Pe, .Dalet, .Yod, .Tav, .He],
    [.Alef, .Vav, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Tav]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 31 ∧ verseTotal .Hebrew v1_11 = 1869 := ⟨rfl, rfl⟩

/-- Psalms 31:7 (Pym 33, 2263). -/
def v1_12 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Lamed, .Yod],
    [.Shin, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tet, .Het, .Tav, .Yod]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 33 ∧ verseTotal .Hebrew v1_12 = 2263 := ⟨rfl, rfl⟩

/-- Psalms 31:8 (Pym 42, 3778). -/
def v1_13 : VerseOf .Hebrew := [
    [.Alef, .Gimel, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Shin, .Mem, .Het, .He],
    [.Bet, .Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 42 ∧ verseTotal .Hebrew v1_13 = 3778 := ⟨rfl, rfl⟩

/-- Psalms 31:9 (Pym 31, 1814). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Samekh, .Gimel, .Resh, .Tav, .Nun, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Vav, .Yod, .Bet],
    [.He, .Ayin, .Mem, .Dalet, .Tav],
    [.Bet, .Mem, .Resh, .Het, .Bet],
    [.Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 31 ∧ verseTotal .Hebrew v1_14 = 1814 := ⟨rfl, rfl⟩

/-- Psalms 31:10 (Pym 35, 1988). -/
def v1_15 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Ayin, .Shin, .Shin, .He],
    [.Bet, .Kaf, .Ayin, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Bet, .Tet, .Nun, .Yod]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 35 ∧ verseTotal .Hebrew v1_15 = 1988 := ⟨rfl, rfl⟩

/-- Psalms 31:11 (Pym 44, 2441). -/
def v1_16 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Vav],
    [.Bet, .Yod, .Gimel, .Vav, .NunFinal],
    [.Het, .Yod, .Yod],
    [.Vav, .Shin, .Nun, .Vav, .Tav, .Yod],
    [.Bet, .Alef, .Nun, .Het, .He],
    [.Kaf, .Shin, .Lamed],
    [.Bet, .Ayin, .Vav, .Nun, .Yod],
    [.Kaf, .Het, .Yod],
    [.Vav, .Ayin, .Tsadi, .Mem, .Yod],
    [.Ayin, .Shin, .Shin, .Vav]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 44 ∧ verseTotal .Hebrew v1_16 = 2441 := ⟨rfl, rfl⟩

/-- Psalms 31:12 (Pym 50, 2562). -/
def v1_17 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .Resh, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Het, .Resh, .Pe, .He],
    [.Vav, .Lamed, .Shin, .Kaf, .Nun, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Pe, .Het, .Dalet],
    [.Lamed, .Mem, .Yod, .Dalet, .Ayin, .Yod],
    [.Resh, .Alef, .Yod],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Nun, .Dalet, .Dalet, .Vav],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 50 ∧ verseTotal .Hebrew v1_17 = 2562 := ⟨rfl, rfl⟩

/-- Psalms 31:13 (Pym 24, 1842). -/
def v1_18 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Kaf, .Het, .Tav, .Yod],
    [.Kaf, .Mem, .Tav],
    [.Mem, .Lamed, .Bet],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Kaf, .Lamed, .Yod],
    [.Alef, .Bet, .Dalet]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 24 ∧ verseTotal .Hebrew v1_18 = 1842 := ⟨rfl, rfl⟩

/-- Psalms 31:14 (Pym 47, 3191). -/
def v1_19 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Dalet, .Bet, .Tav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Gimel, .Vav, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Bet, .He, .Vav, .Samekh, .Dalet, .MemFinal],
    [.Yod, .Het, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Qof, .Het, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Zayin, .Mem, .Mem, .Vav]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 47 ∧ verseTotal .Hebrew v1_19 = 3191 := ⟨rfl, rfl⟩

/-- Psalms 31:15 (Pym 29, 1755). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 29 ∧ verseTotal .Hebrew v1_20 = 1755 := ⟨rfl, rfl⟩

/-- Psalms 31:16 (Pym 28, 1534). -/
def v1_21 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Ayin, .Tav, .Tav, .Yod],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Vav, .Mem, .Resh, .Dalet, .Pe, .Yod]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 28 ∧ verseTotal .Hebrew v1_21 = 1534 := ⟨rfl, rfl⟩

/-- Psalms 31:17 (Pym 27, 1122). -/
def v1_22 : VerseOf .Hebrew := [
    [.He, .Alef, .Yod, .Resh, .He],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Bet, .Het, .Samekh, .Dalet, .KafFinal]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 27 ∧ verseTotal .Hebrew v1_22 = 1122 := ⟨rfl, rfl⟩

/-- Psalms 31:18 (Pym 37, 2497). -/
def v1_23 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Vav, .Shin, .He],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Yod, .Bet, .Shin, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Dalet, .Mem, .Vav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 37 ∧ verseTotal .Hebrew v1_23 = 2497 := ⟨rfl, rfl⟩

/-- Psalms 31:19 (Pym 37, 3445). -/
def v1_24 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Shin, .Qof, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .Tav, .Qof],
    [.Bet, .Gimel, .Alef, .Vav, .He],
    [.Vav, .Bet, .Vav, .Zayin]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 37 ∧ verseTotal .Hebrew v1_24 = 3445 := ⟨rfl, rfl⟩

/-- Psalms 31:20 (Pym 41, 2590). -/
def v1_25 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Resh, .Bet],
    [.Tet, .Vav, .Bet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Pe, .Nun, .Tav],
    [.Lamed, .Yod, .Resh, .Alef, .Yod, .KafFinal],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Lamed, .Het, .Samekh, .Yod, .MemFinal],
    [.Bet, .KafFinal],
    [.Nun, .Gimel, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 41 ∧ verseTotal .Hebrew v1_25 = 2590 := ⟨rfl, rfl⟩

/-- Psalms 31:21 (Pym 40, 4358). -/
def v1_26 : VerseOf .Hebrew := [
    [.Tav, .Samekh, .Tav, .Yod, .Resh, .MemFinal],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Resh, .Kaf, .Samekh, .Yod],
    [.Alef, .Yod, .Shin],
    [.Tav, .Tsadi, .Pe, .Nun, .MemFinal],
    [.Bet, .Samekh, .Kaf, .He],
    [.Mem, .Resh, .Yod, .Bet],
    [.Lamed, .Shin, .Nun, .Vav, .Tav]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 40 ∧ verseTotal .Hebrew v1_26 = 4358 := ⟨rfl, rfl⟩

/-- Psalms 31:22 (Pym 29, 1146). -/
def v1_27 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Pe, .Lamed, .Yod, .Alef],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .Tsadi, .Vav, .Resh]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 29 ∧ verseTotal .Hebrew v1_27 = 1146 := ⟨rfl, rfl⟩

/-- Psalms 31:23 (Pym 54, 3742). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Bet, .Het, .Pe, .Zayin, .Yod],
    [.Nun, .Gimel, .Resh, .Zayin, .Tav, .Yod],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod],
    [.Bet, .Shin, .Vav, .Ayin, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 54 ∧ verseTotal .Hebrew v1_28 = 3742 := ⟨rfl, rfl⟩

/-- Psalms 31:24 (Pym 48, 2618). -/
def v1_29 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .Vav],
    [.Alef, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Tav, .Resh],
    [.Ayin, .Shin, .He],
    [.Gimel, .Alef, .Vav, .He]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 48 ∧ verseTotal .Hebrew v1_29 = 2618 := ⟨rfl, rfl⟩

/-- Psalms 31:25 (Pym 28, 611). -/
def v1_30 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .TsadiFinal],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Mem, .Yod, .Het, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 28 ∧ verseTotal .Hebrew v1_30 = 611 := ⟨rfl, rfl⟩

/-- Psalms 32:1 (Pym 28, 1890). -/
def v1_31 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Alef, .Shin, .Resh, .Yod],
    [.Nun, .Shin, .Vav, .Yod],
    [.Pe, .Shin, .Ayin],
    [.Kaf, .Samekh, .Vav, .Yod],
    [.Het, .Tet, .Alef, .He]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 28 ∧ verseTotal .Hebrew v1_31 = 1890 := ⟨rfl, rfl⟩

/-- Psalms 32:2 (Pym 35, 1639). -/
def v1_32 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Resh, .Vav, .Het, .Vav],
    [.Resh, .Mem, .Yod, .He]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 35 ∧ verseTotal .Hebrew v1_32 = 1639 := ⟨rfl, rfl⟩

/-- Psalms 32:3 (Pym 27, 2028). -/
def v1_33 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Het, .Resh, .Shin, .Tav, .Yod],
    [.Bet, .Lamed, .Vav],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Bet, .Shin, .Alef, .Gimel, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 27 ∧ verseTotal .Hebrew v1_33 = 2028 := ⟨rfl, rfl⟩

/-- Psalms 32:4 (Pym 41, 1843). -/
def v1_34 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Tav, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Dalet, .KafFinal],
    [.Nun, .He, .Pe, .KafFinal],
    [.Lamed, .Shin, .Dalet, .Yod],
    [.Bet, .Het, .Resh, .Bet, .Nun, .Yod],
    [.Qof, .Yod, .TsadiFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 41 ∧ verseTotal .Hebrew v1_34 = 1843 := ⟨rfl, rfl⟩

/-- Psalms 32:5 (Pym 63, 4317). -/
def v1_35 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Alef, .Vav, .Dalet, .Yod, .Ayin, .KafFinal],
    [.Vav, .Ayin, .Vav, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Samekh, .Yod, .Tav, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Vav, .Dalet, .He],
    [.Ayin, .Lamed, .Yod],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Nun, .Shin, .Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 63 ∧ verseTotal .Hebrew v1_35 = 4317 := ⟨rfl, rfl⟩

/-- Psalms 32:6 (Pym 50, 3120). -/
def v1_36 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Tav],
    [.Mem, .Tsadi, .Alef],
    [.Resh, .Qof],
    [.Lamed, .Shin, .Tet, .PeFinal],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Yod, .Ayin, .Vav]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 50 ∧ verseTotal .Hebrew v1_36 = 3120 := ⟨rfl, rfl⟩

/-- Psalms 32:7 (Pym 32, 3190). -/
def v1_37 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Samekh, .Tav, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Tsadi, .Resh],
    [.Tav, .Tsadi, .Resh, .Nun, .Yod],
    [.Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Tet],
    [.Tav, .Samekh, .Vav, .Bet, .Bet, .Nun, .Yod],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 32 ∧ verseTotal .Hebrew v1_37 = 3190 := ⟨rfl, rfl⟩

/-- Psalms 32:8 (Pym 33, 1749). -/
def v1_38 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Kaf, .Yod, .Lamed, .KafFinal],
    [.Vav, .Alef, .Vav, .Resh, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Zayin, .Vav],
    [.Tav, .Lamed, .KafFinal],
    [.Alef, .Yod, .Ayin, .Tsadi, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Yod, .Nun, .Yod]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 33 ∧ verseTotal .Hebrew v1_38 = 1749 := ⟨rfl, rfl⟩

/-- Psalms 32:9 (Pym 47, 2384). -/
def v1_39 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod, .Vav],
    [.Kaf, .Samekh, .Vav, .Samekh],
    [.Kaf, .Pe, .Resh, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.He, .Bet, .Yod, .NunFinal],
    [.Bet, .Mem, .Tav, .Gimel],
    [.Vav, .Resh, .Samekh, .NunFinal],
    [.Ayin, .Dalet, .Yod, .Vav],
    [.Lamed, .Bet, .Lamed, .Vav, .MemFinal],
    [.Bet, .Lamed],
    [.Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 47 ∧ verseTotal .Hebrew v1_39 = 2384 := ⟨rfl, rfl⟩

/-- Psalms 32:10 (Pym 36, 1243). -/
def v1_40 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Kaf, .Alef, .Vav, .Bet, .Yod, .MemFinal],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Vav, .He, .Bet, .Vav, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet],
    [.Yod, .Samekh, .Vav, .Bet, .Bet, .Nun, .Vav]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 36 ∧ verseTotal .Hebrew v1_40 = 1243 := ⟨rfl, rfl⟩

/-- Psalms 32:11 (Pym 35, 1620). -/
def v1_41 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .Yod, .Lamed, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 35 ∧ verseTotal .Hebrew v1_41 = 1620 := ⟨rfl, rfl⟩

/-- Psalms 33:1 (Pym 29, 1680). -/
def v1_42 : VerseOf .Hebrew := [
    [.Resh, .Nun, .Nun, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Nun, .Alef, .Vav, .He],
    [.Tav, .He, .Lamed, .He]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 29 ∧ verseTotal .Hebrew v1_42 = 1680 := ⟨rfl, rfl⟩

/-- Psalms 33:2 (Pym 28, 1304). -/
def v1_43 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.Bet, .Nun, .Bet, .Lamed],
    [.Ayin, .Shin, .Vav, .Resh],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Vav]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 28 ∧ verseTotal .Hebrew v1_43 = 1304 := ⟨rfl, rfl⟩

/-- Psalms 33:3 (Pym 27, 2202). -/
def v1_44 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Yod, .Resh],
    [.Het, .Dalet, .Shin],
    [.He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Nun, .Gimel, .NunFinal],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 27 ∧ verseTotal .Hebrew v1_44 = 2202 := ⟨rfl, rfl⟩

/-- Psalms 33:4 (Pym 26, 1353). -/
def v1_45 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 26 ∧ verseTotal .Hebrew v1_45 = 1353 := ⟨rfl, rfl⟩

/-- Psalms 33:5 (Pym 27, 1112). -/
def v1_46 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Het, .Samekh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 27 ∧ verseTotal .Hebrew v1_46 = 1112 := ⟨rfl, rfl⟩

/-- Psalms 33:6 (Pym 30, 1551). -/
def v1_47 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Ayin, .Shin, .Vav],
    [.Vav, .Bet, .Resh, .Vav, .Het],
    [.Pe, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .MemFinal]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 30 ∧ verseTotal .Hebrew v1_47 = 1551 := ⟨rfl, rfl⟩

/-- Psalms 33:7 (Pym 26, 2365). -/
def v1_48 : VerseOf .Hebrew := [
    [.Kaf, .Nun, .Samekh],
    [.Kaf, .Nun, .Dalet],
    [.Mem, .Yod],
    [.He, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Tav, .He, .Vav, .Mem, .Vav, .Tav]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 26 ∧ verseTotal .Hebrew v1_48 = 2365 := ⟨rfl, rfl⟩

/-- Psalms 33:8 (Pym 34, 1804). -/
def v1_49 : VerseOf .Hebrew := [
    [.Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Gimel, .Vav, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Tav, .Bet, .Lamed]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 34 ∧ verseTotal .Hebrew v1_49 = 1804 := ⟨rfl, rfl⟩

/-- Psalms 33:9 (Pym 23, 557). -/
def v1_50 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Mem, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Vav, .Alef],
    [.Tsadi, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 23 ∧ verseTotal .Hebrew v1_50 = 557 := ⟨rfl, rfl⟩

/-- Psalms 33:10 (Pym 29, 1922). -/
def v1_51 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.He, .Pe, .Yod, .Resh],
    [.Ayin, .Tsadi, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Yod, .Alef],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 29 ∧ verseTotal .Hebrew v1_51 = 1922 := ⟨rfl, rfl⟩

/-- Psalms 33:11 (Pym 31, 2514). -/
def v1_52 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 31 ∧ verseTotal .Hebrew v1_52 = 2514 := ⟨rfl, rfl⟩

/-- Psalms 33:12 (Pym 33, 1598). -/
def v1_53 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Het, .Resh],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Vav]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 33 ∧ verseTotal .Hebrew v1_53 = 1598 := ⟨rfl, rfl⟩

/-- Psalms 33:13 (Pym 27, 1251). -/
def v1_54 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Tet],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 27 ∧ verseTotal .Hebrew v1_54 = 1251 := ⟨rfl, rfl⟩

/-- Psalms 33:14 (Pym 26, 1889). -/
def v1_55 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Kaf, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .Vav],
    [.He, .Shin, .Gimel, .Yod, .Het],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 26 ∧ verseTotal .Hebrew v1_55 = 1889 := ⟨rfl, rfl⟩

/-- Psalms 33:15 (Pym 25, 1052). -/
def v1_56 : VerseOf .Hebrew := [
    [.He, .Yod, .Tsadi, .Resh],
    [.Yod, .Het, .Dalet],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Mem, .Bet, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 25 ∧ verseTotal .Hebrew v1_56 = 1052 := ⟨rfl, rfl⟩

/-- Psalms 33:16 (Pym 32, 1488). -/
def v1_57 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Vav, .Shin, .Ayin],
    [.Bet, .Resh, .Bet],
    [.Het, .Yod, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Tsadi, .Lamed],
    [.Bet, .Resh, .Bet],
    [.Kaf, .Het]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 32 ∧ verseTotal .Hebrew v1_57 = 1488 := ⟨rfl, rfl⟩

/-- Psalms 33:17 (Pym 27, 1926). -/
def v1_58 : VerseOf .Hebrew := [
    [.Shin, .Qof, .Resh],
    [.He, .Samekh, .Vav, .Samekh],
    [.Lamed, .Tav, .Shin, .Vav, .Ayin, .He],
    [.Vav, .Bet, .Resh, .Bet],
    [.Het, .Yod, .Lamed, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 27 ∧ verseTotal .Hebrew v1_58 = 1926 := ⟨rfl, rfl⟩

/-- Psalms 33:18 (Pym 29, 750). -/
def v1_59 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Alef, .Yod, .Vav],
    [.Lamed, .Mem, .Yod, .Het, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Het, .Samekh, .Dalet, .Vav]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 29 ∧ verseTotal .Hebrew v1_59 = 750 := ⟨rfl, rfl⟩

/-- Psalms 33:19 (Pym 24, 1895). -/
def v1_60 : VerseOf .Hebrew := [
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Mem, .Mem, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Lamed, .Het, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Resh, .Ayin, .Bet]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 24 ∧ verseTotal .Hebrew v1_60 = 1895 := ⟨rfl, rfl⟩

/-- Psalms 33:20 (Pym 28, 1475). -/
def v1_61 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Het, .Kaf, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Vav, .Mem, .Gimel, .Nun, .Nun, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 28 ∧ verseTotal .Hebrew v1_61 = 1475 := ⟨rfl, rfl⟩

/-- Psalms 33:21 (Pym 26, 1341). -/
def v1_62 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Vav],
    [.Yod, .Shin, .Mem, .Het],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Bet, .Tet, .Het, .Nun, .Vav]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 26 ∧ verseTotal .Hebrew v1_62 = 1341 := ⟨rfl, rfl⟩

/-- Psalms 33:22 (Pym 27, 984). -/
def v1_63 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Het, .Lamed, .Nun, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 27 ∧ verseTotal .Hebrew v1_63 = 984 := ⟨rfl, rfl⟩

/-- Psalms 34:1 (Pym 37, 2203). -/
def v1_64 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Shin, .Nun, .Vav, .Tav, .Vav],
    [.Alef, .Tav],
    [.Tet, .Ayin, .Mem, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Gimel, .Resh, .Shin, .He, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 37 ∧ verseTotal .Hebrew v1_64 = 2203 := ⟨rfl, rfl⟩

/-- Psalms 34:2 (Pym 28, 2564). -/
def v1_65 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Resh, .Kaf, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Tav, .He, .Lamed, .Tav, .Vav],
    [.Bet, .Pe, .Yod]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 28 ∧ verseTotal .Hebrew v1_65 = 2564 := ⟨rfl, rfl⟩

/-- Psalms 34:3 (Pym 30, 2305). -/
def v1_66 : VerseOf .Hebrew := [
    [.Bet, .Yod, .He, .Vav, .He],
    [.Tav, .Tav, .He, .Lamed, .Lamed],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 30 ∧ verseTotal .Hebrew v1_66 = 2305 := ⟨rfl, rfl⟩

/-- Psalms 34:4 (Pym 26, 1231). -/
def v1_67 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Yod],
    [.Vav, .Nun, .Resh, .Vav, .Mem, .Mem, .He],
    [.Shin, .Mem, .Vav],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 26 ∧ verseTotal .Hebrew v1_67 = 1231 := ⟨rfl, rfl⟩

/-- Psalms 34:5 (Pym 33, 2483). -/
def v1_68 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Nun, .Nun, .Yod],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Mem, .Gimel, .Vav, .Resh, .Vav, .Tav, .Yod],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 33 ∧ verseTotal .Hebrew v1_68 = 2483 := ⟨rfl, rfl⟩

/-- Psalms 34:6 (Pym 27, 872). -/
def v1_69 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Tet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .He, .Resh, .Vav],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Het, .Pe, .Resh, .Vav]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 27 ∧ verseTotal .Hebrew v1_69 = 872 := ⟨rfl, rfl⟩

/-- Psalms 34:7 (Pym 32, 2090). -/
def v1_70 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Ayin, .Nun, .Yod],
    [.Qof, .Resh, .Alef],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Ayin],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .Vav, .Tav, .Yod, .Vav],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Vav]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 32 ∧ verseTotal .Hebrew v1_70 = 2090 := ⟨rfl, rfl⟩

/-- Psalms 34:8 (Pym 27, 695). -/
def v1_71 : VerseOf .Hebrew := [
    [.Het, .Nun, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Yod, .Resh, .Alef, .Yod, .Vav],
    [.Vav, .Yod, .Het, .Lamed, .Tsadi, .MemFinal]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 27 ∧ verseTotal .Hebrew v1_71 = 695 := ⟨rfl, rfl⟩

/-- Psalms 34:9 (Pym 31, 1223). -/
def v1_72 : VerseOf .Hebrew := [
    [.Tet, .Ayin, .Mem, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Gimel, .Bet, .Resh],
    [.Yod, .Het, .Samekh, .He],
    [.Bet, .Vav]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 31 ∧ verseTotal .Hebrew v1_72 = 1223 := ⟨rfl, rfl⟩

/-- Psalms 34:10 (Pym 31, 1726). -/
def v1_73 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Shin, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Samekh, .Vav, .Resh],
    [.Lamed, .Yod, .Resh, .Alef, .Yod, .Vav]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 31 ∧ verseTotal .Hebrew v1_73 = 1726 := ⟨rfl, rfl⟩

/-- Psalms 34:11 (Pym 35, 2078). -/
def v1_74 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Resh, .Shin, .Vav],
    [.Vav, .Resh, .Ayin, .Bet, .Vav],
    [.Vav, .Dalet, .Resh, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Het, .Samekh, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 35 ∧ verseTotal .Hebrew v1_74 = 2078 := ⟨rfl, rfl⟩

/-- Psalms 34:12 (Pym 27, 1386). -/
def v1_75 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Mem, .Dalet, .Kaf, .MemFinal]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 27 ∧ verseTotal .Hebrew v1_75 = 1386 := ⟨rfl, rfl⟩

/-- Psalms 34:13 (Pym 29, 1379). -/
def v1_76 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Het, .Pe, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Alef, .He, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 29 ∧ verseTotal .Hebrew v1_76 = 1379 := ⟨rfl, rfl⟩

/-- Psalms 34:14 (Pym 25, 2403). -/
def v1_77 : VerseOf .Hebrew := [
    [.Nun, .Tsadi, .Resh],
    [.Lamed, .Shin, .Vav, .Nun, .KafFinal],
    [.Mem, .Resh, .Ayin],
    [.Vav, .Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 25 ∧ verseTotal .Hebrew v1_77 = 2403 := ⟨rfl, rfl⟩

/-- Psalms 34:15 (Pym 26, 2053). -/
def v1_78 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Resh],
    [.Mem, .Resh, .Ayin],
    [.Vav, .Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet],
    [.Bet, .Qof, .Shin],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Resh, .Dalet, .Pe, .He, .Vav]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 26 ∧ verseTotal .Hebrew v1_78 = 2053 := ⟨rfl, rfl⟩

/-- Psalms 34:16 (Pym 29, 1378). -/
def v1_79 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Vav, .Ayin, .Tav, .MemFinal]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 29 ∧ verseTotal .Hebrew v1_79 = 1378 := ⟨rfl, rfl⟩

/-- Psalms 34:17 (Pym 27, 2081). -/
def v1_80 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Shin, .Yod],
    [.Resh, .Ayin],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Zayin, .Kaf, .Resh, .MemFinal]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 27 ∧ verseTotal .Hebrew v1_80 = 2081 := ⟨rfl, rfl⟩

/-- Psalms 34:18 (Pym 26, 1715). -/
def v1_81 : VerseOf .Hebrew := [
    [.Tsadi, .Ayin, .Qof, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Ayin],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .Vav, .Tav, .MemFinal],
    [.He, .Tsadi, .Yod, .Lamed, .MemFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 26 ∧ verseTotal .Hebrew v1_81 = 1715 := ⟨rfl, rfl⟩

/-- Psalms 34:19 (Pym 31, 2010). -/
def v1_82 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Shin, .Bet, .Resh, .Yod],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Kaf, .Alef, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 31 ∧ verseTotal .Hebrew v1_82 = 2010 := ⟨rfl, rfl⟩

/-- Psalms 34:20 (Pym 27, 1846). -/
def v1_83 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Vav, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Mem, .Kaf, .Lamed, .MemFinal],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 27 ∧ verseTotal .Hebrew v1_83 = 1846 := ⟨rfl, rfl⟩

/-- Psalms 34:21 (Pym 26, 2309). -/
def v1_84 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Het, .Tav],
    [.Mem, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Bet, .Resh, .He]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 26 ∧ verseTotal .Hebrew v1_84 = 2309 := ⟨rfl, rfl⟩

/-- Psalms 34:22 (Pym 25, 3019). -/
def v1_85 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Vav, .Tav, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Resh, .Ayin, .He],
    [.Vav, .Shin, .Nun, .Alef, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Alef, .Shin, .Mem, .Vav]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 25 ∧ verseTotal .Hebrew v1_85 = 3019 := ⟨rfl, rfl⟩

/-- Psalms 34:23 (Pym 33, 1218). -/
def v1_86 : VerseOf .Hebrew := [
    [.Pe, .Vav, .Dalet, .He],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Pe, .Shin],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Shin, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Het, .Samekh, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 33 ∧ verseTotal .Hebrew v1_86 = 1218 := ⟨rfl, rfl⟩

/-- Psalms 35:1 (Pym 28, 1487). -/
def v1_87 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Resh, .Yod, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Yod, .Bet, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Het, .Mem, .Yod]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 28 ∧ verseTotal .Hebrew v1_87 = 1487 := ⟨rfl, rfl⟩

/-- Psalms 35:2 (Pym 22, 1210). -/
def v1_88 : VerseOf .Hebrew := [
    [.He, .Het, .Zayin, .Qof],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Tsadi, .Nun, .He],
    [.Vav, .Qof, .Vav, .Mem, .He],
    [.Bet, .Ayin, .Zayin, .Resh, .Tav, .Yod]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 22 ∧ verseTotal .Hebrew v1_88 = 1210 := ⟨rfl, rfl⟩

/-- Psalms 35:3 (Pym 37, 3645). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Qof],
    [.Het, .Nun, .Yod, .Tav],
    [.Vav, .Samekh, .Gimel, .Resh],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Resh, .Dalet, .Pe, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Pe, .Shin, .Yod],
    [.Yod, .Shin, .Ayin, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 37 ∧ verseTotal .Hebrew v1_89 = 3645 := ⟨rfl, rfl⟩

/-- Psalms 35:4 (Pym 41, 2926). -/
def v1_90 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Kaf, .Lamed, .Mem, .Vav],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Samekh, .Gimel, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Het, .Shin, .Bet, .Yod],
    [.Resh, .Ayin, .Tav, .Yod]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 41 ∧ verseTotal .Hebrew v1_90 = 2926 := ⟨rfl, rfl⟩

/-- Psalms 35:5 (Pym 27, 711). -/
def v1_91 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Mem, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Vav, .Het],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Vav, .Het, .He]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 27 ∧ verseTotal .Hebrew v1_91 = 711 := ⟨rfl, rfl⟩

/-- Psalms 35:6 (Pym 31, 1744). -/
def v1_92 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Het, .Lamed, .Qof, .Lamed, .Qof, .Vav, .Tav],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Dalet, .Pe, .MemFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 31 ∧ verseTotal .Hebrew v1_92 = 1744 := ⟨rfl, rfl⟩

/-- Psalms 35:7 (Pym 30, 2783). -/
def v1_93 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Tet, .Mem, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Shin, .Het, .Tav],
    [.Resh, .Shin, .Tav, .MemFinal],
    [.Het, .Nun, .MemFinal],
    [.Het, .Pe, .Resh, .Vav],
    [.Lamed, .Nun, .Pe, .Shin, .Yod]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 30 ∧ verseTotal .Hebrew v1_93 = 2783 := ⟨rfl, rfl⟩

/-- Psalms 35:8 (Pym 41, 3260). -/
def v1_94 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Vav, .Alef, .He, .Vav],
    [.Shin, .Vav, .Alef, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Resh, .Shin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tet, .Mem, .NunFinal],
    [.Tav, .Lamed, .Kaf, .Dalet, .Vav],
    [.Bet, .Shin, .Vav, .Alef, .He],
    [.Yod, .Pe, .Lamed],
    [.Bet, .He]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 41 ∧ verseTotal .Hebrew v1_94 = 3260 := ⟨rfl, rfl⟩

/-- Psalms 35:9 (Pym 25, 2721). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin, .Yod],
    [.Tav, .Gimel, .Yod, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Yod, .Shin],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .Vav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 25 ∧ verseTotal .Hebrew v1_95 = 2721 := ⟨rfl, rfl⟩

/-- Psalms 35:10 (Pym 54, 2412). -/
def v1_96 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.Tav, .Alef, .Mem, .Resh, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Ayin, .Nun, .Yod],
    [.Mem, .Het, .Zayin, .Qof],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Gimel, .Zayin, .Lamed, .Vav]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 54 ∧ verseTotal .Hebrew v1_96 = 2412 := ⟨rfl, rfl⟩

/-- Psalms 35:11 (Pym 29, 1837). -/
def v1_97 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Vav, .Mem, .Vav, .NunFinal],
    [.Ayin, .Dalet, .Yod],
    [.Het, .Mem, .Samekh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Yod, .Shin, .Alef, .Lamed, .Vav, .Nun, .Yod]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 29 ∧ verseTotal .Hebrew v1_97 = 1837 := ⟨rfl, rfl⟩

/-- Psalms 35:12 (Pym 26, 2377). -/
def v1_98 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Mem, .Vav, .Nun, .Yod],
    [.Resh, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Shin, .Kaf, .Vav, .Lamed],
    [.Lamed, .Nun, .Pe, .Shin, .Yod]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 26 ∧ verseTotal .Hebrew v1_98 = 2377 := ⟨rfl, rfl⟩

/-- Psalms 35:13 (Pym 46, 4281). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Het, .Lamed, .Vav, .Tav, .MemFinal],
    [.Lamed, .Bet, .Vav, .Shin, .Yod],
    [.Shin, .Qof],
    [.Ayin, .Nun, .Yod, .Tav, .Yod],
    [.Bet, .Tsadi, .Vav, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Het, .Yod, .Qof, .Yod],
    [.Tav, .Shin, .Vav, .Bet]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 46 ∧ verseTotal .Hebrew v1_99 = 4281 := ⟨rfl, rfl⟩

/-- Psalms 35:14 (Pym 29, 2351). -/
def v1_100 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Ayin],
    [.Kaf, .Alef, .Het],
    [.Lamed, .Yod],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Kaf, .Alef, .Bet, .Lamed],
    [.Alef, .MemFinal],
    [.Qof, .Dalet, .Resh],
    [.Shin, .Het, .Vav, .Tav, .Yod]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 29 ∧ verseTotal .Hebrew v1_100 = 2351 := ⟨rfl, rfl⟩

/-- Psalms 35:15 (Pym 46, 2186). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tsadi, .Lamed, .Ayin, .Yod],
    [.Shin, .Mem, .Het, .Vav],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .Kaf, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Qof, .Resh, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Mem, .Vav]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 46 ∧ verseTotal .Hebrew v1_101 = 2186 := ⟨rfl, rfl⟩

/-- Psalms 35:16 (Pym 24, 1206). -/
def v1_102 : VerseOf .Hebrew := [
    [.Bet, .Het, .Nun, .Pe, .Yod],
    [.Lamed, .Ayin, .Gimel, .Yod],
    [.Mem, .Ayin, .Vav, .Gimel],
    [.Het, .Resh, .Qof],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .Nun, .Yod, .Mem, .Vav]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 24 ∧ verseTotal .Hebrew v1_102 = 1206 := ⟨rfl, rfl⟩

/-- Psalms 35:17 (Pym 39, 2736). -/
def v1_103 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Mem, .He],
    [.Tav, .Resh, .Alef, .He],
    [.He, .Shin, .Yod, .Bet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Shin, .Alef, .Yod, .He, .MemFinal],
    [.Mem, .Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Yod, .Het, .Yod, .Dalet, .Tav, .Yod]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 39 ∧ verseTotal .Hebrew v1_103 = 2736 := ⟨rfl, rfl⟩

/-- Psalms 35:18 (Pym 22, 774). -/
def v1_104 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Qof, .He, .Lamed],
    [.Resh, .Bet],
    [.Bet, .Ayin, .MemFinal],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Alef, .He, .Lamed, .Lamed, .KafFinal]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 22 ∧ verseTotal .Hebrew v1_104 = 774 := ⟨rfl, rfl⟩

/-- Psalms 35:19 (Pym 31, 2053). -/
def v1_105 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Yod, .Bet, .Yod],
    [.Shin, .Qof, .Resh],
    [.Shin, .Nun, .Alef, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Yod, .Qof, .Resh, .Tsadi, .Vav],
    [.Ayin, .Yod, .NunFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 31 ∧ verseTotal .Hebrew v1_105 = 2053 := ⟨rfl, rfl⟩

/-- Psalms 35:20 (Pym 38, 2617). -/
def v1_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Gimel, .Ayin, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Resh, .Mem, .Vav, .Tav],
    [.Yod, .Het, .Shin, .Bet, .Vav, .NunFinal]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 38 ∧ verseTotal .Hebrew v1_106 = 2617 := ⟨rfl, rfl⟩

/-- Psalms 35:21 (Pym 34, 1564). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Het, .Yod, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Pe, .Yod, .He, .MemFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Het],
    [.He, .Alef, .Het],
    [.Resh, .Alef, .Tav, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 34 ∧ verseTotal .Hebrew v1_107 = 1564 := ⟨rfl, rfl⟩

/-- Psalms 35:22 (Pym 29, 2525). -/
def v1_108 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Het, .Resh, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 29 ∧ verseTotal .Hebrew v1_108 = 2525 := ⟨rfl, rfl⟩

/-- Psalms 35:23 (Pym 31, 1344). -/
def v1_109 : VerseOf .Hebrew := [
    [.He, .Ayin, .Yod, .Resh, .He],
    [.Vav, .He, .Qof, .Yod, .Tsadi, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Resh, .Yod, .Bet, .Yod]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 31 ∧ verseTotal .Hebrew v1_109 = 1344 := ⟨rfl, rfl⟩

/-- Psalms 35:24 (Pym 28, 1196). -/
def v1_110 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tet, .Nun, .Yod],
    [.Kaf, .Tsadi, .Dalet, .Qof, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Lamed, .Yod]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 28 ∧ verseTotal .Hebrew v1_110 = 1196 := ⟨rfl, rfl⟩

/-- Psalms 35:25 (Pym 33, 1319). -/
def v1_111 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.He, .Alef, .Het],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Lamed, .Ayin, .Nun, .Vav, .He, .Vav]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 33 ∧ verseTotal .Hebrew v1_111 = 1319 := ⟨rfl, rfl⟩

/-- Psalms 35:26 (Pym 46, 3097). -/
def v1_112 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Shin, .Mem, .Het, .Yod],
    [.Resh, .Ayin, .Tav, .Yod],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Bet, .Shin, .Tav],
    [.Vav, .Kaf, .Lamed, .Mem, .He],
    [.He, .Mem, .Gimel, .Dalet, .Yod, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 46 ∧ verseTotal .Hebrew v1_112 = 3097 := ⟨rfl, rfl⟩

/-- Psalms 35:27 (Pym 48, 2459). -/
def v1_113 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Pe, .TsadiFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 48 ∧ verseTotal .Hebrew v1_113 = 2459 := ⟨rfl, rfl⟩

/-- Psalms 35:28 (Pym 25, 1995). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Tav, .He, .Gimel, .He],
    [.Tsadi, .Dalet, .Qof, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Tav, .He, .Lamed, .Tav, .KafFinal]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 25 ∧ verseTotal .Hebrew v1_114 = 1995 := ⟨rfl, rfl⟩

/-- Psalms 36:1 (Pym 17, 394). -/
def v1_115 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 17 ∧ verseTotal .Hebrew v1_115 = 394 := ⟨rfl, rfl⟩

/-- Psalms 36:2 (Pym 37, 1959). -/
def v1_116 : VerseOf .Hebrew := [
    [.Nun, .Alef, .MemFinal],
    [.Pe, .Shin, .Ayin],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Bet, .Qof, .Resh, .Bet],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Pe, .Het, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 37 ∧ verseTotal .Hebrew v1_116 = 1959 := ⟨rfl, rfl⟩

/-- Psalms 36:3 (Pym 29, 1052). -/
def v1_117 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Het, .Lamed, .Yod, .Qof],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.Ayin, .Vav, .Nun, .Vav],
    [.Lamed, .Shin, .Nun, .Alef]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 29 ∧ verseTotal .Hebrew v1_117 = 1052 := ⟨rfl, rfl⟩

/-- Psalms 36:4 (Pym 30, 1163). -/
def v1_118 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Pe, .Yod, .Vav],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Mem, .Resh, .Mem, .He],
    [.Het, .Dalet, .Lamed],
    [.Lamed, .He, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 30 ∧ verseTotal .Hebrew v1_118 = 1163 := ⟨rfl, rfl⟩

/-- Psalms 36:5 (Pym 37, 2141). -/
def v1_119 : VerseOf .Hebrew := [
    [.Alef, .Vav, .NunFinal],
    [.Yod, .Het, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Resh, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Alef, .Samekh]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 37 ∧ verseTotal .Hebrew v1_119 = 2141 := ⟨rfl, rfl⟩

/-- Psalms 36:6 (Pym 27, 1564). -/
def v1_120 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Shin, .Mem, .Yod, .MemFinal],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.Shin, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 27 ∧ verseTotal .Hebrew v1_120 = 1564 := ⟨rfl, rfl⟩

/-- Psalms 36:7 (Pym 41, 3102). -/
def v1_121 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Kaf, .He, .Resh, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .KafFinal],
    [.Tav, .He, .Vav, .MemFinal],
    [.Resh, .Bet, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Tav, .Vav, .Shin, .Yod, .Ayin],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 41 ∧ verseTotal .Hebrew v1_121 = 3102 := ⟨rfl, rfl⟩

/-- Psalms 36:8 (Pym 35, 1092). -/
def v1_122 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Qof, .Resh],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Tsadi, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod, .KafFinal],
    [.Yod, .Het, .Samekh, .Yod, .Vav, .NunFinal]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 35 ∧ verseTotal .Hebrew v1_122 = 1092 := ⟨rfl, rfl⟩

/-- Psalms 36:9 (Pym 26, 2190). -/
def v1_123 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Vav, .Yod, .NunFinal],
    [.Mem, .Dalet, .Shin, .NunFinal],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Nun, .Het, .Lamed],
    [.Ayin, .Dalet, .Nun, .Yod, .KafFinal],
    [.Tav, .Shin, .Qof, .MemFinal]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 26 ∧ verseTotal .Hebrew v1_123 = 2190 := ⟨rfl, rfl⟩

/-- Psalms 36:10 (Pym 25, 1266). -/
def v1_124 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Qof, .Vav, .Resh],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav, .Resh, .KafFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Vav, .Resh]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 25 ∧ verseTotal .Hebrew v1_124 = 1266 := ⟨rfl, rfl⟩

/-- Psalms 36:11 (Pym 26, 1798). -/
def v1_125 : VerseOf .Hebrew := [
    [.Mem, .Shin, .KafFinal],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Lamed, .Yod, .Dalet, .Ayin, .Yod, .KafFinal],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 26 ∧ verseTotal .Hebrew v1_125 = 1798 := ⟨rfl, rfl⟩

/-- Psalms 36:12 (Pym 30, 1933). -/
def v1_126 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Nun, .Yod],
    [.Resh, .Gimel, .Lamed],
    [.Gimel, .Alef, .Vav, .He],
    [.Vav, .Yod, .Dalet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Dalet, .Nun, .Yod]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 30 ∧ verseTotal .Hebrew v1_126 = 1933 := ⟨rfl, rfl⟩

/-- Psalms 36:13 (Pym 26, 1020). -/
def v1_127 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Dalet, .Het, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Qof, .Vav, .MemFinal]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 26 ∧ verseTotal .Hebrew v1_127 = 1020 := ⟨rfl, rfl⟩

/-- Psalms 37:1 (Pym 30, 2520). -/
def v1_128 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Het, .Resh],
    [.Bet, .Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Nun, .Alef],
    [.Bet, .Ayin, .Shin, .Yod],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 30 ∧ verseTotal .Hebrew v1_128 = 2520 := ⟨rfl, rfl⟩

/-- Psalms 37:2 (Pym 29, 1439). -/
def v1_129 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Het, .Tsadi, .Yod, .Resh],
    [.Mem, .He, .Resh, .He],
    [.Yod, .Mem, .Lamed, .Vav],
    [.Vav, .Kaf, .Yod, .Resh, .Qof],
    [.Dalet, .Shin, .Alef],
    [.Yod, .Bet, .Vav, .Lamed, .Vav, .NunFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 29 ∧ verseTotal .Hebrew v1_129 = 1439 := ⟨rfl, rfl⟩

/-- Psalms 37:3 (Pym 30, 1489). -/
def v1_130 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet],
    [.Shin, .Kaf, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Ayin, .He],
    [.Alef, .Mem, .Vav, .Nun, .He]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 30 ∧ verseTotal .Hebrew v1_130 = 1489 := ⟨rfl, rfl⟩

/-- Psalms 37:4 (Pym 26, 1999). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Ayin, .Nun, .Gimel],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .Alef, .Lamed, .Tav],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 26 ∧ verseTotal .Hebrew v1_131 = 1999 := ⟨rfl, rfl⟩

/-- Psalms 37:5 (Pym 29, 953). -/
def v1_132 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Bet, .Tet, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 29 ∧ verseTotal .Hebrew v1_132 = 953 := ⟨rfl, rfl⟩

/-- Psalms 37:6 (Pym 26, 1379). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Kaf, .Alef, .Vav, .Resh],
    [.Tsadi, .Dalet, .Qof, .KafFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .KafFinal],
    [.Kaf, .Tsadi, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 26 ∧ verseTotal .Hebrew v1_133 = 1379 := ⟨rfl, rfl⟩

/-- Psalms 37:7 (Pym 45, 3257). -/
def v1_134 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Tav, .Het, .Vav, .Lamed, .Lamed],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Het, .Resh],
    [.Bet, .Mem, .Tsadi, .Lamed, .Yod, .Het],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Bet, .Alef, .Yod, .Shin],
    [.Ayin, .Shin, .He],
    [.Mem, .Zayin, .Mem, .Vav, .Tav]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 45 ∧ verseTotal .Hebrew v1_134 = 3257 := ⟨rfl, rfl⟩

/-- Psalms 37:8 (Pym 25, 1909). -/
def v1_135 : VerseOf .Hebrew := [
    [.He, .Resh, .PeFinal],
    [.Mem, .Alef, .PeFinal],
    [.Vav, .Ayin, .Zayin, .Bet],
    [.Het, .Mem, .He],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Het, .Resh],
    [.Alef, .KafFinal],
    [.Lamed, .He, .Resh, .Ayin]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 25 ∧ verseTotal .Hebrew v1_135 = 1909 := ⟨rfl, rfl⟩

/-- Psalms 37:9 (Pym 32, 2091). -/
def v1_136 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Yod, .Kaf, .Resh, .Tav, .Vav, .NunFinal],
    [.Vav, .Qof, .Vav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .He],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 32 ∧ verseTotal .Hebrew v1_136 = 2091 := ⟨rfl, rfl⟩

/-- Psalms 37:10 (Pym 35, 2176). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Resh, .Shin, .Ayin],
    [.Vav, .He, .Tav, .Bet, .Vav, .Nun, .Nun, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 35 ∧ verseTotal .Hebrew v1_137 = 2176 := ⟨rfl, rfl⟩

/-- Psalms 37:11 (Pym 29, 2217). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Tav, .Ayin, .Nun, .Gimel, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Bet],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 29 ∧ verseTotal .Hebrew v1_138 = 2217 := ⟨rfl, rfl⟩

/-- Psalms 37:12 (Pym 23, 1687). -/
def v1_139 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Het, .Resh, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .Vav]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 23 ∧ verseTotal .Hebrew v1_139 = 1687 := ⟨rfl, rfl⟩

/-- Psalms 37:13 (Pym 24, 860). -/
def v1_140 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Shin, .Het, .Qof],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef],
    [.Yod, .Vav, .Mem, .Vav]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 24 ∧ verseTotal .Hebrew v1_140 = 860 := ⟨rfl, rfl⟩

/-- Psalms 37:14 (Pym 47, 3559). -/
def v1_141 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Pe, .Tav, .Het, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .Kaf, .Vav],
    [.Qof, .Shin, .Tav, .MemFinal],
    [.Lamed, .He, .Pe, .Yod, .Lamed],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Lamed, .Tet, .Bet, .Vav, .Het],
    [.Yod, .Shin, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 47 ∧ verseTotal .Hebrew v1_141 = 3559 := ⟨rfl, rfl⟩

/-- Psalms 37:15 (Pym 25, 2942). -/
def v1_142 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.Vav, .Qof, .Shin, .Tav, .Vav, .Tav, .MemFinal],
    [.Tav, .Shin, .Bet, .Resh, .Nun, .He]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 25 ∧ verseTotal .Hebrew v1_142 = 2942 := ⟨rfl, rfl⟩

/-- Psalms 37:16 (Pym 25, 1383). -/
def v1_143 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Mem, .Ayin, .Tet],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .He, .Mem, .Vav, .NunFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 25 ∧ verseTotal .Hebrew v1_143 = 1383 := ⟨rfl, rfl⟩

/-- Psalms 37:17 (Pym 34, 2708). -/
def v1_144 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .Resh, .Vav, .Ayin, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet, .Resh, .Nun, .He],
    [.Vav, .Samekh, .Vav, .Mem, .KafFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 34 ∧ verseTotal .Hebrew v1_144 = 2708 := ⟨rfl, rfl⟩

/-- Psalms 37:18 (Pym 31, 1836). -/
def v1_145 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Mem, .Yod],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 31 ∧ verseTotal .Hebrew v1_145 = 1836 := ⟨rfl, rfl⟩

/-- Psalms 37:19 (Pym 27, 1880). -/
def v1_146 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.Bet, .Ayin, .Tav],
    [.Resh, .Ayin, .He],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Resh, .Ayin, .Bet, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 27 ∧ verseTotal .Hebrew v1_146 = 1880 := ⟨rfl, rfl⟩

/-- Psalms 37:20 (Pym 39, 1862). -/
def v1_147 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .Bet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod, .Qof, .Resh],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Bet, .Ayin, .Shin, .NunFinal],
    [.Kaf, .Lamed, .Vav]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 39 ∧ verseTotal .Hebrew v1_147 = 1862 := ⟨rfl, rfl⟩

/-- Psalms 37:21 (Pym 27, 1864). -/
def v1_148 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .He],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Het, .Vav, .Nun, .NunFinal],
    [.Vav, .Nun, .Vav, .Tav, .NunFinal]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 27 ∧ verseTotal .Hebrew v1_148 = 1864 := ⟨rfl, rfl⟩

/-- Psalms 37:22 (Pym 28, 1983). -/
def v1_149 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Bet, .Resh, .Kaf, .Yod, .Vav],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Qof, .Lamed, .Lamed, .Yod, .Vav],
    [.Yod, .Kaf, .Resh, .Tav, .Vav]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 28 ∧ verseTotal .Hebrew v1_149 = 1983 := ⟨rfl, rfl⟩

/-- Psalms 37:23 (Pym 27, 1041). -/
def v1_150 : VerseOf .Hebrew := [
    [.Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Ayin, .Dalet, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Kaf, .Vav, .Nun, .Nun, .Vav],
    [.Vav, .Dalet, .Resh, .Kaf, .Vav],
    [.Yod, .Het, .Pe, .TsadiFinal]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 27 ∧ verseTotal .Hebrew v1_150 = 1041 := ⟨rfl, rfl⟩

/-- Psalms 37:24 (Pym 24, 438). -/
def v1_151 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Pe, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Tet, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Vav, .Mem, .KafFinal],
    [.Yod, .Dalet, .Vav]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 24 ∧ verseTotal .Hebrew v1_151 = 438 := ⟨rfl, rfl⟩

/-- Psalms 37:25 (Pym 43, 3165). -/
def v1_152 : VerseOf .Hebrew := [
    [.Nun, .Ayin, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Gimel, .MemFinal],
    [.Zayin, .Qof, .Nun, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Nun, .Ayin, .Zayin, .Bet],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Mem, .Bet, .Qof, .Shin],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 43 ∧ verseTotal .Hebrew v1_152 = 3165 := ⟨rfl, rfl⟩

/-- Psalms 37:26 (Pym 25, 858). -/
def v1_153 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Het, .Vav, .Nun, .NunFinal],
    [.Vav, .Mem, .Lamed, .Vav, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Bet, .Resh, .Kaf, .He]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 25 ∧ verseTotal .Hebrew v1_153 = 858 := ⟨rfl, rfl⟩

/-- Psalms 37:27 (Pym 22, 1526). -/
def v1_154 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Resh],
    [.Mem, .Resh, .Ayin],
    [.Vav, .Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet],
    [.Vav, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 22 ∧ verseTotal .Hebrew v1_154 = 1526 := ⟨rfl, rfl⟩

/-- Psalms 37:28 (Pym 51, 3463). -/
def v1_155 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Bet],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Nun, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Tav]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 51 ∧ verseTotal .Hebrew v1_155 = 3463 := ⟨rfl, rfl⟩

/-- Psalms 37:29 (Pym 27, 1682). -/
def v1_156 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Lamed, .Ayin, .Dalet],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 27 ∧ verseTotal .Hebrew v1_156 = 1682 := ⟨rfl, rfl⟩

/-- Psalms 37:30 (Pym 28, 1823). -/
def v1_157 : VerseOf .Hebrew := [
    [.Pe, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .He, .Gimel, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 28 ∧ verseTotal .Hebrew v1_157 = 1823 := ⟨rfl, rfl⟩

/-- Psalms 37:31 (Pym 24, 2160). -/
def v1_158 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh, .Yod, .Vav]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 24 ∧ verseTotal .Hebrew v1_158 = 2160 := ⟨rfl, rfl⟩

/-- Psalms 37:32 (Pym 23, 1924). -/
def v1_159 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Pe, .He],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Mem, .Bet, .Qof, .Shin],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Vav]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 23 ∧ verseTotal .Hebrew v1_159 = 1924 := ⟨rfl, rfl⟩

/-- Psalms 37:33 (Pym 32, 1309). -/
def v1_160 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.Bet, .He, .Shin, .Pe, .Tet, .Vav]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 32 ∧ verseTotal .Hebrew v1_160 = 1309 := ⟨rfl, rfl⟩

/-- Psalms 37:34 (Pym 45, 4340). -/
def v1_161 : VerseOf .Hebrew := [
    [.Qof, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Mem, .Resh],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Yod, .Resh, .Vav, .Mem, .Mem, .KafFinal],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .He, .Kaf, .Resh, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 45 ∧ verseTotal .Hebrew v1_161 = 4340 := ⟨rfl, rfl⟩

/-- Psalms 37:35 (Pym 27, 2888). -/
def v1_162 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Resh, .Yod, .TsadiFinal],
    [.Vav, .Mem, .Tav, .Ayin, .Resh, .He],
    [.Kaf, .Alef, .Zayin, .Resh, .Het],
    [.Resh, .Ayin, .Nun, .NunFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 27 ∧ verseTotal .Hebrew v1_162 = 2888 := ⟨rfl, rfl⟩

/-- Psalms 37:36 (Pym 28, 1109). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Qof, .Shin, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 28 ∧ verseTotal .Hebrew v1_163 = 1109 := ⟨rfl, rfl⟩

/-- Psalms 37:37 (Pym 27, 3068). -/
def v1_164 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Tav, .MemFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Yod, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 27 ∧ verseTotal .Hebrew v1_164 = 3068 := ⟨rfl, rfl⟩

/-- Psalms 37:38 (Pym 30, 2848). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Dalet, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Tav, .He]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 30 ∧ verseTotal .Hebrew v1_165 = 2848 := ⟨rfl, rfl⟩

/-- Psalms 37:39 (Pym 28, 2432). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Vav, .Ayin, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Vav, .Zayin, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Tsadi, .Resh, .He]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 28 ∧ verseTotal .Hebrew v1_166 = 2432 := ⟨rfl, rfl⟩

/-- Psalms 37:40 (Pym 41, 1917). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Pe, .Lamed, .Tet, .MemFinal],
    [.Yod, .Pe, .Lamed, .Tet, .MemFinal],
    [.Mem, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Samekh, .Vav],
    [.Bet, .Vav]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 41 ∧ verseTotal .Hebrew v1_167 = 1917 := ⟨rfl, rfl⟩

/-- Psalms 38:1 (Pym 15, 609). -/
def v1_168 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .He, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 15 ∧ verseTotal .Hebrew v1_168 = 609 := ⟨rfl, rfl⟩

/-- Psalms 38:2 (Pym 30, 2059). -/
def v1_169 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Qof, .Tsadi, .Pe, .KafFinal],
    [.Tav, .Vav, .Kaf, .Yod, .Het, .Nun, .Yod],
    [.Vav, .Bet, .Het, .Mem, .Tav, .KafFinal],
    [.Tav, .Yod, .Samekh, .Resh, .Nun, .Yod]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 30 ∧ verseTotal .Hebrew v1_169 = 2059 := ⟨rfl, rfl⟩

/-- Psalms 38:3 (Pym 23, 1642). -/
def v1_170 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Tsadi, .Yod, .KafFinal],
    [.Nun, .Het, .Tav, .Vav],
    [.Bet, .Yod],
    [.Vav, .Tav, .Nun, .Het, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 23 ∧ verseTotal .Hebrew v1_170 = 1642 := ⟨rfl, rfl⟩

/-- Psalms 38:4 (Pym 40, 2629). -/
def v1_171 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Tav, .MemFinal],
    [.Bet, .Bet, .Shin, .Resh, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Zayin, .Ayin, .Mem, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Ayin, .Tsadi, .Mem, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Yod]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 40 ∧ verseTotal .Hebrew v1_171 = 2629 := ⟨rfl, rfl⟩

/-- Psalms 38:5 (Pym 31, 1924). -/
def v1_172 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Nun, .Tav, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Kaf, .Mem, .Shin, .Alef],
    [.Kaf, .Bet, .Dalet],
    [.Yod, .Kaf, .Bet, .Dalet, .Vav],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 31 ∧ verseTotal .Hebrew v1_172 = 1924 := ⟨rfl, rfl⟩

/-- Psalms 38:6 (Pym 25, 1773). -/
def v1_173 : VerseOf .Hebrew := [
    [.He, .Bet, .Alef, .Yod, .Shin, .Vav],
    [.Nun, .Mem, .Qof, .Vav],
    [.Het, .Bet, .Vav, .Resh, .Tav, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Lamed, .Tav, .Yod]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 25 ∧ verseTotal .Hebrew v1_173 = 1773 := ⟨rfl, rfl⟩

/-- Psalms 38:7 (Pym 29, 2263). -/
def v1_174 : VerseOf .Hebrew := [
    [.Nun, .Ayin, .Vav, .Yod, .Tav, .Yod],
    [.Shin, .Het, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Qof, .Dalet, .Resh],
    [.He, .Lamed, .Kaf, .Tav, .Yod]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 29 ∧ verseTotal .Hebrew v1_174 = 2263 := ⟨rfl, rfl⟩

/-- Psalms 38:8 (Pym 26, 1473). -/
def v1_175 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Samekh, .Lamed, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Nun, .Qof, .Lamed, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tav, .MemFinal],
    [.Bet, .Bet, .Shin, .Resh, .Yod]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 26 ∧ verseTotal .Hebrew v1_175 = 1473 := ⟨rfl, rfl⟩

/-- Psalms 38:9 (Pym 32, 2465). -/
def v1_176 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Vav, .Gimel, .Vav, .Tav, .Yod],
    [.Vav, .Nun, .Dalet, .Kaf, .Yod, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Shin, .Alef, .Gimel, .Tav, .Yod],
    [.Mem, .Nun, .He, .Mem, .Tav],
    [.Lamed, .Bet, .Yod]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 32 ∧ verseTotal .Hebrew v1_176 = 2465 := ⟨rfl, rfl⟩

/-- Psalms 38:10 (Pym 31, 2330). -/
def v1_177 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Gimel, .Dalet, .KafFinal],
    [.Kaf, .Lamed],
    [.Tav, .Alef, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Het, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Tav, .Resh, .He]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 31 ∧ verseTotal .Hebrew v1_177 = 2330 := ⟨rfl, rfl⟩

/-- Psalms 38:11 (Pym 34, 1608). -/
def v1_178 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Yod],
    [.Samekh, .Het, .Resh, .Het, .Resh],
    [.Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Kaf, .Het, .Yod],
    [.Vav, .Alef, .Vav, .Resh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .Yod]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 34 ∧ verseTotal .Hebrew v1_178 = 1608 := ⟨rfl, rfl⟩

/-- Psalms 38:12 (Pym 35, 1456). -/
def v1_179 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Yod],
    [.Vav, .Resh, .Ayin, .Yod],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Nun, .Gimel, .Ayin, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Qof, .Resh, .Vav, .Bet, .Yod],
    [.Mem, .Resh, .Het, .Qof],
    [.Ayin, .Mem, .Dalet, .Vav]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 35 ∧ verseTotal .Hebrew v1_179 = 1456 := ⟨rfl, rfl⟩

/-- Psalms 38:13 (Pym 48, 4020). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Qof, .Shin, .Vav],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Dalet, .Resh, .Shin, .Yod],
    [.Resh, .Ayin, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Vav],
    [.He, .Vav, .Vav, .Tav],
    [.Vav, .Mem, .Resh, .Mem, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .He, .Gimel, .Vav]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 48 ∧ verseTotal .Hebrew v1_180 = 4020 := ⟨rfl, rfl⟩

/-- Psalms 38:14 (Pym 28, 1759). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Het, .Resh, .Shin],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Vav, .Kaf, .Alef, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.Pe, .Yod, .Vav]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 28 ∧ verseTotal .Hebrew v1_181 = 1759 := ⟨rfl, rfl⟩

/-- Psalms 38:15 (Pym 30, 2300). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Pe, .Yod, .Vav],
    [.Tav, .Vav, .Kaf, .Het, .Vav, .Tav]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 30 ∧ verseTotal .Hebrew v1_182 = 2300 := ⟨rfl, rfl⟩

/-- Psalms 38:16 (Pym 29, 1607). -/
def v1_183 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Het, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Ayin, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 29 ∧ verseTotal .Hebrew v1_183 = 1607 := ⟨rfl, rfl⟩

/-- Psalms 38:17 (Pym 33, 1683). -/
def v1_184 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Pe, .NunFinal],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Mem, .Vav, .Tet],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.He, .Gimel, .Dalet, .Yod, .Lamed, .Vav]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 33 ∧ verseTotal .Hebrew v1_184 = 1683 := ⟨rfl, rfl⟩

/-- Psalms 38:18 (Pym 28, 1043). -/
def v1_185 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Tsadi, .Lamed, .Ayin],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Vav, .Mem, .Kaf, .Alef, .Vav, .Bet, .Yod],
    [.Nun, .Gimel, .Dalet, .Yod],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 28 ∧ verseTotal .Hebrew v1_185 = 1043 := ⟨rfl, rfl⟩

/-- Psalms 38:19 (Pym 20, 661). -/
def v1_186 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Nun, .Yod],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Alef, .Dalet, .Alef, .Gimel],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Yod]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 20 ∧ verseTotal .Hebrew v1_186 = 661 := ⟨rfl, rfl⟩

/-- Psalms 38:20 (Pym 24, 1478). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Bet, .Yod],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Shin, .Nun, .Alef, .Yod],
    [.Shin, .Qof, .Resh]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 24 ∧ verseTotal .Hebrew v1_187 = 1478 := ⟨rfl, rfl⟩

/-- Psalms 38:21 (Pym 34, 3091). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Lamed, .Mem, .Yod],
    [.Resh, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Yod, .Shin, .Tet, .Nun, .Vav, .Nun, .Yod],
    [.Tav, .Het, .Tav],
    [.Resh, .Dalet, .Vav, .Pe, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 34 ∧ verseTotal .Hebrew v1_188 = 3091 := ⟨rfl, rfl⟩

/-- Psalms 38:22 (Pym 26, 1521). -/
def v1_189 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 26 ∧ verseTotal .Hebrew v1_189 = 1521 := ⟨rfl, rfl⟩

/-- Psalms 38:23 (Pym 20, 2287). -/
def v1_190 : VerseOf .Hebrew := [
    [.Het, .Vav, .Shin, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tav, .Shin, .Vav, .Ayin, .Tav, .Yod]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 20 ∧ verseTotal .Hebrew v1_190 = 2287 := ⟨rfl, rfl⟩

/-- Psalms 39:1 (Pym 21, 1065). -/
def v1_191 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Yod, .Dalet, .Yod, .Tav, .Vav, .NunFinal],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 21 ∧ verseTotal .Hebrew v1_191 = 1065 := ⟨rfl, rfl⟩

/-- Psalms 39:2 (Pym 49, 3456). -/
def v1_192 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Shin, .Mem, .Resh, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Mem, .Het, .Tet, .Vav, .Alef],
    [.Bet, .Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Alef, .Shin, .Mem, .Resh, .He],
    [.Lamed, .Pe, .Yod],
    [.Mem, .Het, .Samekh, .Vav, .MemFinal],
    [.Bet, .Ayin, .Dalet],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 49 ∧ verseTotal .Hebrew v1_192 = 3456 := ⟨rfl, rfl⟩

/-- Psalms 39:3 (Pym 30, 1765). -/
def v1_193 : VerseOf .Hebrew := [
    [.Nun, .Alef, .Lamed, .Mem, .Tav, .Yod],
    [.Dalet, .Vav, .Mem, .Yod, .He],
    [.He, .Het, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .Tet, .Vav, .Bet],
    [.Vav, .Kaf, .Alef, .Bet, .Yod],
    [.Nun, .Ayin, .Kaf, .Resh]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 30 ∧ verseTotal .Hebrew v1_193 = 1765 := ⟨rfl, rfl⟩

/-- Psalms 39:4 (Pym 33, 2424). -/
def v1_194 : VerseOf .Hebrew := [
    [.Het, .MemFinal],
    [.Lamed, .Bet, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Bet, .He, .Gimel, .Yod, .Gimel, .Yod],
    [.Tav, .Bet, .Ayin, .Resh],
    [.Alef, .Shin],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Lamed, .Shin, .Vav, .Nun, .Yod]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 33 ∧ verseTotal .Hebrew v1_194 = 2424 := ⟨rfl, rfl⟩

/-- Psalms 39:5 (Pym 38, 1180). -/
def v1_195 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Tsadi, .Yod],
    [.Vav, .Mem, .Dalet, .Tav],
    [.Yod, .Mem, .Yod],
    [.Mem, .He],
    [.He, .Yod, .Alef],
    [.Alef, .Dalet, .Ayin, .He],
    [.Mem, .He],
    [.Het, .Dalet, .Lamed],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 38 ∧ verseTotal .Hebrew v1_195 = 1180 := ⟨rfl, rfl⟩

/-- Psalms 39:6 (Pym 46, 2134). -/
def v1_196 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Tet, .Pe, .Het, .Vav, .Tav],
    [.Nun, .Tav, .Tav, .He],
    [.Yod, .Mem, .Yod],
    [.Vav, .Het, .Lamed, .Dalet, .Yod],
    [.Kaf, .Alef, .Yod, .NunFinal],
    [.Nun, .Gimel, .Dalet, .KafFinal],
    [.Alef, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Bet, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Nun, .Tsadi, .Bet],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 46 ∧ verseTotal .Hebrew v1_196 = 2134 := ⟨rfl, rfl⟩

/-- Psalms 39:7 (Pym 41, 1792). -/
def v1_197 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Tsadi, .Lamed, .MemFinal],
    [.Yod, .Tav, .He, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .KafFinal],
    [.He, .Bet, .Lamed],
    [.Yod, .He, .Mem, .Yod, .Vav, .NunFinal],
    [.Yod, .Tsadi, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Yod],
    [.Alef, .Samekh, .Pe, .MemFinal]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 41 ∧ verseTotal .Hebrew v1_197 = 1792 := ⟨rfl, rfl⟩

/-- Psalms 39:8 (Pym 26, 2037). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .He],
    [.Qof, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tav, .Vav, .Het, .Lamed, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.He, .Yod, .Alef]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 26 ∧ verseTotal .Hebrew v1_198 = 2037 := ⟨rfl, rfl⟩

/-- Psalms 39:9 (Pym 28, 2356). -/
def v1_199 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Het, .Resh, .Pe, .Tav],
    [.Nun, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Yod, .Mem, .Nun, .Yod]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 28 ∧ verseTotal .Hebrew v1_199 = 2356 := ⟨rfl, rfl⟩

/-- Psalms 39:10 (Pym 23, 2357). -/
def v1_200 : VerseOf .Hebrew := [
    [.Nun, .Alef, .Lamed, .Mem, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Tav, .Het],
    [.Pe, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 23 ∧ verseTotal .Hebrew v1_200 = 2357 := ⟨rfl, rfl⟩

/-- Psalms 39:11 (Pym 27, 2166). -/
def v1_201 : VerseOf .Hebrew := [
    [.He, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Nun, .Gimel, .Ayin, .KafFinal],
    [.Mem, .Tav, .Gimel, .Resh, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Lamed, .Yod, .Tav, .Yod]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 27 ∧ verseTotal .Hebrew v1_201 = 2166 := ⟨rfl, rfl⟩

/-- Psalms 39:12 (Pym 44, 3257). -/
def v1_202 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Vav, .Kaf, .Het, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .NunFinal],
    [.Yod, .Samekh, .Resh, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Tav, .Mem, .Samekh],
    [.Kaf, .Ayin, .Shin],
    [.Het, .Mem, .Vav, .Dalet, .Vav],
    [.Alef, .KafFinal],
    [.He, .Bet, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 44 ∧ verseTotal .Hebrew v1_202 = 3257 := ⟨rfl, rfl⟩

/-- Psalms 39:13 (Pym 61, 5366). -/
def v1_203 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .He],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Alef, .Lamed],
    [.Dalet, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Het, .Resh, .Shin],
    [.Kaf, .Yod],
    [.Gimel, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Tav, .Vav, .Shin, .Bet],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Bet, .Vav, .Tav, .Yod]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 61 ∧ verseTotal .Hebrew v1_203 = 5366 := ⟨rfl, rfl⟩

/-- Psalms 39:14 (Pym 27, 1001). -/
def v1_204 : VerseOf .Hebrew := [
    [.He, .Shin, .Ayin],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Lamed, .Yod, .Gimel, .He],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Yod]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 27 ∧ verseTotal .Hebrew v1_204 = 1001 := ⟨rfl, rfl⟩

/-- Psalms 40:1 (Pym 14, 555). -/
def v1_205 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Mem, .Vav, .Resh]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 14 ∧ verseTotal .Hebrew v1_205 = 555 := ⟨rfl, rfl⟩

/-- Psalms 40:2 (Pym 28, 1941). -/
def v1_206 : VerseOf .Hebrew := [
    [.Qof, .Vav, .He],
    [.Qof, .Vav, .Yod, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tet],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Vav, .Ayin, .Tav, .Yod]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 28 ∧ verseTotal .Hebrew v1_206 = 1941 := ⟨rfl, rfl⟩

/-- Psalms 40:3 (Pym 43, 2216). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Nun, .Yod],
    [.Mem, .Bet, .Vav, .Resh],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Mem, .Tet, .Yod, .Tet],
    [.He, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Lamed, .Ayin],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Kaf, .Vav, .Nun, .NunFinal],
    [.Alef, .Shin, .Resh, .Yod]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 43 ∧ verseTotal .Hebrew v1_207 = 2216 := ⟨rfl, rfl⟩

/-- Psalms 40:4 (Pym 49, 2723). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .Pe, .Yod],
    [.Shin, .Yod, .Resh],
    [.Het, .Dalet, .Shin],
    [.Tav, .He, .Lamed, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Resh, .Alef, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Yod, .Bet, .Tet, .Het, .Vav],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 49 ∧ verseTotal .Hebrew v1_208 = 2723 := ⟨rfl, rfl⟩

/-- Psalms 40:5 (Pym 42, 2467). -/
def v1_209 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Gimel, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .Het, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.Resh, .He, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .Tet, .Yod],
    [.Kaf, .Zayin, .Bet]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 42 ∧ verseTotal .Hebrew v1_209 = 2467 := ⟨rfl, rfl⟩

/-- Psalms 40:6 (Pym 68, 4579). -/
def v1_210 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .KafFinal],
    [.Vav, .Mem, .Het, .Shin, .Bet, .Tav, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Resh, .KafFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Gimel, .Yod, .Dalet, .He],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 68 ∧ verseTotal .Hebrew v1_210 = 4579 := ⟨rfl, rfl⟩

/-- Psalms 40:7 (Pym 40, 2415). -/
def v1_211 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav],
    [.Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Resh, .Yod, .Tav],
    [.Lamed, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Het, .Tet, .Alef, .He],
    [.Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 40 ∧ verseTotal .Hebrew v1_211 = 2415 := ⟨rfl, rfl⟩

/-- Psalms 40:8 (Pym 29, 2485). -/
def v1_212 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.He, .Nun, .He],
    [.Bet, .Alef, .Tav, .Yod],
    [.Bet, .Mem, .Gimel, .Lamed, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 29 ∧ verseTotal .Hebrew v1_212 = 2485 := ⟨rfl, rfl⟩

/-- Psalms 40:9 (Pym 32, 3386). -/
def v1_213 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Tsadi, .Vav, .Nun, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Ayin, .Yod]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 32 ∧ verseTotal .Hebrew v1_213 = 3386 := ⟨rfl, rfl⟩

/-- Psalms 40:10 (Pym 38, 3294). -/
def v1_214 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Resh, .Tav, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Bet, .Qof, .He, .Lamed],
    [.Resh, .Bet],
    [.He, .Nun, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 38 ∧ verseTotal .Hebrew v1_214 = 3294 := ⟨rfl, rfl⟩

/-- Psalms 40:11 (Pym 59, 5384). -/
def v1_215 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Kaf, .Samekh, .Yod, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Vav, .Tav, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Het, .Dalet, .Tav, .Yod],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Lamed, .Qof, .He, .Lamed],
    [.Resh, .Bet]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 59 ∧ verseTotal .Hebrew v1_215 = 5384 := ⟨rfl, rfl⟩

/-- Psalms 40:12 (Pym 41, 2711). -/
def v1_216 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Lamed, .Alef],
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Tsadi, .Resh, .Vav, .Nun, .Yod]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 41 ∧ verseTotal .Hebrew v1_216 = 2711 := ⟨rfl, rfl⟩

/-- Psalms 40:13 (Pym 70, 5482). -/
def v1_217 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Pe, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Shin, .Yod, .Gimel, .Vav, .Nun, .Yod],
    [.Ayin, .Vav, .Nun, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Tav, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Mem, .Shin, .Ayin, .Resh, .Vav, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Ayin, .Zayin, .Bet, .Nun, .Yod]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 70 ∧ verseTotal .Hebrew v1_217 = 5482 := ⟨rfl, rfl⟩

/-- Psalms 40:14 (Pym 28, 1608). -/
def v1_218 : VerseOf .Hebrew := [
    [.Resh, .Tsadi, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Het, .Vav, .Shin, .He]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 28 ∧ verseTotal .Hebrew v1_218 = 1608 := ⟨rfl, rfl⟩

/-- Psalms 40:15 (Pym 50, 3397). -/
def v1_219 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Yod, .Het, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Samekh, .Pe, .Vav, .Tav, .He],
    [.Yod, .Samekh, .Gimel, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Kaf, .Lamed, .Mem, .Vav],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Resh, .Ayin, .Tav, .Yod]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 50 ∧ verseTotal .Hebrew v1_219 = 3397 := ⟨rfl, rfl⟩

/-- Psalms 40:16 (Pym 27, 1734). -/
def v1_220 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Qof, .Bet],
    [.Bet, .Shin, .Tav, .MemFinal],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.He, .Alef, .Het],
    [.He, .Alef, .Het]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 27 ∧ verseTotal .Hebrew v1_220 = 1734 := ⟨rfl, rfl⟩

/-- Psalms 40:17 (Pym 48, 3538). -/
def v1_221 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Yod, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .KafFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Bet, .Yod],
    [.Tav, .Shin, .Vav, .Ayin, .Tav, .KafFinal]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 48 ∧ verseTotal .Hebrew v1_221 = 3538 := ⟨rfl, rfl⟩

/-- Psalms 40:18 (Pym 47, 2651). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Het, .Shin, .Bet],
    [.Lamed, .Yod],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Vav, .Mem, .Pe, .Lamed, .Tet, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Het, .Resh]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 47 ∧ verseTotal .Hebrew v1_222 = 2651 := ⟨rfl, rfl⟩

/-- Psalms 41:1 (Pym 14, 555). -/
def v1_223 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 14 ∧ verseTotal .Hebrew v1_223 = 555 := ⟨rfl, rfl⟩

/-- Psalms 41:2 (Pym 30, 1435). -/
def v1_224 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Yod, .Mem, .Lamed, .Tet, .He, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 30 ∧ verseTotal .Hebrew v1_224 = 1435 := ⟨rfl, rfl⟩

/-- Psalms 41:3 (Pym 41, 2795). -/
def v1_225 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Mem, .Resh, .He, .Vav],
    [.Vav, .Yod, .Het, .Yod, .He, .Vav],
    [.Yod, .Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Nun, .He, .Vav],
    [.Bet, .Nun, .Pe, .Shin],
    [.Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 41 ∧ verseTotal .Hebrew v1_225 = 2795 := ⟨rfl, rfl⟩

/-- Psalms 41:4 (Pym 34, 1895). -/
def v1_226 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Ayin, .Dalet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Shin],
    [.Dalet, .Vav, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav],
    [.He, .Pe, .Kaf, .Tav],
    [.Bet, .Het, .Lamed, .Yod, .Vav]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 34 ∧ verseTotal .Hebrew v1_226 = 1895 := ⟨rfl, rfl⟩

/-- Psalms 41:5 (Pym 33, 2090). -/
def v1_227 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Nun, .Nun, .Yod],
    [.Resh, .Pe, .Alef, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 33 ∧ verseTotal .Hebrew v1_227 = 2090 := ⟨rfl, rfl⟩

/-- Psalms 41:6 (Pym 28, 1861). -/
def v1_228 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Resh, .Ayin],
    [.Lamed, .Yod],
    [.Mem, .Tav, .Yod],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Bet, .Dalet],
    [.Shin, .Mem, .Vav]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 28 ∧ verseTotal .Hebrew v1_228 = 1861 := ⟨rfl, rfl⟩

/-- Psalms 41:7 (Pym 40, 1994). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Alef],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Alef],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Lamed, .Bet, .Vav],
    [.Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Vav, .NunFinal],
    [.Lamed, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Het, .Vav, .TsadiFinal],
    [.Yod, .Dalet, .Bet, .Resh]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 40 ∧ verseTotal .Hebrew v1_229 = 1994 := ⟨rfl, rfl⟩

/-- Psalms 41:8 (Pym 31, 2048). -/
def v1_230 : VerseOf .Hebrew := [
    [.Yod, .Het, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Tav, .Lamed, .Het, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Nun, .Alef, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Het, .Shin, .Bet, .Vav],
    [.Resh, .Ayin, .He],
    [.Lamed, .Yod]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 31 ∧ verseTotal .Hebrew v1_230 = 2048 := ⟨rfl, rfl⟩

/-- Psalms 41:9 (Pym 32, 1764). -/
def v1_231 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Yod, .Tsadi, .Vav, .Qof],
    [.Bet, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .Qof, .Vav, .MemFinal]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 32 ∧ verseTotal .Hebrew v1_231 = 1764 := ⟨rfl, rfl⟩

/-- Psalms 41:10 (Pym 39, 2157). -/
def v1_232 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .Vav, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Bet, .Vav],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Het, .Mem, .Yod],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Qof, .Bet]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 39 ∧ verseTotal .Hebrew v1_232 = 2157 := ⟨rfl, rfl⟩

/-- Psalms 41:11 (Pym 28, 1234). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Het, .Nun, .Nun, .Yod],
    [.Vav, .He, .Qof, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Lamed, .Mem, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 28 ∧ verseTotal .Hebrew v1_233 = 1234 := ⟨rfl, rfl⟩

/-- Psalms 41:12 (Pym 32, 2008). -/
def v1_234 : VerseOf .Hebrew := [
    [.Bet, .Zayin, .Alef, .Tav],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Het, .Pe, .Tsadi, .Tav],
    [.Bet, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Yod, .Ayin],
    [.Alef, .Yod, .Bet, .Yod],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 32 ∧ verseTotal .Hebrew v1_234 = 2008 := ⟨rfl, rfl⟩

/-- Psalms 41:13 (Pym 31, 2325). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Tav, .Mem, .Yod],
    [.Tav, .Mem, .Kaf, .Tav],
    [.Bet, .Yod],
    [.Vav, .Tav, .Tsadi, .Yod, .Bet, .Nun, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 31 ∧ verseTotal .Hebrew v1_235 = 2325 := ⟨rfl, rfl⟩

/-- Psalms 41:14 (Pym 38, 1451). -/
def v1_236 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Mem, .NunFinal],
    [.Vav, .Alef, .Mem, .NunFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 38 ∧ verseTotal .Hebrew v1_236 = 1451 := ⟨rfl, rfl⟩

/-- Psalms 42:1 (Pym 17, 1018). -/
def v1_237 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 17 ∧ verseTotal .Hebrew v1_237 = 1018 := ⟨rfl, rfl⟩

/-- Psalms 42:2 (Pym 37, 2455). -/
def v1_238 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Yod, .Lamed],
    [.Tav, .Ayin, .Resh, .Gimel],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Tav, .Ayin, .Resh, .Gimel],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 37 ∧ verseTotal .Hebrew v1_238 = 2455 := ⟨rfl, rfl⟩

/-- Psalms 42:3 (Pym 39, 1670). -/
def v1_239 : VerseOf .Hebrew := [
    [.Tsadi, .Mem, .Alef, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed],
    [.Het, .Yod],
    [.Mem, .Tav, .Yod],
    [.Alef, .Bet, .Vav, .Alef],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 39 ∧ verseTotal .Hebrew v1_239 = 1670 := ⟨rfl, rfl⟩

/-- Psalms 42:4 (Pym 44, 1716). -/
def v1_240 : VerseOf .Hebrew := [
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.Dalet, .Mem, .Ayin, .Tav, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Bet, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 44 ∧ verseTotal .Hebrew v1_240 = 1716 := ⟨rfl, rfl⟩

/-- Psalms 42:5 (Pym 64, 3172). -/
def v1_241 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Alef, .Zayin, .Kaf, .Resh, .He],
    [.Vav, .Alef, .Shin, .Pe, .Kaf, .He],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Bet, .Resh],
    [.Bet, .Samekh, .KafFinal],
    [.Alef, .Dalet, .Dalet, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Resh, .Nun, .He],
    [.Vav, .Tav, .Vav, .Dalet, .He],
    [.He, .Mem, .Vav, .NunFinal],
    [.Het, .Vav, .Gimel, .Gimel]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 64 ∧ verseTotal .Hebrew v1_241 = 3172 := ⟨rfl, rfl⟩

/-- Psalms 42:6 (Pym 53, 3488). -/
def v1_242 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Shin, .Tav, .Vav, .Het, .Het, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Tav, .He, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.He, .Vav, .Het, .Yod, .Lamed, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Vav, .Dalet, .Nun, .Vav],
    [.Yod, .Shin, .Vav, .Ayin, .Vav, .Tav],
    [.Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 53 ∧ verseTotal .Hebrew v1_242 = 3488 := ⟨rfl, rfl⟩

/-- Psalms 42:7 (Pym 49, 3736). -/
def v1_243 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Tav, .Shin, .Tav, .Vav, .Het, .Het],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Zayin, .Kaf, .Resh, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Het, .Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .He, .Resh],
    [.Mem, .Tsadi, .Ayin, .Resh]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 49 ∧ verseTotal .Hebrew v1_243 = 3736 := ⟨rfl, rfl⟩

/-- Psalms 42:8 (Pym 44, 2861). -/
def v1_244 : VerseOf .Hebrew := [
    [.Tav, .He, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .He, .Vav, .MemFinal],
    [.Qof, .Vav, .Resh, .Alef],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Tsadi, .Nun, .Vav, .Resh, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Bet, .Resh, .Vav]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 44 ∧ verseTotal .Hebrew v1_244 = 2861 := ⟨rfl, rfl⟩

/-- Psalms 42:9 (Pym 39, 1633). -/
def v1_245 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Yod, .Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Bet, .Lamed, .Yod, .Lamed, .He],
    [.Shin, .Yod, .Resh, .He],
    [.Ayin, .Mem, .Yod],
    [.Tav, .Pe, .Lamed, .He],
    [.Lamed, .Alef, .Lamed],
    [.Het, .Yod, .Yod]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 39 ∧ verseTotal .Hebrew v1_245 = 1633 := ⟨rfl, rfl⟩

/-- Psalms 42:10 (Pym 38, 1925). -/
def v1_246 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Mem, .Resh, .He],
    [.Lamed, .Alef, .Lamed],
    [.Samekh, .Lamed, .Ayin, .Yod],
    [.Lamed, .Mem, .He],
    [.Shin, .Kaf, .Het, .Tav, .Nun, .Yod],
    [.Lamed, .Mem, .He],
    [.Qof, .Dalet, .Resh],
    [.Alef, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Het, .TsadiFinal],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 38 ∧ verseTotal .Hebrew v1_246 = 1925 := ⟨rfl, rfl⟩

/-- Psalms 42:11 (Pym 44, 2295). -/
def v1_247 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Tsadi, .Het],
    [.Bet, .Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.Het, .Resh, .Pe, .Vav, .Nun, .Yod],
    [.Tsadi, .Vav, .Resh, .Resh, .Yod],
    [.Bet, .Alef, .Mem, .Resh, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 44 ∧ verseTotal .Hebrew v1_247 = 2295 := ⟨rfl, rfl⟩

/-- Psalms 42:12 (Pym 58, 3573). -/
def v1_248 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Shin, .Tav, .Vav, .Het, .Het, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Mem, .He],
    [.Tav, .He, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.He, .Vav, .Het, .Yod, .Lamed, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Vav, .Dalet, .Nun, .Vav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Pe, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .He, .Yod]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 58 ∧ verseTotal .Hebrew v1_248 = 3573 := ⟨rfl, rfl⟩

/-- Psalms 43:1 (Pym 48, 2484). -/
def v1_249 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Resh, .Yod, .Bet, .He],
    [.Resh, .Yod, .Bet, .Yod],
    [.Mem, .Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Mem, .Alef, .Yod, .Shin],
    [.Mem, .Resh, .Mem, .He],
    [.Vav, .Ayin, .Vav, .Lamed, .He],
    [.Tav, .Pe, .Lamed, .Tet, .Nun, .Yod]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 48 ∧ verseTotal .Hebrew v1_249 = 2484 := ⟨rfl, rfl⟩

/-- Psalms 43:2 (Pym 42, 2199). -/
def v1_250 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Ayin, .Vav, .Zayin, .Yod],
    [.Lamed, .Mem, .He],
    [.Zayin, .Nun, .Het, .Tav, .Nun, .Yod],
    [.Lamed, .Mem, .He],
    [.Qof, .Dalet, .Resh],
    [.Alef, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Het, .TsadiFinal],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 42 ∧ verseTotal .Hebrew v1_250 = 2199 := ⟨rfl, rfl⟩

/-- Psalms 43:3 (Pym 47, 2848). -/
def v1_251 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Alef, .Vav, .Resh, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.He, .Mem, .He],
    [.Yod, .Nun, .Het, .Vav, .Nun, .Yod],
    [.Yod, .Bet, .Yod, .Alef, .Vav, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 47 ∧ verseTotal .Hebrew v1_251 = 2848 := ⟨rfl, rfl⟩

/-- Psalms 43:4 (Pym 48, 1505). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Alef, .He],
    [.Alef, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Het, .Tav],
    [.Gimel, .Yod, .Lamed, .Yod],
    [.Vav, .Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 48 ∧ verseTotal .Hebrew v1_252 = 1505 := ⟨rfl, rfl⟩

/-- Psalms 43:5 (Pym 58, 3573). -/
def v1_253 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Shin, .Tav, .Vav, .Het, .Het, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Mem, .He],
    [.Tav, .He, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.He, .Vav, .Het, .Yod, .Lamed, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Vav, .Dalet, .Nun, .Vav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Pe, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .He, .Yod]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 58 ∧ verseTotal .Hebrew v1_253 = 3573 := ⟨rfl, rfl⟩

/-- Psalms 44:1 (Pym 17, 1018). -/
def v1_254 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 17 ∧ verseTotal .Hebrew v1_254 = 1018 := ⟨rfl, rfl⟩

/-- Psalms 44:2 (Pym 51, 2658). -/
def v1_255 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Pe, .Ayin, .Lamed],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Bet, .Yod, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 51 ∧ verseTotal .Hebrew v1_255 = 2658 := ⟨rfl, rfl⟩

/-- Psalms 44:3 (Pym 34, 3510). -/
def v1_256 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Vav, .Resh, .Shin, .Tav],
    [.Vav, .Tav, .Tet, .Ayin, .MemFinal],
    [.Tav, .Resh, .Ayin],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Lamed, .Het, .MemFinal]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 34 ∧ verseTotal .Hebrew v1_256 = 3510 := ⟨rfl, rfl⟩

/-- Psalms 44:4 (Pym 61, 3564). -/
def v1_257 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh, .Bet, .MemFinal],
    [.Yod, .Resh, .Shin, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Zayin, .Resh, .Vav, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Lamed, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Vav, .Zayin, .Resh, .Vav, .Ayin, .KafFinal],
    [.Vav, .Alef, .Vav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Resh, .Tsadi, .Yod, .Tav, .MemFinal]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 61 ∧ verseTotal .Hebrew v1_257 = 3564 := ⟨rfl, rfl⟩

/-- Psalms 44:5 (Pym 28, 1679). -/
def v1_258 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Vav, .He],
    [.Yod, .Shin, .Vav, .Ayin, .Vav, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 28 ∧ verseTotal .Hebrew v1_258 = 1679 := ⟨rfl, rfl⟩

/-- Psalms 44:6 (Pym 24, 1175). -/
def v1_259 : VerseOf .Hebrew := [
    [.Bet, .KafFinal],
    [.Tsadi, .Resh, .Yod, .Nun, .Vav],
    [.Nun, .Nun, .Gimel, .Het],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Nun, .Bet, .Vav, .Samekh],
    [.Qof, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 24 ∧ verseTotal .Hebrew v1_259 = 1175 := ⟨rfl, rfl⟩

/-- Psalms 44:7 (Pym 27, 1996). -/
def v1_260 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Qof, .Shin, .Tav, .Yod],
    [.Alef, .Bet, .Tet, .Het],
    [.Vav, .Het, .Resh, .Bet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 27 ∧ verseTotal .Hebrew v1_260 = 1996 := ⟨rfl, rfl⟩

/-- Psalms 44:8 (Pym 29, 2449). -/
def v1_261 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Shin, .Ayin, .Tav, .Nun, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Yod, .Nun, .Vav],
    [.He, .Bet, .Yod, .Shin, .Vav, .Tav]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 29 ∧ verseTotal .Hebrew v1_261 = 2449 := ⟨rfl, rfl⟩

/-- Psalms 44:9 (Pym 33, 1022). -/
def v1_262 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Lamed, .Lamed, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Shin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Nun, .Vav, .Dalet, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 33 ∧ verseTotal .Hebrew v1_262 = 1022 := ⟨rfl, rfl⟩

/-- Psalms 44:10 (Pym 29, 2203). -/
def v1_263 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Zayin, .Nun, .Het, .Tav],
    [.Vav, .Tav, .Kaf, .Lamed, .Yod, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Bet, .Tsadi, .Bet, .Alef, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 29 ∧ verseTotal .Hebrew v1_263 = 2203 := ⟨rfl, rfl⟩

/-- Psalms 44:11 (Pym 29, 2278). -/
def v1_264 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Mem, .Nun, .Yod],
    [.Tsadi, .Resh],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Yod, .Nun, .Vav],
    [.Shin, .Samekh, .Vav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 29 ∧ verseTotal .Hebrew v1_264 = 2278 := ⟨rfl, rfl⟩

/-- Psalms 44:12 (Pym 25, 1898). -/
def v1_265 : VerseOf .Hebrew := [
    [.Tav, .Tav, .Nun, .Nun, .Vav],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Zayin, .Resh, .Yod, .Tav, .Nun, .Vav]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 25 ∧ verseTotal .Hebrew v1_265 = 1898 := ⟨rfl, rfl⟩

/-- Psalms 44:13 (Pym 28, 1848). -/
def v1_266 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Kaf, .Resh],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Lamed, .Alef],
    [.He, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Bet, .Yod, .Tav],
    [.Bet, .Mem, .Het, .Yod, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 28 ∧ verseTotal .Hebrew v1_266 = 1848 := ⟨rfl, rfl⟩

/-- Psalms 44:14 (Pym 34, 2440). -/
def v1_267 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Yod, .Mem, .Nun, .Vav],
    [.Het, .Resh, .Pe, .He],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Gimel],
    [.Vav, .Qof, .Lamed, .Samekh],
    [.Lamed, .Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 34 ∧ verseTotal .Hebrew v1_267 = 2440 := ⟨rfl, rfl⟩

/-- Psalms 44:15 (Pym 27, 1961). -/
def v1_268 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Yod, .Mem, .Nun, .Vav],
    [.Mem, .Shin, .Lamed],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Nun, .Vav, .Dalet],
    [.Resh, .Alef, .Shin],
    [.Bet, .Lamed],
    [.Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 27 ∧ verseTotal .Hebrew v1_268 = 1961 := ⟨rfl, rfl⟩

/-- Psalms 44:16 (Pym 27, 2066). -/
def v1_269 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Lamed, .Mem, .Tav, .Yod],
    [.Nun, .Gimel, .Dalet, .Yod],
    [.Vav, .Bet, .Shin, .Tav],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Samekh, .Tav, .Nun, .Yod]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 27 ∧ verseTotal .Hebrew v1_269 = 2066 := ⟨rfl, rfl⟩

/-- Psalms 44:17 (Pym 27, 1472). -/
def v1_270 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Mem, .Het, .Resh, .PeFinal],
    [.Vav, .Mem, .Gimel, .Dalet, .PeFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Vav, .Mem, .Tav, .Nun, .Qof, .MemFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 27 ∧ verseTotal .Hebrew v1_270 = 1472 := ⟨rfl, rfl⟩

/-- Psalms 44:18 (Pym 33, 2685). -/
def v1_271 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Alef, .Tav, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Nun, .Vav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Qof, .Resh, .Nun, .Vav],
    [.Bet, .Bet, .Resh, .Yod, .Tav, .KafFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 33 ∧ verseTotal .Hebrew v1_271 = 2685 := ⟨rfl, rfl⟩

/-- Psalms 44:19 (Pym 30, 1764). -/
def v1_272 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Vav, .Gimel],
    [.Alef, .Het, .Vav, .Resh],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Vav, .Tav, .Tet],
    [.Alef, .Shin, .Resh, .Yod, .Nun, .Vav],
    [.Mem, .Nun, .Yod],
    [.Alef, .Resh, .Het, .KafFinal]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 30 ∧ verseTotal .Hebrew v1_272 = 1764 := ⟨rfl, rfl⟩

/-- Psalms 44:20 (Pym 32, 2428). -/
def v1_273 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Dalet, .Kaf, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Kaf, .Samekh],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Tsadi, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 32 ∧ verseTotal .Hebrew v1_273 = 2428 := ⟨rfl, rfl⟩

/-- Psalms 44:21 (Pym 30, 1937). -/
def v1_274 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Kaf, .Het, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Lamed],
    [.Zayin, .Resh]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 30 ∧ verseTotal .Hebrew v1_274 = 1937 := ⟨rfl, rfl⟩

/-- Psalms 44:22 (Pym 31, 1952). -/
def v1_275 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Het, .Qof, .Resh],
    [.Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Ayin, .Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Bet]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 31 ∧ verseTotal .Hebrew v1_275 = 1952 := ⟨rfl, rfl⟩

/-- Psalms 44:23 (Pym 31, 1136). -/
def v1_276 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Resh, .Gimel, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Nun, .Het, .Shin, .Bet, .Nun, .Vav],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Tet, .Bet, .Het, .He]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 31 ∧ verseTotal .Hebrew v1_276 = 1136 := ⟨rfl, rfl⟩

/-- Psalms 44:24 (Pym 30, 2065). -/
def v1_277 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .He],
    [.Lamed, .Mem, .He],
    [.Tav, .Yod, .Shin, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Qof, .Yod, .Tsadi, .He],
    [.Alef, .Lamed],
    [.Tav, .Zayin, .Nun, .Het],
    [.Lamed, .Nun, .Tsadi, .Het]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 30 ∧ verseTotal .Hebrew v1_277 = 2065 := ⟨rfl, rfl⟩

/-- Psalms 44:25 (Pym 27, 2409). -/
def v1_278 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Tav, .Samekh, .Tav, .Yod, .Resh],
    [.Tav, .Shin, .Kaf, .Het],
    [.Ayin, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Het, .Tsadi, .Nun, .Vav]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 27 ∧ verseTotal .Hebrew v1_278 = 2409 := ⟨rfl, rfl⟩

/-- Psalms 44:26 (Pym 27, 1758). -/
def v1_279 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Het, .He],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Dalet, .Bet, .Qof, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Tet, .Nun, .Nun, .Vav]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 27 ∧ verseTotal .Hebrew v1_279 = 1758 := ⟨rfl, rfl⟩

/-- Psalms 44:27 (Pym 25, 1347). -/
def v1_280 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Ayin, .Zayin, .Resh, .Tav, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Pe, .Dalet, .Nun, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Het, .Samekh, .Dalet, .KafFinal]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 25 ∧ verseTotal .Hebrew v1_280 = 1347 := ⟨rfl, rfl⟩

/-- Psalms 45:1 (Pym 32, 2756). -/
def v1_281 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Shin, .Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Shin, .Yod, .Resh],
    [.Yod, .Dalet, .Yod, .Dalet, .Tav]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 32 ∧ verseTotal .Hebrew v1_281 = 2756 := ⟨rfl, rfl⟩

/-- Psalms 45:2 (Pym 41, 2691). -/
def v1_282 : VerseOf .Hebrew := [
    [.Resh, .Het, .Shin],
    [.Lamed, .Bet, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Tet, .Vav, .Bet],
    [.Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Ayin, .Tet],
    [.Samekh, .Vav, .Pe, .Resh],
    [.Mem, .He, .Yod, .Resh]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 41 ∧ verseTotal .Hebrew v1_282 = 2691 := ⟨rfl, rfl⟩

/-- Psalms 45:3 (Pym 45, 2888). -/
def v1_283 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Yod, .Pe, .Yod, .Tav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Vav, .Tsadi, .Qof],
    [.Het, .NunFinal],
    [.Bet, .Shin, .Pe, .Tav, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Bet, .Resh, .Kaf, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 45 ∧ verseTotal .Hebrew v1_283 = 2888 := ⟨rfl, rfl⟩

/-- Psalms 45:4 (Pym 26, 1258). -/
def v1_284 : VerseOf .Hebrew := [
    [.Het, .Gimel, .Vav, .Resh],
    [.Het, .Resh, .Bet, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.He, .Vav, .Dalet, .KafFinal],
    [.Vav, .He, .Dalet, .Resh, .KafFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 26 ∧ verseTotal .Hebrew v1_284 = 1258 := ⟨rfl, rfl⟩

/-- Psalms 45:5 (Pym 43, 3088). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .He, .Dalet, .Resh, .KafFinal],
    [.Tsadi, .Lamed, .Het],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Mem, .Tav],
    [.Vav, .Ayin, .Nun, .Vav, .He],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Tav, .Vav, .Resh, .KafFinal],
    [.Nun, .Vav, .Resh, .Alef, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 43 ∧ verseTotal .Hebrew v1_285 = 3088 := ⟨rfl, rfl⟩

/-- Psalms 45:6 (Pym 35, 1866). -/
def v1_286 : VerseOf .Hebrew := [
    [.Het, .Tsadi, .Yod, .KafFinal],
    [.Shin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .KafFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Lamed, .Bet],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 35 ∧ verseTotal .Hebrew v1_286 = 1866 := ⟨rfl, rfl⟩

/-- Psalms 45:7 (Pym 32, 2101). -/
def v1_287 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .Alef, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Bet, .Tet],
    [.Mem, .Yod, .Shin, .Resh],
    [.Shin, .Bet, .Tet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 32 ∧ verseTotal .Hebrew v1_287 = 2101 := ⟨rfl, rfl⟩

/-- Psalms 45:8 (Pym 46, 3945). -/
def v1_288 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Tav],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Tav, .Shin, .Nun, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Shin, .Het, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Shin, .Mem, .NunFinal],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Mem, .Het, .Bet, .Resh, .Yod, .KafFinal]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 46 ∧ verseTotal .Hebrew v1_288 = 3945 := ⟨rfl, rfl⟩

/-- Psalms 45:9 (Pym 39, 2842). -/
def v1_289 : VerseOf .Hebrew := [
    [.Mem, .Resh],
    [.Vav, .Alef, .He, .Lamed, .Vav, .Tav],
    [.Qof, .Tsadi, .Yod, .Ayin, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Gimel, .Dalet, .Tav, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Kaf, .Lamed, .Yod],
    [.Shin, .NunFinal],
    [.Mem, .Nun, .Yod],
    [.Shin, .Mem, .Het, .Vav, .KafFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 39 ∧ verseTotal .Hebrew v1_289 = 2842 := ⟨rfl, rfl⟩

/-- Psalms 45:10 (Pym 39, 2745). -/
def v1_290 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Yod, .Qof, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Nun, .Tsadi, .Bet, .He],
    [.Shin, .Gimel, .Lamed],
    [.Lamed, .Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Bet, .Kaf, .Tav, .MemFinal],
    [.Alef, .Vav, .Pe, .Yod, .Resh]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 39 ∧ verseTotal .Hebrew v1_290 = 2745 := ⟨rfl, rfl⟩

/-- Psalms 45:11 (Pym 34, 2072). -/
def v1_291 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Tav],
    [.Vav, .Resh, .Alef, .Yod],
    [.Vav, .He, .Tet, .Yod],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .Shin, .Kaf, .Het, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 34 ∧ verseTotal .Hebrew v1_291 = 2072 := ⟨rfl, rfl⟩

/-- Psalms 45:12 (Pym 32, 1536). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Pe, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod],
    [.Lamed, .Vav]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 32 ∧ verseTotal .Hebrew v1_292 = 1536 := ⟨rfl, rfl⟩

/-- Psalms 45:13 (Pym 25, 1717). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav],
    [.Tsadi, .Resh],
    [.Bet, .Mem, .Nun, .Het, .He],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Het, .Lamed, .Vav],
    [.Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Ayin, .MemFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 25 ∧ verseTotal .Hebrew v1_293 = 1717 := ⟨rfl, rfl⟩

/-- Psalms 45:14 (Pym 32, 1999). -/
def v1_294 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet, .He],
    [.Bet, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Nun, .Yod, .Mem, .He],
    [.Mem, .Mem, .Shin, .Bet, .Tsadi, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Lamed, .Bet, .Vav, .Shin, .He]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 32 ∧ verseTotal .Hebrew v1_294 = 1999 := ⟨rfl, rfl⟩

/-- Psalms 45:15 (Pym 39, 3598). -/
def v1_295 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Qof, .Mem, .Vav, .Tav],
    [.Tav, .Vav, .Bet, .Lamed],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Resh, .Ayin, .Vav, .Tav, .Yod, .He],
    [.Mem, .Vav, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .KafFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 39 ∧ verseTotal .Hebrew v1_295 = 3598 := ⟨rfl, rfl⟩

/-- Psalms 45:16 (Pym 29, 1917). -/
def v1_296 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Bet, .Lamed, .Nun, .He],
    [.Bet, .Shin, .Mem, .Het, .Tav],
    [.Vav, .Gimel, .Yod, .Lamed],
    [.Tav, .Bet, .Alef, .Yod, .Nun, .He],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 29 ∧ verseTotal .Hebrew v1_296 = 1917 := ⟨rfl, rfl⟩

/-- Psalms 45:17 (Pym 34, 3438). -/
def v1_297 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Tav, .Shin, .Yod, .Tav, .Mem, .Vav],
    [.Lamed, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 34 ∧ verseTotal .Hebrew v1_297 = 3438 := ⟨rfl, rfl⟩

/-- Psalms 45:18 (Pym 37, 1694). -/
def v1_298 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Kaf, .Yod, .Resh, .He],
    [.Shin, .Mem, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 37 ∧ verseTotal .Hebrew v1_298 = 1694 := ⟨rfl, rfl⟩

/-- Psalms 46:1 (Pym 22, 1774). -/
def v1_299 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Mem, .Vav, .Tav],
    [.Shin, .Yod, .Resh]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 22 ∧ verseTotal .Hebrew v1_299 = 1774 := ⟨rfl, rfl⟩

/-- Psalms 46:2 (Pym 31, 1574). -/
def v1_300 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Het, .Samekh, .He],
    [.Vav, .Ayin, .Zayin],
    [.Ayin, .Zayin, .Resh, .He],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 31 ∧ verseTotal .Hebrew v1_300 = 1574 := ⟨rfl, rfl⟩

/-- Psalms 46:3 (Pym 34, 1462). -/
def v1_301 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Yod, .Resh, .Alef],
    [.Bet, .He, .Mem, .Yod, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Mem, .Vav, .Tet],
    [.He, .Resh, .Yod, .MemFinal],
    [.Bet, .Lamed, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 34 ∧ verseTotal .Hebrew v1_301 = 1462 := ⟨rfl, rfl⟩

/-- Psalms 46:4 (Pym 32, 1785). -/
def v1_302 : VerseOf .Hebrew := [
    [.Yod, .He, .Mem, .Vav],
    [.Yod, .Het, .Mem, .Resh, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .Vav],
    [.Yod, .Resh, .Ayin, .Shin, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Alef, .Vav, .Tav, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 32 ∧ verseTotal .Hebrew v1_302 = 1785 := ⟨rfl, rfl⟩

/-- Psalms 46:5 (Pym 34, 2104). -/
def v1_303 : VerseOf .Hebrew := [
    [.Nun, .He, .Resh],
    [.Pe, .Lamed, .Gimel, .Yod, .Vav],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Mem, .Shin, .Kaf, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 34 ∧ verseTotal .Hebrew v1_303 = 2104 := ⟨rfl, rfl⟩

/-- Psalms 46:6 (Pym 34, 2128). -/
def v1_304 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Bet, .Lamed],
    [.Tav, .Mem, .Vav, .Tet],
    [.Yod, .Ayin, .Zayin, .Resh, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Vav, .Tav],
    [.Bet, .Qof, .Resh]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 34 ∧ verseTotal .Hebrew v1_304 = 2128 := ⟨rfl, rfl⟩

/-- Psalms 46:7 (Pym 31, 2085). -/
def v1_305 : VerseOf .Hebrew := [
    [.He, .Mem, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Tet, .Vav],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Qof, .Vav, .Lamed, .Vav],
    [.Tav, .Mem, .Vav, .Gimel],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 31 ∧ verseTotal .Hebrew v1_305 = 2085 := ⟨rfl, rfl⟩

/-- Psalms 46:8 (Pym 31, 1445). -/
def v1_306 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Mem, .Shin, .Gimel, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 31 ∧ verseTotal .Hebrew v1_306 = 1445 := ⟨rfl, rfl⟩

/-- Psalms 46:9 (Pym 29, 2609). -/
def v1_307 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Het, .Zayin, .Vav],
    [.Mem, .Pe, .Ayin, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 29 ∧ verseTotal .Hebrew v1_307 = 2609 := ⟨rfl, rfl⟩

/-- Psalms 46:10 (Pym 47, 5309). -/
def v1_308 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Qof, .Shin, .Tav],
    [.Yod, .Shin, .Bet, .Resh],
    [.Vav, .Qof, .Tsadi, .TsadiFinal],
    [.Het, .Nun, .Yod, .Tav],
    [.Ayin, .Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 47 ∧ verseTotal .Hebrew v1_308 = 5309 := ⟨rfl, rfl⟩

/-- Psalms 46:11 (Pym 36, 1422). -/
def v1_309 : VerseOf .Hebrew := [
    [.He, .Resh, .Pe, .Vav],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Resh, .Vav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Resh, .Vav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 36 ∧ verseTotal .Hebrew v1_309 = 1422 := ⟨rfl, rfl⟩

/-- Psalms 46:12 (Pym 31, 1445). -/
def v1_310 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Mem, .Shin, .Gimel, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 31 ∧ verseTotal .Hebrew v1_310 = 1445 := ⟨rfl, rfl⟩

/-- Psalms 47:1 (Pym 17, 911). -/
def v1_311 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 17 ∧ verseTotal .Hebrew v1_311 = 911 := ⟨rfl, rfl⟩

/-- Psalms 47:2 (Pym 31, 1691). -/
def v1_312 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Qof, .Ayin, .Vav],
    [.Kaf, .PeFinal],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Resh, .Nun, .He]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 31 ∧ verseTotal .Hebrew v1_312 = 1691 := ⟨rfl, rfl⟩

/-- Psalms 47:3 (Pym 30, 1058). -/
def v1_313 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 30 ∧ verseTotal .Hebrew v1_313 = 1058 := ⟨rfl, rfl⟩

/-- Psalms 47:4 (Pym 29, 2484). -/
def v1_314 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 29 ∧ verseTotal .Hebrew v1_314 = 2484 := ⟨rfl, rfl⟩

/-- Psalms 47:5 (Pym 34, 2498). -/
def v1_315 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Het, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 34 ∧ verseTotal .Hebrew v1_315 = 2498 := ⟨rfl, rfl⟩

/-- Psalms 47:6 (Pym 26, 1624). -/
def v1_316 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 26 ∧ verseTotal .Hebrew v1_316 = 1624 := ⟨rfl, rfl⟩

/-- Psalms 47:7 (Pym 27, 1274). -/
def v1_317 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Nun, .Vav],
    [.Zayin, .Mem, .Resh, .Vav]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 27 ∧ verseTotal .Hebrew v1_317 = 1274 := ⟨rfl, rfl⟩

/-- Psalms 47:8 (Pym 25, 1205). -/
def v1_318 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 25 ∧ verseTotal .Hebrew v1_318 = 1205 := ⟨rfl, rfl⟩

/-- Psalms 47:9 (Pym 31, 1324). -/
def v1_319 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 31 ∧ verseTotal .Hebrew v1_319 = 1324 := ⟨rfl, rfl⟩

/-- Psalms 47:10 (Pym 47, 1577). -/
def v1_320 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Yod, .Bet, .Yod],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Gimel, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .Dalet],
    [.Nun, .Ayin, .Lamed, .He]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 47 ∧ verseTotal .Hebrew v1_320 = 1577 := ⟨rfl, rfl⟩

/-- Psalms 48:1 (Pym 15, 1203). -/
def v1_321 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 15 ∧ verseTotal .Hebrew v1_321 = 1203 := ⟨rfl, rfl⟩

/-- Psalms 48:2 (Pym 32, 1224). -/
def v1_322 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Lamed, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 32 ∧ verseTotal .Hebrew v1_322 = 1224 := ⟨rfl, rfl⟩

/-- Psalms 48:3 (Pym 40, 3452). -/
def v1_323 : VerseOf .Hebrew := [
    [.Yod, .Pe, .He],
    [.Nun, .Vav, .PeFinal],
    [.Mem, .Shin, .Vav, .Shin],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Qof, .Resh, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Resh, .Bet]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 40 ∧ verseTotal .Hebrew v1_323 = 3452 := ⟨rfl, rfl⟩

/-- Psalms 48:4 (Pym 23, 1305). -/
def v1_324 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Lamed, .Mem, .Shin, .Gimel, .Bet]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 23 ∧ verseTotal .Hebrew v1_324 = 1305 := ⟨rfl, rfl⟩

/-- Psalms 48:5 (Pym 24, 677). -/
def v1_325 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Nun, .Vav, .Ayin, .Dalet, .Vav],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 24 ∧ verseTotal .Hebrew v1_325 = 677 := ⟨rfl, rfl⟩

/-- Psalms 48:6 (Pym 22, 1022). -/
def v1_326 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Resh, .Alef, .Vav],
    [.Kaf, .NunFinal],
    [.Tav, .Mem, .He, .Vav],
    [.Nun, .Bet, .He, .Lamed, .Vav],
    [.Nun, .Het, .Pe, .Zayin, .Vav]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 22 ∧ verseTotal .Hebrew v1_326 = 1022 := ⟨rfl, rfl⟩

/-- Psalms 48:7 (Pym 20, 1198). -/
def v1_327 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .Dalet, .He],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 20 ∧ verseTotal .Hebrew v1_327 = 1198 := ⟨rfl, rfl⟩

/-- Psalms 48:8 (Pym 22, 2949). -/
def v1_328 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .Het],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet, .Resh],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 22 ∧ verseTotal .Hebrew v1_328 = 2949 := ⟨rfl, rfl⟩

/-- Psalms 48:9 (Pym 59, 3057). -/
def v1_329 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Kaf, .Vav, .Nun, .Nun, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 59 ∧ verseTotal .Hebrew v1_329 = 3057 := ⟨rfl, rfl⟩

/-- Psalms 48:10 (Pym 23, 677). -/
def v1_330 : VerseOf .Hebrew := [
    [.Dalet, .Mem, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Yod, .Kaf, .Lamed, .KafFinal]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 23 ∧ verseTotal .Hebrew v1_330 = 677 := ⟨rfl, rfl⟩

/-- Psalms 48:11 (Pym 37, 2388). -/
def v1_331 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Mem, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Tav, .He, .Lamed, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Qof, .Tsadi, .Vav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Dalet, .Qof],
    [.Mem, .Lamed, .Alef, .He],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 37 ∧ verseTotal .Hebrew v1_331 = 2388 := ⟨rfl, rfl⟩

/-- Psalms 48:12 (Pym 34, 2344). -/
def v1_332 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Tav, .Gimel, .Lamed, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 34 ∧ verseTotal .Hebrew v1_332 = 2344 := ⟨rfl, rfl⟩

/-- Psalms 48:13 (Pym 24, 874). -/
def v1_333 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Vav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .He, .Qof, .Yod, .Pe, .Vav, .He],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Mem, .Gimel, .Dalet, .Lamed, .Yod, .He]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 24 ∧ verseTotal .Hebrew v1_333 = 874 := ⟨rfl, rfl⟩

/-- Psalms 48:14 (Pym 43, 3193). -/
def v1_334 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Tav, .Vav],
    [.Lamed, .Bet, .Kaf, .MemFinal],
    [.Lamed, .Het, .Yod, .Lamed, .He],
    [.Pe, .Samekh, .Gimel, .Vav],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Alef, .Het, .Resh, .Vav, .NunFinal]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 43 ∧ verseTotal .Hebrew v1_334 = 3193 := ⟨rfl, rfl⟩

/-- Psalms 48:15 (Pym 36, 1138). -/
def v1_335 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Vav, .Alef],
    [.Yod, .Nun, .He, .Gimel, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Vav, .Tav]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 36 ∧ verseTotal .Hebrew v1_335 = 1138 := ⟨rfl, rfl⟩

/-- Psalms 49:1 (Pym 17, 911). -/
def v1_336 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 17 ∧ verseTotal .Hebrew v1_336 = 911 := ⟨rfl, rfl⟩

/-- Psalms 49:2 (Pym 29, 1532). -/
def v1_337 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Het, .Lamed, .Dalet]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 29 ∧ verseTotal .Hebrew v1_337 = 1532 := ⟨rfl, rfl⟩

/-- Psalms 49:3 (Pym 29, 1243). -/
def v1_338 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Yod, .Het, .Dalet],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 29 ∧ verseTotal .Hebrew v1_338 = 1243 := ⟨rfl, rfl⟩

/-- Psalms 49:4 (Pym 25, 2106). -/
def v1_339 : VerseOf .Hebrew := [
    [.Pe, .Yod],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Het, .Kaf, .Mem, .Vav, .Tav],
    [.Vav, .He, .Gimel, .Vav, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Tav, .Bet, .Vav, .Nun, .Vav, .Tav]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 25 ∧ verseTotal .Hebrew v1_339 = 2106 := ⟨rfl, rfl⟩

/-- Psalms 49:5 (Pym 25, 1682). -/
def v1_340 : VerseOf .Hebrew := [
    [.Alef, .Tet, .He],
    [.Lamed, .Mem, .Shin, .Lamed],
    [.Alef, .Zayin, .Nun, .Yod],
    [.Alef, .Pe, .Tav, .Het],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.Het, .Yod, .Dalet, .Tav, .Yod]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 25 ∧ verseTotal .Hebrew v1_340 = 1682 := ⟨rfl, rfl⟩

/-- Psalms 49:6 (Pym 26, 1065). -/
def v1_341 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Alef, .Yod, .Resh, .Alef],
    [.Bet, .Yod, .Mem, .Yod],
    [.Resh, .Ayin],
    [.Ayin, .Vav, .NunFinal],
    [.Ayin, .Qof, .Bet, .Yod],
    [.Yod, .Samekh, .Vav, .Bet, .Nun, .Yod]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 26 ∧ verseTotal .Hebrew v1_341 = 1065 := ⟨rfl, rfl⟩

/-- Psalms 49:7 (Pym 26, 1563). -/
def v1_342 : VerseOf .Hebrew := [
    [.He, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Yod, .Lamed, .MemFinal],
    [.Vav, .Bet, .Resh, .Bet],
    [.Ayin, .Shin, .Resh, .MemFinal],
    [.Yod, .Tav, .He, .Lamed, .Lamed, .Vav]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 26 ∧ verseTotal .Hebrew v1_342 = 1563 := ⟨rfl, rfl⟩

/-- Psalms 49:8 (Pym 29, 1452). -/
def v1_343 : VerseOf .Hebrew := [
    [.Alef, .Het],
    [.Lamed, .Alef],
    [.Pe, .Dalet, .He],
    [.Yod, .Pe, .Dalet, .He],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Pe, .Resh, .Vav]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 29 ∧ verseTotal .Hebrew v1_343 = 1452 := ⟨rfl, rfl⟩

/-- Psalms 49:9 (Pym 22, 1160). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh],
    [.Pe, .Dalet, .Yod, .Vav, .NunFinal],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Het, .Dalet, .Lamed],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 22 ∧ verseTotal .Hebrew v1_344 = 1160 := ⟨rfl, rfl⟩

/-- Psalms 49:10 (Pym 21, 1252). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.He, .Shin, .Het, .Tav]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 21 ∧ verseTotal .Hebrew v1_345 = 1252 := ⟨rfl, rfl⟩

/-- Psalms 49:11 (Pym 47, 1737). -/
def v1_346 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Yod, .Het, .Dalet],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Bet, .Ayin, .Resh],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Vav, .Ayin, .Zayin, .Bet, .Vav],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Het, .Yod, .Lamed, .MemFinal]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 47 ∧ verseTotal .Hebrew v1_346 = 1737 := ⟨rfl, rfl⟩

/-- Psalms 49:12 (Pym 44, 3926). -/
def v1_347 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .MemFinal],
    [.Bet, .Tav, .Yod, .Mem, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Shin, .Kaf, .Nun, .Tav, .MemFinal],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Qof, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Dalet, .Mem, .Vav, .Tav]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 44 ∧ verseTotal .Hebrew v1_347 = 3926 := ⟨rfl, rfl⟩

/-- Psalms 49:13 (Pym 28, 1488). -/
def v1_348 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Bet, .Yod, .Qof, .Resh],
    [.Bet, .Lamed],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Nun, .Mem, .Shin, .Lamed],
    [.Kaf, .Bet, .He, .Mem, .Vav, .Tav],
    [.Nun, .Dalet, .Mem, .Vav]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 28 ∧ verseTotal .Hebrew v1_348 = 1488 := ⟨rfl, rfl⟩

/-- Psalms 49:14 (Pym 31, 1270). -/
def v1_349 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Kaf, .Samekh, .Lamed],
    [.Lamed, .Mem, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Tsadi, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 31 ∧ verseTotal .Hebrew v1_349 = 1270 := ⟨rfl, rfl⟩

/-- Psalms 49:15 (Pym 55, 4426). -/
def v1_350 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Tav, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Bet, .MemFinal],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Vav, .Tsadi, .Yod, .Resh, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Zayin, .Bet, .Lamed],
    [.Lamed, .Vav]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 55 ∧ verseTotal .Hebrew v1_350 = 4426 := ⟨rfl, rfl⟩

/-- Psalms 49:16 (Pym 32, 1340). -/
def v1_351 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Pe, .Dalet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Het, .Nun, .Yod],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 32 ∧ verseTotal .Hebrew v1_351 = 1340 := ⟨rfl, rfl⟩

/-- Psalms 49:17 (Pym 29, 2260). -/
def v1_352 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Bet, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 29 ∧ verseTotal .Hebrew v1_352 = 2260 := ⟨rfl, rfl⟩

/-- Psalms 49:18 (Pym 30, 1196). -/
def v1_353 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Mem, .Vav, .Tav, .Vav],
    [.Yod, .Qof, .Het],
    [.He, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 30 ∧ verseTotal .Hebrew v1_353 = 1196 := ⟨rfl, rfl⟩

/-- Psalms 49:19 (Pym 29, 1291). -/
def v1_354 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Het, .Yod, .Yod, .Vav],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Vav, .Yod, .Vav, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Yod, .Tet, .Yod, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 29 ∧ verseTotal .Hebrew v1_354 = 1291 := ⟨rfl, rfl⟩

/-- Psalms 49:20 (Pym 29, 1795). -/
def v1_355 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Dalet],
    [.Dalet, .Vav, .Resh],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Nun, .Tsadi, .Het],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Vav, .Resh]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 29 ∧ verseTotal .Hebrew v1_355 = 1795 := ⟨rfl, rfl⟩

/-- Psalms 49:21 (Pym 28, 1459). -/
def v1_356 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Yod, .Qof, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Nun, .Mem, .Shin, .Lamed],
    [.Kaf, .Bet, .He, .Mem, .Vav, .Tav],
    [.Nun, .Dalet, .Mem, .Vav]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 28 ∧ verseTotal .Hebrew v1_356 = 1459 := ⟨rfl, rfl⟩

/-- Psalms 50:1 (Pym 45, 2479). -/
def v1_357 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Ayin, .Dalet],
    [.Mem, .Bet, .Alef, .Vav]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 45 ∧ verseTotal .Hebrew v1_357 = 2479 := ⟨rfl, rfl⟩

/-- Psalms 50:2 (Pym 22, 673). -/
def v1_358 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Kaf, .Lamed, .Lamed],
    [.Yod, .Pe, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Pe, .Yod, .Ayin]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 22 ∧ verseTotal .Hebrew v1_358 = 673 := ⟨rfl, rfl⟩

/-- Psalms 50:3 (Pym 42, 2364). -/
def v1_359 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Het, .Resh, .Shin],
    [.Alef, .Shin],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Samekh, .Bet, .Yod, .Bet, .Yod, .Vav],
    [.Nun, .Shin, .Ayin, .Resh, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 42 ∧ verseTotal .Hebrew v1_359 = 2364 := ⟨rfl, rfl⟩

/-- Psalms 50:4 (Pym 28, 1420). -/
def v1_360 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 28 ∧ verseTotal .Hebrew v1_360 = 1420 := ⟨rfl, rfl⟩

/-- Psalms 50:5 (Pym 26, 1658). -/
def v1_361 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Vav],
    [.Lamed, .Yod],
    [.Het, .Samekh, .Yod, .Dalet, .Yod],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Zayin, .Bet, .Het]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 26 ∧ verseTotal .Hebrew v1_361 = 1658 := ⟨rfl, rfl⟩

/-- Psalms 50:6 (Pym 30, 1241). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet],
    [.He, .Vav, .Alef],
    [.Samekh, .Lamed, .He]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 30 ∧ verseTotal .Hebrew v1_362 = 1241 := ⟨rfl, rfl⟩

/-- Psalms 50:7 (Pym 40, 1645). -/
def v1_363 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .He],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Ayin, .Yod, .Dalet, .He],
    [.Bet, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 40 ∧ verseTotal .Hebrew v1_363 = 1645 := ⟨rfl, rfl⟩

/-- Psalms 50:8 (Pym 31, 1336). -/
def v1_364 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Zayin, .Bet, .Het, .Yod, .KafFinal],
    [.Alef, .Vav, .Kaf, .Yod, .Het, .KafFinal],
    [.Vav, .Ayin, .Vav, .Lamed, .Tav, .Yod, .KafFinal],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 31 ∧ verseTotal .Hebrew v1_364 = 1336 := ⟨rfl, rfl⟩

/-- Psalms 50:9 (Pym 26, 1983). -/
def v1_365 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Qof, .Het],
    [.Mem, .Bet, .Yod, .Tav, .KafFinal],
    [.Pe, .Resh],
    [.Mem, .Mem, .Kaf, .Lamed, .Alef, .Tav, .Yod, .KafFinal],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 26 ∧ verseTotal .Hebrew v1_365 = 1983 := ⟨rfl, rfl⟩

/-- Psalms 50:10 (Pym 26, 1805). -/
def v1_366 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav, .Vav],
    [.Yod, .Ayin, .Resh],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Bet, .He, .Resh, .Resh, .Yod],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 26 ∧ verseTotal .Hebrew v1_366 = 1805 := ⟨rfl, rfl⟩

/-- Psalms 50:11 (Pym 25, 1423). -/
def v1_367 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Zayin, .Yod, .Zayin],
    [.Shin, .Dalet, .Yod],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 25 ∧ verseTotal .Hebrew v1_367 = 1423 := ⟨rfl, rfl⟩

/-- Psalms 50:12 (Pym 25, 1220). -/
def v1_368 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Resh, .Ayin, .Bet],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Mem, .Lamed, .Alef, .He]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 25 ∧ verseTotal .Hebrew v1_368 = 1220 := ⟨rfl, rfl⟩

/-- Psalms 50:13 (Pym 27, 2113). -/
def v1_369 : VerseOf .Hebrew := [
    [.He, .Alef, .Vav, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Dalet, .MemFinal],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Tav, .He]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 27 ∧ verseTotal .Hebrew v1_369 = 2113 := ⟨rfl, rfl⟩

/-- Psalms 50:14 (Pym 28, 1404). -/
def v1_370 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Nun, .Dalet, .Resh, .Yod, .KafFinal]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 28 ∧ verseTotal .Hebrew v1_370 = 1404 := ⟨rfl, rfl⟩

/-- Psalms 50:15 (Pym 25, 1361). -/
def v1_371 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Nun, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Alef, .Het, .Lamed, .Tsadi, .KafFinal],
    [.Vav, .Tav, .Kaf, .Bet, .Dalet, .Nun, .Yod]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 25 ∧ verseTotal .Hebrew v1_371 = 1361 := ⟨rfl, rfl⟩

/-- Psalms 50:16 (Pym 39, 3065). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Resh, .Shin, .Ayin],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Samekh, .Pe, .Resh],
    [.Het, .Qof, .Yod],
    [.Vav, .Tav, .Shin, .Alef],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 39 ∧ verseTotal .Hebrew v1_372 = 3065 := ⟨rfl, rfl⟩

/-- Psalms 50:17 (Pym 26, 2680). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Nun, .Alef, .Tav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Tav, .Shin, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Het, .Resh, .Yod, .KafFinal]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 26 ∧ verseTotal .Hebrew v1_373 = 2680 := ⟨rfl, rfl⟩

/-- Psalms 50:18 (Pym 29, 2014). -/
def v1_374 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav],
    [.Gimel, .Nun, .Bet],
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.Mem, .Nun, .Alef, .Pe, .Yod, .MemFinal],
    [.Het, .Lamed, .Qof, .KafFinal]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 29 ∧ verseTotal .Hebrew v1_374 = 2014 := ⟨rfl, rfl⟩

/-- Psalms 50:19 (Pym 26, 2366). -/
def v1_375 : VerseOf .Hebrew := [
    [.Pe, .Yod, .KafFinal],
    [.Shin, .Lamed, .Het, .Tav],
    [.Bet, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .KafFinal],
    [.Tav, .Tsadi, .Mem, .Yod, .Dalet],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 26 ∧ verseTotal .Hebrew v1_375 = 2366 := ⟨rfl, rfl⟩

/-- Psalms 50:20 (Pym 24, 2408). -/
def v1_376 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Bet],
    [.Bet, .Alef, .Het, .Yod, .KafFinal],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Bet, .Bet, .NunFinal],
    [.Alef, .Mem, .KafFinal],
    [.Tav, .Tav, .NunFinal],
    [.Dalet, .Pe, .Yod]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 24 ∧ verseTotal .Hebrew v1_376 = 2408 := ⟨rfl, rfl⟩

/-- Psalms 50:21 (Pym 48, 3284). -/
def v1_377 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .He, .Het, .Resh, .Shin, .Tav, .Yod],
    [.Dalet, .Mem, .Yod, .Tav],
    [.He, .Yod, .Vav, .Tav],
    [.Alef, .He, .Yod, .He],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Alef, .Vav, .Kaf, .Yod, .Het, .KafFinal],
    [.Vav, .Alef, .Ayin, .Resh, .Kaf, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 48 ∧ verseTotal .Hebrew v1_377 = 3284 := ⟨rfl, rfl⟩

/-- Psalms 50:22 (Pym 31, 1564). -/
def v1_378 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Nun, .Vav],
    [.Nun, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Shin, .Kaf, .Het, .Yod],
    [.Alef, .Lamed, .Vav, .He],
    [.Pe, .NunFinal],
    [.Alef, .Tet, .Resh, .PeFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 31 ∧ verseTotal .Hebrew v1_378 = 1564 := ⟨rfl, rfl⟩

/-- Psalms 50:23 (Pym 34, 1874). -/
def v1_379 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het],
    [.Tav, .Vav, .Dalet, .He],
    [.Yod, .Kaf, .Bet, .Dalet, .Nun, .Nun, .Yod],
    [.Vav, .Shin, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Resh, .Alef, .Nun, .Vav],
    [.Bet, .Yod, .Shin, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 34 ∧ verseTotal .Hebrew v1_379 = 1874 := ⟨rfl, rfl⟩

/-- Psalms 51:1 (Pym 14, 555). -/
def v1_380 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 14 ∧ verseTotal .Hebrew v1_380 = 555 := ⟨rfl, rfl⟩

/-- Psalms 51:2 (Pym 29, 1955). -/
def v1_381 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 29 ∧ verseTotal .Hebrew v1_381 = 1955 := ⟨rfl, rfl⟩

/-- Psalms 51:3 (Pym 29, 1329). -/
def v1_382 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Het, .Samekh, .Dalet, .KafFinal],
    [.Kaf, .Resh, .Bet],
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Mem, .Het, .He],
    [.Pe, .Shin, .Ayin, .Yod]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 29 ∧ verseTotal .Hebrew v1_382 = 1329 := ⟨rfl, rfl⟩

/-- Psalms 51:4 (Pym 26, 1278). -/
def v1_383 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .He],
    [.Kaf, .Bet, .Samekh, .Nun, .Yod],
    [.Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Vav, .Mem, .Het, .Tet, .Alef, .Tav, .Yod],
    [.Tet, .He, .Resh, .Nun, .Yod]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 26 ∧ verseTotal .Hebrew v1_383 = 1278 := ⟨rfl, rfl⟩

/-- Psalms 51:5 (Pym 26, 1581). -/
def v1_384 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Ayin],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod],
    [.Nun, .Gimel, .Dalet, .Yod],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 26 ∧ verseTotal .Hebrew v1_384 = 1581 := ⟨rfl, rfl⟩

/-- Psalms 51:6 (Pym 48, 3622). -/
def v1_385 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Tsadi, .Dalet, .Qof],
    [.Bet, .Dalet, .Bet, .Resh, .KafFinal],
    [.Tav, .Zayin, .Kaf, .He],
    [.Bet, .Shin, .Pe, .Tet, .KafFinal]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 48 ∧ verseTotal .Hebrew v1_385 = 3622 := ⟨rfl, rfl⟩

/-- Psalms 51:7 (Pym 27, 1268). -/
def v1_386 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Bet, .Ayin, .Vav, .Vav, .NunFinal],
    [.Het, .Vav, .Lamed, .Lamed, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Tet, .Alef],
    [.Yod, .Het, .Mem, .Tav, .Nun, .Yod],
    [.Alef, .Mem, .Yod]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 27 ∧ verseTotal .Hebrew v1_386 = 1268 := ⟨rfl, rfl⟩

/-- Psalms 51:8 (Pym 30, 2630). -/
def v1_387 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Mem, .Tav],
    [.Het, .Pe, .Tsadi, .Tav],
    [.Bet, .Tet, .Het, .Vav, .Tav],
    [.Vav, .Bet, .Samekh, .Tav, .MemFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Tav, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 30 ∧ verseTotal .Hebrew v1_387 = 2630 := ⟨rfl, rfl⟩

/-- Psalms 51:9 (Pym 32, 1731). -/
def v1_388 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tet, .Alef, .Nun, .Yod],
    [.Bet, .Alef, .Zayin, .Vav, .Bet],
    [.Vav, .Alef, .Tet, .He, .Resh],
    [.Tav, .Kaf, .Bet, .Samekh, .Nun, .Yod],
    [.Vav, .Mem, .Shin, .Lamed, .Gimel],
    [.Alef, .Lamed, .Bet, .Yod, .NunFinal]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 32 ∧ verseTotal .Hebrew v1_388 = 1731 := ⟨rfl, rfl⟩

/-- Psalms 51:10 (Pym 30, 3423). -/
def v1_389 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Mem, .Yod, .Ayin, .Nun, .Yod],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Tav, .Gimel, .Lamed, .Nun, .He],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Dalet, .Kaf, .Yod, .Tav]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 30 ∧ verseTotal .Hebrew v1_389 = 3423 := ⟨rfl, rfl⟩

/-- Psalms 51:11 (Pym 24, 1538). -/
def v1_390 : VerseOf .Hebrew := [
    [.He, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Het, .Tet, .Alef, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .Tav, .Yod],
    [.Mem, .Het, .He]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 24 ∧ verseTotal .Hebrew v1_390 = 1538 := ⟨rfl, rfl⟩

/-- Psalms 51:12 (Pym 32, 1553). -/
def v1_391 : VerseOf .Hebrew := [
    [.Lamed, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Bet, .Resh, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Bet, .Qof, .Resh, .Bet, .Yod]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 32 ∧ verseTotal .Hebrew v1_391 = 1553 := ⟨rfl, rfl⟩

/-- Psalms 51:13 (Pym 32, 2404). -/
def v1_392 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Yod, .Kaf, .Nun, .Yod],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Het],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 32 ∧ verseTotal .Hebrew v1_392 = 2404 := ⟨rfl, rfl⟩

/-- Psalms 51:14 (Pym 30, 2289). -/
def v1_393 : VerseOf .Hebrew := [
    [.He, .Shin, .Yod, .Bet, .He],
    [.Lamed, .Yod],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Yod, .Shin, .Ayin, .KafFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Nun, .Dalet, .Yod, .Bet, .He],
    [.Tav, .Samekh, .Mem, .Kaf, .Nun, .Yod]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 30 ∧ verseTotal .Hebrew v1_393 = 2289 := ⟨rfl, rfl⟩

/-- Psalms 51:15 (Pym 30, 1293). -/
def v1_394 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Mem, .Dalet, .He],
    [.Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Vav, .Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Vav, .Bet, .Vav]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 30 ∧ verseTotal .Hebrew v1_394 = 1293 := ⟨rfl, rfl⟩

/-- Psalms 51:16 (Pym 40, 3357). -/
def v1_395 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Dalet, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Tav, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Tav, .Resh, .Nun, .NunFinal],
    [.Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 40 ∧ verseTotal .Hebrew v1_395 = 3357 := ⟨rfl, rfl⟩

/-- Psalms 51:17 (Pym 24, 2721). -/
def v1_396 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Pe, .Tav, .Yod],
    [.Tav, .Pe, .Tav, .Het],
    [.Vav, .Pe, .Yod],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Tav, .He, .Lamed, .Tav, .KafFinal]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 24 ∧ verseTotal .Hebrew v1_396 = 2721 := ⟨rfl, rfl⟩

/-- Psalms 51:18 (Pym 26, 1955). -/
def v1_397 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Het, .Pe, .TsadiFinal],
    [.Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Tsadi, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 26 ∧ verseTotal .Hebrew v1_397 = 1955 := ⟨rfl, rfl⟩

/-- Psalms 51:19 (Pym 39, 2084). -/
def v1_398 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.Lamed, .Bet],
    [.Nun, .Shin, .Bet, .Resh],
    [.Vav, .Nun, .Dalet, .Kaf, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Zayin, .He]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 39 ∧ verseTotal .Hebrew v1_398 = 2084 := ⟨rfl, rfl⟩

/-- Psalms 51:20 (Pym 33, 2469). -/
def v1_399 : VerseOf .Hebrew := [
    [.He, .Yod, .Tet, .Yod, .Bet, .He],
    [.Bet, .Resh, .Tsadi, .Vav, .Nun, .KafFinal],
    [.Alef, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Tav, .Bet, .Nun, .He],
    [.Het, .Vav, .Mem, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 33 ∧ verseTotal .Hebrew v1_399 = 2469 := ⟨rfl, rfl⟩
