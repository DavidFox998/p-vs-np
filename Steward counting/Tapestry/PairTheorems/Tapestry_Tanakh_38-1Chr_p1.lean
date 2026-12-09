/-!
# The Tapestry — Tanakh 38-1Chr, part 1 of 3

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


/-- 1 Chronicles 1:1 (Pym 9, 1102). -/
def v0_0 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Tav],
    [.Alef, .Nun, .Vav, .Shin]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 9 ∧ verseTotal .Hebrew v0_0 = 1102 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:2 (Pym 13, 560). -/
def v0_1 : VerseOf .Hebrew := [
    [.Qof, .Yod, .Nun, .NunFinal],
    [.Mem, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Yod, .Resh, .Dalet]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 13 ∧ verseTotal .Hebrew v0_1 = 560 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:3 (Pym 13, 958). -/
def v0_2 : VerseOf .Hebrew := [
    [.Het, .Nun, .Vav, .KafFinal],
    [.Mem, .Tav, .Vav, .Shin, .Lamed, .Het],
    [.Lamed, .Mem, .KafFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 13 ∧ verseTotal .Hebrew v0_2 = 958 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:4 (Pym 10, 942). -/
def v0_3 : VerseOf .Hebrew := [
    [.Nun, .Het],
    [.Shin, .MemFinal],
    [.Het, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 10 ∧ verseTotal .Hebrew v0_3 = 942 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:5 (Pym 35, 2465). -/
def v0_4 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Pe, .Tav],
    [.Gimel, .Mem, .Resh],
    [.Vav, .Mem, .Gimel, .Vav, .Gimel],
    [.Vav, .Mem, .Dalet, .Yod],
    [.Vav, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Bet, .Lamed],
    [.Vav, .Mem, .Shin, .KafFinal],
    [.Vav, .Tav, .Yod, .Resh, .Samekh]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 35 ∧ verseTotal .Hebrew v0_4 = 2465 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:6 (Pym 24, 1849). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Mem, .Resh],
    [.Alef, .Shin, .Kaf, .Nun, .Zayin],
    [.Vav, .Dalet, .Yod, .Pe, .Tav],
    [.Vav, .Tav, .Vav, .Gimel, .Resh, .Mem, .He]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 24 ∧ verseTotal .Hebrew v0_5 = 1849 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:7 (Pym 30, 2487). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .He],
    [.Vav, .Tav, .Resh, .Shin, .Yod, .Shin, .He],
    [.Kaf, .Tav, .Yod, .MemFinal],
    [.Vav, .Resh, .Vav, .Dalet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 30 ∧ verseTotal .Hebrew v0_6 = 2487 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:8 (Pym 22, 1113). -/
def v0_7 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .MemFinal],
    [.Kaf, .Vav, .Shin],
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Pe, .Vav, .Tet],
    [.Vav, .Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 22 ∧ verseTotal .Hebrew v0_7 = 1113 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:9 (Pym 47, 2543). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Kaf, .Vav, .Shin],
    [.Samekh, .Bet, .Alef],
    [.Vav, .Het, .Vav, .Yod, .Lamed, .He],
    [.Vav, .Samekh, .Bet, .Tav, .Alef],
    [.Vav, .Resh, .Ayin, .Mem, .Alef],
    [.Vav, .Samekh, .Bet, .Tav, .Kaf, .Alef],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Ayin, .Mem, .Alef],
    [.Shin, .Bet, .Alef],
    [.Vav, .Dalet, .Dalet, .NunFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 47 ∧ verseTotal .Hebrew v0_8 = 2543 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:10 (Pym 33, 2087). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Vav, .Shin],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Mem, .Resh, .Vav, .Dalet],
    [.He, .Vav, .Alef],
    [.He, .Het, .Lamed],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 33 ∧ verseTotal .Hebrew v0_9 = 2087 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:11 (Pym 42, 3037). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Dalet, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Nun, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .He, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Pe, .Tav, .Het, .Yod, .MemFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 42 ∧ verseTotal .Hebrew v0_10 = 3037 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:12 (Pym 43, 4777). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Tav, .Resh, .Samekh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Samekh, .Lamed, .Het, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 43 ∧ verseTotal .Hebrew v0_11 = 4777 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:13 (Pym 24, 1844). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .Ayin, .NunFinal],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Tav]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 24 ∧ verseTotal .Hebrew v0_12 = 1844 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:14 (Pym 26, 2091). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Resh, .Gimel, .Shin, .Yod]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 26 ∧ verseTotal .Hebrew v0_13 = 2091 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:15 (Pym 23, 1770). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Resh, .Qof, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Yod, .Nun, .Yod]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 23 ∧ verseTotal .Hebrew v0_14 = 1770 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:16 (Pym 25, 2255). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .Dalet, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Mem, .Tav, .Yod]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 25 ∧ verseTotal .Hebrew v0_15 = 2255 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:17 (Pym 45, 3166). -/
def v0_16 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Alef, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Vav, .Lamed, .Vav, .Dalet],
    [.Vav, .Alef, .Resh, .MemFinal],
    [.Vav, .Ayin, .Vav, .TsadiFinal],
    [.Vav, .Het, .Vav, .Lamed],
    [.Vav, .Gimel, .Tav, .Resh],
    [.Vav, .Mem, .Shin, .KafFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 45 ∧ verseTotal .Hebrew v0_16 = 3166 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:18 (Pym 27, 2455). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Het],
    [.Vav, .Shin, .Lamed, .Het],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Resh]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 27 ∧ verseTotal .Hebrew v0_17 = 2455 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:19 (Pym 51, 2387). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Ayin, .Bet, .Resh],
    [.Yod, .Lamed, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Pe, .Lamed, .Gimel],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Nun, .Pe, .Lamed, .Gimel, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Yod, .Qof, .Tet, .NunFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 51 ∧ verseTotal .Hebrew v0_18 = 2387 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:20 (Pym 37, 3298). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tet, .NunFinal],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Mem, .Vav, .Dalet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Tsadi, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Het]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 37 ∧ verseTotal .Hebrew v0_19 = 3298 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:21 (Pym 22, 1659). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Vav, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Zayin, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Qof, .Lamed, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 22 ∧ verseTotal .Hebrew v0_20 = 1659 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:22 (Pym 22, 1720). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Alef]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 22 ∧ verseTotal .Hebrew v0_21 = 1720 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:23 (Pym 35, 1914). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Pe, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Bet, .Bet],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Qof, .Tet, .NunFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 35 ∧ verseTotal .Hebrew v0_22 = 1914 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:24 (Pym 11, 1283). -/
def v0_23 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Alef, .Resh, .Pe, .Kaf, .Shin, .Dalet],
    [.Shin, .Lamed, .Het]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 11 ∧ verseTotal .Hebrew v0_23 = 1283 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:25 (Pym 9, 661). -/
def v0_24 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh],
    [.Pe, .Lamed, .Gimel],
    [.Resh, .Ayin, .Vav]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 9 ∧ verseTotal .Hebrew v0_24 = 661 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:26 (Pym 11, 1381). -/
def v0_25 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Vav, .Gimel],
    [.Nun, .Het, .Vav, .Resh],
    [.Tav, .Resh, .Het]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 11 ∧ verseTotal .Hebrew v0_25 = 1381 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:27 (Pym 12, 503). -/
def v0_26 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Resh, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 12 ∧ verseTotal .Hebrew v0_26 = 503 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:28 (Pym 19, 975). -/
def v0_27 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 19 ∧ verseTotal .Hebrew v0_27 = 975 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:29 (Pym 39, 2805). -/
def v0_28 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Nun, .Bet, .Yod, .Vav, .Tav],
    [.Vav, .Qof, .Dalet, .Resh],
    [.Vav, .Alef, .Dalet, .Bet, .Alef, .Lamed],
    [.Vav, .Mem, .Bet, .Shin, .MemFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 39 ∧ verseTotal .Hebrew v0_28 = 2805 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:30 (Pym 20, 1325). -/
def v0_29 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Mem, .Ayin],
    [.Vav, .Dalet, .Vav, .Mem, .He],
    [.Mem, .Shin, .Alef],
    [.Het, .Dalet, .Dalet],
    [.Vav, .Tav, .Yod, .Mem, .Alef]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 20 ∧ verseTotal .Hebrew v0_29 = 1325 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:31 (Pym 27, 1414). -/
def v0_30 : VerseOf .Hebrew := [
    [.Yod, .Tet, .Vav, .Resh],
    [.Nun, .Pe, .Yod, .Shin],
    [.Vav, .Qof, .Dalet, .Mem, .He],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 27 ∧ verseTotal .Hebrew v0_30 = 1414 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:32 (Pym 67, 4115). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Tet, .Vav, .Resh, .He],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Zayin, .Mem, .Resh, .NunFinal],
    [.Vav, .Yod, .Qof, .Shin, .NunFinal],
    [.Vav, .Mem, .Dalet, .NunFinal],
    [.Vav, .Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Qof],
    [.Vav, .Shin, .Vav, .Het],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Qof, .Shin, .NunFinal],
    [.Shin, .Bet, .Alef],
    [.Vav, .Dalet, .Dalet, .NunFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 67 ∧ verseTotal .Hebrew v0_31 = 4115 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:33 (Pym 46, 1460). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Pe, .He],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Vav, .Het, .Nun, .Vav, .KafFinal],
    [.Vav, .Alef, .Bet, .Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Lamed, .Dalet, .Ayin, .He],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Qof, .Tet, .Vav, .Resh, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 46 ∧ verseTotal .Hebrew v0_32 = 1460 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:34 (Pym 32, 2106). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 32 ∧ verseTotal .Hebrew v0_33 = 2106 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:35 (Pym 30, 1735). -/
def v0_34 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Vav, .Shin],
    [.Vav, .Yod, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Qof, .Resh, .Het]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 30 ∧ verseTotal .Hebrew v0_34 = 1735 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:36 (Pym 38, 2611). -/
def v0_35 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .Vav, .Mem, .Resh],
    [.Tsadi, .Pe, .Yod],
    [.Vav, .Gimel, .Ayin, .Tav, .MemFinal],
    [.Qof, .Nun, .Zayin],
    [.Vav, .Tav, .Mem, .Nun, .Ayin],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 38 ∧ verseTotal .Hebrew v0_35 = 2611 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:37 (Pym 21, 1445). -/
def v0_36 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Nun, .Het, .Tav],
    [.Zayin, .Resh, .Het],
    [.Shin, .Mem, .He],
    [.Vav, .Mem, .Zayin, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 21 ∧ verseTotal .Hebrew v0_36 = 1445 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:38 (Pym 41, 2479). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Lamed, .Vav, .Tet, .NunFinal],
    [.Vav, .Shin, .Vav, .Bet, .Lamed],
    [.Vav, .Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Nun, .He],
    [.Vav, .Dalet, .Yod, .Shin, .NunFinal],
    [.Vav, .Alef, .Tsadi, .Resh],
    [.Vav, .Dalet, .Yod, .Shin, .NunFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 41 ∧ verseTotal .Hebrew v0_37 = 2479 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:39 (Pym 29, 1554). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Tet, .NunFinal],
    [.Het, .Resh, .Yod],
    [.Vav, .He, .Vav, .Mem, .MemFinal],
    [.Vav, .Alef, .Het, .Vav, .Tav],
    [.Lamed, .Vav, .Tet, .NunFinal],
    [.Tav, .Mem, .Nun, .Ayin]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 29 ∧ verseTotal .Hebrew v0_38 = 1554 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:40 (Pym 45, 2108). -/
def v0_39 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Vav, .Bet, .Lamed],
    [.Ayin, .Lamed, .Yod, .NunFinal],
    [.Vav, .Mem, .Nun, .Het, .Tav],
    [.Vav, .Ayin, .Yod, .Bet, .Lamed],
    [.Shin, .Pe, .Yod],
    [.Vav, .Alef, .Vav, .Nun, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Yod, .He],
    [.Vav, .Ayin, .Nun, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 45 ∧ verseTotal .Hebrew v0_39 = 2108 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:41 (Pym 38, 2594). -/
def v0_40 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .He],
    [.Dalet, .Yod, .Shin, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Dalet, .Yod, .Shin, .Vav, .NunFinal],
    [.Het, .Mem, .Resh, .NunFinal],
    [.Vav, .Alef, .Shin, .Bet, .NunFinal],
    [.Vav, .Yod, .Tav, .Resh, .NunFinal],
    [.Vav, .Kaf, .Resh, .NunFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 38 ∧ verseTotal .Hebrew v0_40 = 2594 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:42 (Pym 34, 1664). -/
def v0_41 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Tsadi, .Resh],
    [.Bet, .Lamed, .He, .NunFinal],
    [.Vav, .Zayin, .Ayin, .Vav, .NunFinal],
    [.Yod, .Ayin, .Qof, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Yod, .Shin, .Vav, .NunFinal],
    [.Ayin, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Resh, .NunFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 34 ∧ verseTotal .Hebrew v0_41 = 1664 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:43 (Pym 65, 3241). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Lamed, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Shin, .MemFinal],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Dalet, .Nun, .He, .Bet, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 65 ∧ verseTotal .Hebrew v0_42 = 3241 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:44 (Pym 31, 2112). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Lamed, .Ayin],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Yod, .Vav, .Bet, .Bet],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het],
    [.Mem, .Bet, .Tsadi, .Resh, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 31 ∧ verseTotal .Hebrew v0_43 = 2112 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:45 (Pym 32, 2606). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .Vav, .Bet, .Bet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Het, .Vav, .Shin, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.He, .Tav, .Yod, .Mem, .Nun, .Yod]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 32 ∧ verseTotal .Hebrew v0_44 = 2606 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:46 (Pym 55, 3868). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Het, .Vav, .Shin, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.He, .Dalet, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Dalet, .Dalet],
    [.He, .Mem, .Kaf, .He],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Shin, .MemFinal],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Ayin, .Yod, .Vav, .Tav]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 55 ∧ verseTotal .Hebrew v0_45 = 3868 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:47 (Pym 27, 2459). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Shin, .Mem, .Lamed, .He],
    [.Mem, .Mem, .Shin, .Resh, .Qof, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 27 ∧ verseTotal .Hebrew v0_46 = 2459 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:48 (Pym 32, 3014). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Mem, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Resh, .Het, .Bet, .Vav, .Tav],
    [.He, .Nun, .He, .Resh]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 32 ∧ verseTotal .Hebrew v0_47 = 3014 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:49 (Pym 31, 2283). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Bet, .Vav, .Resh]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 31 ∧ verseTotal .Hebrew v0_48 = 2283 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:50 (Pym 60, 4672). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Het, .Nun, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.He, .Dalet, .Dalet],
    [.Vav, .Shin, .MemFinal],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Pe, .Ayin, .Yod],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav, .Vav],
    [.Mem, .He, .Yod, .Tet, .Bet, .Alef, .Lamed],
    [.Bet, .Tav],
    [.Mem, .Tet, .Resh, .Dalet],
    [.Bet, .Tav],
    [.Mem, .Yod],
    [.Zayin, .He, .Bet]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 60 ∧ verseTotal .Hebrew v0_49 = 4672 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:51 (Pym 44, 2520). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Tav, .Mem, .Nun, .Ayin],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Yod, .Tav, .Tav]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 44 ∧ verseTotal .Hebrew v0_50 = 2520 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:52 (Pym 26, 670). -/
def v0_51 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Pe, .Yod, .Nun, .NunFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 26 ∧ verseTotal .Hebrew v0_51 = 670 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:53 (Pym 23, 1340). -/
def v0_52 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Qof, .Nun, .Zayin],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Mem, .Bet, .Tsadi, .Resh]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 23 ∧ verseTotal .Hebrew v0_52 = 1340 := ⟨rfl, rfl⟩

/-- 1 Chronicles 1:54 (Pym 30, 856). -/
def v0_53 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Mem, .Gimel, .Dalet, .Yod, .Alef, .Lamed],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 30 ∧ verseTotal .Hebrew v0_53 = 856 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:1 (Pym 41, 2377). -/
def v0_54 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Vav, .Yod],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Zayin, .Bet, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 41 ∧ verseTotal .Hebrew v0_54 = 2377 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:2 (Pym 23, 1452). -/
def v0_55 : VerseOf .Hebrew := [
    [.Dalet, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Shin, .Resh]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 23 ∧ verseTotal .Hebrew v0_55 = 1452 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:3 (Pym 76, 4480). -/
def v0_56 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Resh],
    [.Vav, .Alef, .Vav, .Nun, .NunFinal],
    [.Vav, .Shin, .Lamed, .He],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Mem, .Bet, .Tav],
    [.Shin, .Vav, .Ayin],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 76 ∧ verseTotal .Hebrew v0_56 = 4480 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:4 (Pym 39, 3075). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Resh],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Pe, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Resh, .Het],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Het, .Mem, .Shin, .He]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 39 ∧ verseTotal .Hebrew v0_57 = 3075 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:5 (Pym 16, 876). -/
def v0_58 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .Het, .Mem, .Vav, .Lamed]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 16 ∧ verseTotal .Hebrew v0_58 = 876 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:6 (Pym 37, 1947). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Zayin, .Resh, .Het],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Yod, .Tav, .NunFinal],
    [.Vav, .He, .Yod, .Mem, .NunFinal],
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Vav, .Dalet, .Resh, .Ayin],
    [.Kaf, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin, .He]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 37 ∧ verseTotal .Hebrew v0_59 = 1947 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:7 (Pym 30, 2356). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Kaf, .Resh, .Mem, .Yod],
    [.Ayin, .Kaf, .Resh],
    [.Ayin, .Vav, .Kaf, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Het, .Resh, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 30 ∧ verseTotal .Hebrew v0_60 = 2356 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:8 (Pym 13, 821). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .He]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 13 ∧ verseTotal .Hebrew v0_61 = 821 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:9 (Pym 39, 2861). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Het, .Mem, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Vav, .Bet, .Yod]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 39 ∧ verseTotal .Hebrew v0_62 = 2861 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:10 (Pym 47, 2383). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Resh, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Nun, .Shin, .Yod, .Alef],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 47 ∧ verseTotal .Hebrew v0_63 = 2383 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:11 (Pym 32, 2159). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Shin, .Vav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .Alef],
    [.Vav, .Shin, .Lamed, .Mem, .Alef],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Zayin]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 32 ∧ verseTotal .Hebrew v0_64 = 2159 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:12 (Pym 30, 1487). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Zayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Bet, .Dalet],
    [.Vav, .Ayin, .Vav, .Bet, .Dalet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Yod]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 30 ∧ verseTotal .Hebrew v0_65 = 1487 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:13 (Pym 45, 2968). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Alef],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 45 ∧ verseTotal .Hebrew v0_66 = 2968 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:14 (Pym 20, 1415). -/
def v0_67 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Resh, .Dalet, .Yod],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 20 ∧ verseTotal .Hebrew v0_67 = 1415 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:15 (Pym 16, 1157). -/
def v0_68 : VerseOf .Hebrew := [
    [.Alef, .Tsadi, .MemFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Shin, .Bet, .Ayin, .Yod]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 16 ∧ verseTotal .Hebrew v0_68 = 1157 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:16 (Pym 48, 2617). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Tav, .Yod, .He, .MemFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Vav, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Vav, .Bet, .Nun, .Yod],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Alef, .Bet, .Shin, .Yod],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 48 ∧ verseTotal .Hebrew v0_69 = 2617 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:17 (Pym 36, 2429). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Shin, .Alef],
    [.Vav, .Alef, .Bet, .Yod],
    [.Ayin, .Mem, .Shin, .Alef],
    [.Yod, .Tav, .Resh],
    [.He, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed, .Yod]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 36 ∧ verseTotal .Hebrew v0_70 = 2429 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:18 (Pym 57, 3621). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Alef, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Yod, .Ayin, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod, .He],
    [.Yod, .Shin, .Resh],
    [.Vav, .Shin, .Vav, .Bet, .Bet],
    [.Vav, .Alef, .Resh, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 57 ∧ verseTotal .Hebrew v0_71 = 3621 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:19 (Pym 35, 3321). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Tav],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh, .Tav],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Het, .Vav, .Resh]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 35 ∧ verseTotal .Hebrew v0_72 = 3321 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:20 (Pym 32, 1725). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Het, .Vav, .Resh],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod],
    [.Vav, .Alef, .Vav, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 32 ∧ verseTotal .Hebrew v0_73 = 1725 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:21 (Pym 59, 3819). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Bet, .Alef],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Tav],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Qof, .Het, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Gimel, .Vav, .Bet]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 59 ∧ verseTotal .Hebrew v0_74 = 3819 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:22 (Pym 45, 3048). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Gimel, .Vav, .Bet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 45 ∧ verseTotal .Hebrew v0_75 = 3048 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:23 (Pym 64, 5690). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Gimel, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Vav, .Tav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Nun, .Tav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 64 ∧ verseTotal .Hebrew v0_76 = 5690 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:24 (Pym 54, 4815). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Mem, .Vav, .Tav],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Bet, .Kaf, .Lamed, .Bet],
    [.Alef, .Pe, .Resh, .Tav, .He],
    [.Vav, .Alef, .Shin, .Tav],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Bet, .Yod],
    [.Tav, .Qof, .Vav, .Ayin]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 54 ∧ verseTotal .Hebrew v0_77 = 4815 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:25 (Pym 47, 1930). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Het, .Mem, .Alef, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Resh, .MemFinal],
    [.Vav, .Bet, .Vav, .Nun, .He],
    [.Vav, .Alef, .Resh, .NunFinal],
    [.Vav, .Alef, .Tsadi, .MemFinal],
    [.Alef, .Het, .Yod, .He]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 47 ∧ verseTotal .Hebrew v0_78 = 1930 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:26 (Pym 35, 2444). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Shin, .He],
    [.Alef, .Het, .Resh, .Tav],
    [.Lamed, .Yod, .Resh, .Het, .Mem, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .He],
    [.Ayin, .Tet, .Resh, .He],
    [.He, .Yod, .Alef],
    [.Alef, .MemFinal],
    [.Alef, .Vav, .Nun, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 35 ∧ verseTotal .Hebrew v0_79 = 2444 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:27 (Pym 32, 1548). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .MemFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Resh, .Het, .Mem, .Alef, .Lamed],
    [.Mem, .Ayin, .TsadiFinal],
    [.Vav, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Ayin, .Qof, .Resh]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 32 ∧ verseTotal .Hebrew v0_80 = 1548 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:28 (Pym 36, 1635). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Vav, .Nun, .MemFinal],
    [.Shin, .Mem, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Yod],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Vav, .Resh]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 36 ∧ verseTotal .Hebrew v0_81 = 1635 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:29 (Pym 38, 3059). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Vav, .Resh],
    [.Alef, .Bet, .Yod, .He, .Yod, .Lamed],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Het, .Bet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Vav, .Lamed, .Yod, .Dalet]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 38 ∧ verseTotal .Hebrew v0_82 = 3059 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:30 (Pym 28, 1038). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Nun, .Dalet, .Bet],
    [.Samekh, .Lamed, .Dalet],
    [.Vav, .Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Samekh, .Lamed, .Dalet],
    [.Lamed, .Alef],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 28 ∧ verseTotal .Hebrew v0_83 = 1038 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:31 (Pym 34, 2464). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Shin, .Shin, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Shin, .NunFinal],
    [.Alef, .Het, .Lamed, .Yod]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 34 ∧ verseTotal .Hebrew v0_84 = 2464 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:32 (Pym 35, 2852). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Het, .Yod],
    [.Shin, .Mem, .Yod],
    [.Yod, .Tav, .Resh],
    [.Vav, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .Tav, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 35 ∧ verseTotal .Hebrew v0_85 = 2852 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:33 (Pym 31, 1523). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Pe, .Lamed, .Tav],
    [.Vav, .Zayin, .Zayin, .Alef],
    [.Alef, .Lamed, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Het, .Mem, .Alef, .Lamed]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 31 ∧ verseTotal .Hebrew v0_86 = 1523 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:34 (Pym 42, 3110). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Shin, .Shin, .NunFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Shin, .Shin, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Vav, .Shin, .Mem, .Vav],
    [.Yod, .Resh, .Het, .Ayin]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 42 ∧ verseTotal .Hebrew v0_87 = 3110 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:35 (Pym 36, 4018). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Shin, .Shin, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Yod, .Resh, .Het, .Ayin],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tav, .Yod]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 36 ∧ verseTotal .Hebrew v0_88 = 4018 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:36 (Pym 27, 2411). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .Yod],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Dalet]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 27 ∧ verseTotal .Hebrew v0_89 = 2411 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:37 (Pym 31, 1301). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Bet, .Dalet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Pe, .Lamed, .Lamed],
    [.Vav, .Alef, .Pe, .Lamed, .Lamed],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Bet, .Dalet]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 31 ∧ verseTotal .Hebrew v0_90 = 1301 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:38 (Pym 33, 1342). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Bet, .Dalet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 33 ∧ verseTotal .Hebrew v0_91 = 1342 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:39 (Pym 30, 1866). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Het, .Lamed, .TsadiFinal],
    [.Vav, .Het, .Lamed, .TsadiFinal],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Shin, .He]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 30 ∧ verseTotal .Hebrew v0_92 = 1866 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:40 (Pym 31, 2034). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Ayin, .Shin, .He],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Samekh, .Samekh, .Mem, .Yod],
    [.Vav, .Samekh, .Samekh, .Mem, .Yod],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 31 ∧ verseTotal .Hebrew v0_93 = 2034 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:41 (Pym 35, 2075). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Qof, .Mem, .Yod, .He],
    [.Vav, .Yod, .Qof, .Mem, .Yod, .He],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 35 ∧ verseTotal .Hebrew v0_94 = 2075 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:42 (Pym 49, 2090). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Het, .Yod],
    [.Yod, .Resh, .Het, .Mem, .Alef, .Lamed],
    [.Mem, .Yod, .Shin, .Ayin],
    [.Bet, .Kaf, .Resh, .Vav],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Zayin, .Yod, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Shin, .He],
    [.Alef, .Bet, .Yod],
    [.Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 49 ∧ verseTotal .Hebrew v0_95 = 2090 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:43 (Pym 24, 1898). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Tav, .Pe, .Het],
    [.Vav, .Resh, .Qof, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 24 ∧ verseTotal .Hebrew v0_96 = 1898 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:44 (Pym 36, 2705). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Het, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Yod, .Resh, .Qof, .Ayin, .MemFinal],
    [.Vav, .Resh, .Qof, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 36 ∧ verseTotal .Hebrew v0_97 = 2705 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:45 (Pym 24, 1467). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Shin, .Mem, .Yod],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Vav, .Resh]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 24 ∧ verseTotal .Hebrew v0_98 = 1467 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:46 (Pym 48, 3053). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .Pe, .He],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin],
    [.Kaf, .Lamed, .Bet],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Het, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Zayin, .Zayin],
    [.Vav, .Het, .Resh, .NunFinal],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Gimel, .Zayin, .Zayin]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 48 ∧ verseTotal .Hebrew v0_99 = 3053 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:47 (Pym 34, 1923). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Dalet, .Yod],
    [.Resh, .Gimel, .MemFinal],
    [.Vav, .Yod, .Vav, .Tav, .MemFinal],
    [.Vav, .Gimel, .Yod, .Shin, .NunFinal],
    [.Vav, .Pe, .Lamed, .Tet],
    [.Vav, .Ayin, .Yod, .Pe, .He],
    [.Vav, .Shin, .Ayin, .PeFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 34 ∧ verseTotal .Hebrew v0_100 = 1923 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:48 (Pym 25, 2216). -/
def v0_101 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Gimel, .Shin],
    [.Kaf, .Lamed, .Bet],
    [.Mem, .Ayin, .Kaf, .He],
    [.Yod, .Lamed, .Dalet],
    [.Shin, .Bet, .Resh],
    [.Vav, .Alef, .Tav],
    [.Tav, .Resh, .Het, .Nun, .He]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 25 ∧ verseTotal .Hebrew v0_101 = 2216 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:49 (Pym 46, 2590). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Shin, .Ayin, .PeFinal],
    [.Alef, .Bet, .Yod],
    [.Mem, .Dalet, .Mem, .Nun, .He],
    [.Alef, .Tav],
    [.Shin, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Mem, .Kaf, .Bet, .Nun, .He],
    [.Vav, .Alef, .Bet, .Yod],
    [.Gimel, .Bet, .Ayin, .Alef],
    [.Vav, .Bet, .Tav],
    [.Kaf, .Lamed, .Bet],
    [.Ayin, .Kaf, .Samekh, .He]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 46 ∧ verseTotal .Hebrew v0_102 = 2590 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:50 (Pym 42, 2742). -/
def v0_103 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Pe, .Resh, .Tav, .He],
    [.Shin, .Vav, .Bet, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 42 ∧ verseTotal .Hebrew v0_103 = 2742 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:51 (Pym 25, 1794). -/
def v0_104 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Mem, .Alef],
    [.Alef, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Het, .Resh, .PeFinal],
    [.Alef, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Gimel, .Dalet, .Resh]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 25 ∧ verseTotal .Hebrew v0_104 = 1794 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:52 (Pym 39, 2388). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Vav, .Bet, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .He],
    [.Het, .Tsadi, .Yod],
    [.He, .Mem, .Nun, .Het, .Vav, .Tav]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 39 ∧ verseTotal .Hebrew v0_105 = 2388 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:53 (Pym 62, 6115). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Tav, .Resh, .Yod],
    [.Vav, .He, .Pe, .Vav, .Tav, .Yod],
    [.Vav, .He, .Shin, .Mem, .Tav, .Yod],
    [.Vav, .He, .Mem, .Shin, .Resh, .Ayin, .Yod],
    [.Mem, .Alef, .Lamed, .He],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.He, .Tsadi, .Resh, .Ayin, .Tav, .Yod],
    [.Vav, .He, .Alef, .Shin, .Tav, .Alef, .Lamed, .Yod]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 62 ∧ verseTotal .Hebrew v0_106 = 6115 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:54 (Pym 47, 3602). -/
def v0_107 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .Alef],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .Tet, .Vav, .Pe, .Tav, .Yod],
    [.Ayin, .Tet, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Mem, .Nun, .Het, .Tav, .Yod],
    [.He, .Tsadi, .Resh, .Ayin, .Yod]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 47 ∧ verseTotal .Hebrew v0_107 = 3602 := ⟨rfl, rfl⟩

/-- 1 Chronicles 2:55 (Pym 65, 5934). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Yod, .Ayin, .Bet, .TsadiFinal],
    [.Tav, .Resh, .Ayin, .Tav, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Tav, .Yod, .MemFinal],
    [.Shin, .Vav, .Kaf, .Tav, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.He, .Qof, .Yod, .Nun, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Het, .Mem, .Tav],
    [.Alef, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Resh, .Kaf, .Bet]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 65 ∧ verseTotal .Hebrew v0_108 = 5934 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:1 (Pym 76, 3606). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Mem, .Nun, .NunFinal],
    [.Lamed, .Alef, .Het, .Yod, .Nun, .Ayin, .MemFinal],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod, .Tav],
    [.Shin, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Lamed, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .Yod, .Tav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 76 ∧ verseTotal .Hebrew v0_109 = 3606 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:2 (Pym 48, 3562). -/
def v0_110 : VerseOf .Hebrew := [
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Bet, .Tav],
    [.Tav, .Lamed, .Mem, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Shin, .Vav, .Resh],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Gimel, .Yod, .Tav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 48 ∧ verseTotal .Hebrew v0_110 = 3562 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:3 (Pym 35, 3039). -/
def v0_111 : VerseOf .Hebrew := [
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Lamed, .Alef, .Bet, .Yod, .Tet, .Lamed],
    [.He, .Shin, .Shin, .Yod],
    [.Yod, .Tav, .Resh, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Gimel, .Lamed, .He],
    [.Alef, .Shin, .Tav, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 35 ∧ verseTotal .Hebrew v0_111 = 3039 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:4 (Pym 62, 5551). -/
def v0_112 : VerseOf .Hebrew := [
    [.Shin, .Shin, .He],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Shin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 62 ∧ verseTotal .Hebrew v0_112 = 5551 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:5 (Pym 55, 4025). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Nun, .Vav, .Lamed, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Alef],
    [.Vav, .Shin, .Vav, .Bet, .Bet],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Bet, .Tav],
    [.Shin, .Vav, .Ayin],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod, .Alef, .Lamed]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 55 ∧ verseTotal .Hebrew v0_113 = 4025 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:6 (Pym 19, 849). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 19 ∧ verseTotal .Hebrew v0_114 = 849 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:7 (Pym 13, 379). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .He],
    [.Vav, .Nun, .Pe, .Gimel],
    [.Vav, .Yod, .Pe, .Yod, .Ayin]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 13 ∧ verseTotal .Hebrew v0_115 = 379 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:8 (Pym 24, 1519). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Alef, .Lamed, .Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet],
    [.Tav, .Shin, .Ayin, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 24 ∧ verseTotal .Hebrew v0_116 = 1519 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:9 (Pym 32, 1848). -/
def v0_117 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh],
    [.Alef, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 32 ∧ verseTotal .Hebrew v0_117 = 1848 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:10 (Pym 34, 1417). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Samekh, .Alef],
    [.Bet, .Nun, .Vav],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 34 ∧ verseTotal .Hebrew v0_118 = 1417 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:11 (Pym 23, 784). -/
def v0_119 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 23 ∧ verseTotal .Hebrew v0_119 = 784 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:12 (Pym 24, 1074). -/
def v0_120 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 24 ∧ verseTotal .Hebrew v0_120 = 1074 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:13 (Pym 22, 721). -/
def v0_121 : VerseOf .Hebrew := [
    [.Alef, .Het, .Zayin],
    [.Bet, .Nun, .Vav],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 22 ∧ verseTotal .Hebrew v0_121 = 721 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:14 (Pym 16, 545). -/
def v0_122 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 16 ∧ verseTotal .Hebrew v0_122 = 545 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:15 (Pym 52, 2836). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 52 ∧ verseTotal .Hebrew v0_123 = 2836 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:16 (Pym 27, 669). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Kaf, .Nun, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 27 ∧ verseTotal .Hebrew v0_124 = 669 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:17 (Pym 22, 1254). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Kaf, .Nun, .Yod, .He],
    [.Alef, .Samekh, .Resh],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 22 ∧ verseTotal .Hebrew v0_125 = 1254 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:18 (Pym 34, 1761). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .Resh, .MemFinal],
    [.Vav, .Pe, .Dalet, .Yod, .He],
    [.Vav, .Shin, .Nun, .Alef, .Tsadi, .Resh],
    [.Yod, .Qof, .Mem, .Yod, .He],
    [.He, .Vav, .Shin, .Mem, .Ayin],
    [.Vav, .Nun, .Dalet, .Bet, .Yod, .He]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 34 ∧ verseTotal .Hebrew v0_126 = 1761 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:19 (Pym 47, 2913). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Pe, .Dalet, .Yod, .He],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Bet, .NunFinal],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Vav, .Het, .Nun, .Nun, .Yod, .He],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .Tav],
    [.Alef, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 47 ∧ verseTotal .Hebrew v0_127 = 2913 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:20 (Pym 31, 1437). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Het, .Shin, .Bet, .He],
    [.Vav, .Alef, .He, .Lamed],
    [.Vav, .Bet, .Resh, .Kaf, .Yod, .He],
    [.Vav, .Het, .Samekh, .Dalet, .Yod, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Het, .Mem, .Shin]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 31 ∧ verseTotal .Hebrew v0_128 = 1437 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:21 (Pym 49, 2036). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Pe, .Lamed, .Tet, .Yod, .He],
    [.Vav, .Yod, .Shin, .Ayin, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Resh, .Pe, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Kaf, .Nun, .Yod, .He]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 49 ∧ verseTotal .Hebrew v0_129 = 2036 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:22 (Pym 50, 3311). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Kaf, .Nun, .Yod, .He],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Het, .Tet, .Vav, .Shin],
    [.Vav, .Yod, .Gimel, .Alef, .Lamed],
    [.Vav, .Bet, .Resh, .Yod, .Het],
    [.Vav, .Nun, .Ayin, .Resh, .Yod, .He],
    [.Vav, .Shin, .Pe, .Tet],
    [.Shin, .Shin, .He]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 50 ∧ verseTotal .Hebrew v0_130 = 3311 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:23 (Pym 33, 1784). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Nun, .Ayin, .Resh, .Yod, .He],
    [.Alef, .Lamed, .Yod, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Het, .Zayin, .Qof, .Yod, .He],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .Qof, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 33 ∧ verseTotal .Hebrew v0_131 = 1784 := ⟨rfl, rfl⟩

/-- 1 Chronicles 3:24 (Pym 55, 1713). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Dalet, .Yod, .Vav, .He, .Vav],
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Vav, .Pe, .Lamed, .Yod, .He],
    [.Vav, .Ayin, .Qof, .Vav, .Bet],
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Vav, .Dalet, .Lamed, .Yod, .He],
    [.Vav, .Ayin, .Nun, .Nun, .Yod],
    [.Shin, .Bet, .Ayin, .He]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 55 ∧ verseTotal .Hebrew v0_132 = 1713 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:1 (Pym 30, 1656). -/
def v0_133 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Pe, .Resh, .TsadiFinal],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod],
    [.Vav, .Het, .Vav, .Resh],
    [.Vav, .Shin, .Vav, .Bet, .Lamed]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 30 ∧ verseTotal .Hebrew v0_133 = 1656 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:2 (Pym 57, 4516). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Vav, .Bet, .Lamed],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Het, .Tav],
    [.Vav, .Yod, .Het, .Tav],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Het, .Vav, .Mem, .Yod],
    [.Vav, .Alef, .Tav],
    [.Lamed, .He, .Dalet],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Tsadi, .Resh, .Ayin, .Tav, .Yod]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 57 ∧ verseTotal .Hebrew v0_134 = 4516 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:3 (Pym 43, 2283). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Alef, .Bet, .Yod],
    [.Ayin, .Yod, .Tet, .MemFinal],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .Alef],
    [.Vav, .Yod, .Dalet, .Bet, .Shin],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Het, .Vav, .Tav, .MemFinal],
    [.He, .Tsadi, .Lamed, .Lamed, .Pe, .Vav, .Nun, .Yod]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 43 ∧ verseTotal .Hebrew v0_135 = 2283 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:4 (Pym 50, 2737). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Dalet, .Resh],
    [.Vav, .Ayin, .Zayin, .Resh],
    [.Alef, .Bet, .Yod],
    [.Het, .Vav, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Het, .Vav, .Resh],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Pe, .Resh, .Tav, .He],
    [.Alef, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 50 ∧ verseTotal .Hebrew v0_136 = 2737 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:5 (Pym 33, 2646). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Bet, .Yod],
    [.Tav, .Qof, .Vav, .Ayin],
    [.He, .Yod, .Vav],
    [.Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Lamed, .Alef, .He],
    [.Vav, .Nun, .Ayin, .Resh, .He]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 33 ∧ verseTotal .Hebrew v0_137 = 2646 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:6 (Pym 50, 4624). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Nun, .Ayin, .Resh, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Zayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Tav, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Het, .Shin, .Tav, .Resh, .Yod],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Ayin, .Resh, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 50 ∧ verseTotal .Hebrew v0_138 = 4624 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:7 (Pym 20, 1617). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .Lamed, .Alef, .He],
    [.Tsadi, .Resh, .Tav],
    [.Yod, .Tsadi, .Het, .Resh],
    [.Vav, .Alef, .Tav, .Nun, .NunFinal]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 20 ∧ verseTotal .Hebrew v0_139 = 1617 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:8 (Pym 41, 2687). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Vav, .TsadiFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Vav, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Bet, .Bet, .He],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Het, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Resh, .Vav, .MemFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 41 ∧ verseTotal .Hebrew v0_140 = 2687 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:9 (Pym 47, 2140). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Ayin, .Bet, .TsadiFinal],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Qof, .Resh, .Alef, .He],
    [.Shin, .Mem, .Vav],
    [.Yod, .Ayin, .Bet, .TsadiFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod],
    [.Bet, .Ayin, .Tsadi, .Bet]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 47 ∧ verseTotal .Hebrew v0_141 = 2140 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:10 (Pym 93, 7060). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Ayin, .Bet, .TsadiFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Bet, .Resh, .KafFinal],
    [.Tav, .Bet, .Resh, .Kaf, .Nun, .Yod],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .Yod],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Resh, .Ayin, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Tsadi, .Bet, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 93 ∧ verseTotal .Hebrew v0_142 = 7060 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:11 (Pym 34, 1898). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Vav, .Bet],
    [.Alef, .Het, .Yod],
    [.Shin, .Vav, .Het, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Het, .Yod, .Resh],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Alef, .Shin, .Tav, .Vav, .NunFinal]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 34 ∧ verseTotal .Hebrew v0_143 = 1898 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:12 (Pym 51, 4610). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Tav, .Vav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Resh, .Pe, .Alef],
    [.Vav, .Alef, .Tav],
    [.Pe, .Samekh, .Het],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Nun, .He],
    [.Alef, .Bet, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Nun, .Het, .Shin],
    [.Alef, .Lamed, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Resh, .Kaf, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 51 ∧ verseTotal .Hebrew v0_144 = 4610 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:13 (Pym 31, 2744). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Nun, .Zayin],
    [.Ayin, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.Het, .Tav, .Tav]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 31 ∧ verseTotal .Hebrew v0_145 = 2744 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:14 (Pym 55, 3583). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Vav, .Nun, .Tav, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh, .He],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Yod, .Alef],
    [.Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Resh, .Shin, .Yod, .MemFinal],
    [.He, .Yod, .Vav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 55 ∧ verseTotal .Hebrew v0_146 = 3583 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:15 (Pym 35, 1072). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Alef, .Lamed, .He],
    [.Vav, .Nun, .Ayin, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .He],
    [.Vav, .Qof, .Nun, .Zayin]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 35 ∧ verseTotal .Hebrew v0_147 = 1072 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:16 (Pym 29, 1538). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Zayin, .Yod, .PeFinal],
    [.Vav, .Zayin, .Yod, .Pe, .He],
    [.Tav, .Yod, .Resh, .Yod, .Alef],
    [.Vav, .Alef, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 29 ∧ verseTotal .Hebrew v0_148 = 1538 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:17 (Pym 54, 5268). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .He],
    [.Yod, .Tav, .Resh],
    [.Vav, .Mem, .Resh, .Dalet],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Vav, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Tav, .He, .Resh],
    [.Alef, .Tav],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Bet, .Het],
    [.Alef, .Bet, .Yod],
    [.Alef, .Shin, .Tav, .Mem, .Ayin]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 54 ∧ verseTotal .Hebrew v0_149 = 5268 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:18 (Pym 83, 5813). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.He, .Yod, .He, .Dalet, .Yod, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Dalet, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Bet, .Resh],
    [.Alef, .Bet, .Yod],
    [.Shin, .Vav, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Qof, .Vav, .Tav, .Yod, .Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Zayin, .Nun, .Vav, .Het],
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Tav, .Yod, .He],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Mem, .Resh, .Dalet]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 83 ∧ verseTotal .Hebrew v0_150 = 5813 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:19 (Pym 44, 3160). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Shin, .Tav],
    [.He, .Vav, .Dalet, .Yod, .He],
    [.Alef, .Het, .Vav, .Tav],
    [.Nun, .Het, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.He, .Gimel, .Resh, .Mem, .Yod],
    [.Vav, .Alef, .Shin, .Tav, .Mem, .Ayin],
    [.He, .Mem, .Ayin, .Kaf, .Tav, .Yod]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 44 ∧ verseTotal .Hebrew v0_151 = 3160 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:20 (Pym 48, 2898). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Yod, .Mem, .Vav, .NunFinal],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Nun, .He],
    [.Bet, .NunFinal],
    [.Het, .Nun, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Zayin, .Vav, .Het, .Tav],
    [.Vav, .Bet, .NunFinal],
    [.Zayin, .Vav, .Het, .Tav]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 48 ∧ verseTotal .Hebrew v0_152 = 2898 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:21 (Pym 58, 4130). -/
def v0_153 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Lamed, .He],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Resh],
    [.Alef, .Bet, .Yod],
    [.Lamed, .Kaf, .He],
    [.Vav, .Lamed, .Ayin, .Dalet, .He],
    [.Alef, .Bet, .Yod],
    [.Mem, .Resh, .Shin, .He],
    [.Vav, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.He, .Bet, .TsadiFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Bet, .Ayin]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 58 ∧ verseTotal .Hebrew v0_153 = 4130 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:22 (Pym 57, 3469). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Kaf, .Zayin, .Bet, .Alef],
    [.Vav, .Yod, .Vav, .Alef, .Shin],
    [.Vav, .Shin, .Resh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Lamed, .Vav],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Tav, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 57 ∧ verseTotal .Hebrew v0_154 = 3469 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:23 (Pym 44, 2498). -/
def v0_155 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.He, .Yod, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Nun, .Tet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Resh, .He],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 44 ∧ verseTotal .Hebrew v0_155 = 2498 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:24 (Pym 29, 1545). -/
def v0_156 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Nun, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Yod, .NunFinal],
    [.Yod, .Resh, .Yod, .Bet],
    [.Zayin, .Resh, .Het],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 29 ∧ verseTotal .Hebrew v0_156 = 1545 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:25 (Pym 20, 1376). -/
def v0_157 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Mem, .Bet, .Shin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Mem, .Shin, .Mem, .Ayin],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 20 ∧ verseTotal .Hebrew v0_157 = 1376 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:26 (Pym 30, 1430). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Shin, .Mem, .Ayin],
    [.Het, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Bet, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 30 ∧ verseTotal .Hebrew v0_158 = 1430 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:27 (Pym 65, 4607). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Shin, .Shin],
    [.Vav, .Lamed, .Alef, .Het, .Yod, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Resh, .Bet, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 65 ∧ verseTotal .Hebrew v0_159 = 4607 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:28 (Pym 26, 1702). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Mem, .Vav, .Lamed, .Dalet, .He],
    [.Vav, .Het, .Tsadi, .Resh],
    [.Shin, .Vav, .Ayin, .Lamed]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 26 ∧ verseTotal .Hebrew v0_160 = 1702 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:29 (Pym 17, 706). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Lamed, .He, .He],
    [.Vav, .Bet, .Ayin, .Tsadi, .MemFinal],
    [.Vav, .Bet, .Tav, .Vav, .Lamed, .Dalet]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 17 ∧ verseTotal .Hebrew v0_161 = 706 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:30 (Pym 20, 949). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Tav, .Vav, .Alef, .Lamed],
    [.Vav, .Bet, .Het, .Resh, .Mem, .He],
    [.Vav, .Bet, .Tsadi, .Yod, .Qof, .Lamed, .Gimel]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 20 ∧ verseTotal .Hebrew v0_162 = 949 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:31 (Pym 54, 3380). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Tsadi, .Resh],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Bet, .Resh, .Alef, .Yod],
    [.Vav, .Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 54 ∧ verseTotal .Hebrew v0_163 = 3380 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:32 (Pym 34, 2490). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Ayin, .Yod, .Tet, .MemFinal],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Tav, .Kaf, .NunFinal],
    [.Vav, .Ayin, .Shin, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Het, .Mem, .Shin]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 34 ∧ verseTotal .Hebrew v0_164 = 2490 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:33 (Pym 51, 3972). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Het, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Bet, .Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Vav, .He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 51 ∧ verseTotal .Hebrew v0_165 = 3972 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:34 (Pym 23, 987). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Vav, .Bet, .Bet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Vav, .Shin, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 23 ∧ verseTotal .Hebrew v0_166 = 987 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:35 (Pym 31, 1496). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Yod, .Alef, .Lamed]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 31 ∧ verseTotal .Hebrew v0_167 = 1496 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:36 (Pym 45, 1713). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Qof, .Bet, .He],
    [.Vav, .Yod, .Shin, .Vav, .Het, .Yod, .He],
    [.Vav, .Ayin, .Shin, .Yod, .He],
    [.Vav, .Ayin, .Dalet, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod, .He]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 45 ∧ verseTotal .Hebrew v0_168 = 1713 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:37 (Pym 36, 1842). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Yod, .Zayin, .Alef],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Ayin, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 36 ∧ verseTotal .Hebrew v0_169 = 1842 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:38 (Pym 46, 3625). -/
def v0_170 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Vav, .Tav],
    [.Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Pe, .Resh, .Tsadi, .Vav],
    [.Lamed, .Resh, .Vav, .Bet]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 46 ∧ verseTotal .Hebrew v0_170 = 3625 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:39 (Pym 37, 1694). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Mem, .Bet, .Vav, .Alef],
    [.Gimel, .Dalet, .Resh],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Zayin, .Resh, .Het],
    [.He, .Gimel, .Yod, .Alef],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Mem, .Resh, .Ayin, .He],
    [.Lamed, .Tsadi, .Alef, .Nun, .MemFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 37 ∧ verseTotal .Hebrew v0_171 = 1694 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:40 (Pym 59, 4104). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Resh, .Ayin, .He],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Tet, .Vav, .Bet],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Bet, .Tav],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Qof, .Tet, .Tav],
    [.Vav, .Shin, .Lamed, .Vav, .He],
    [.Kaf, .Yod],
    [.Mem, .NunFinal],
    [.Het, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 59 ∧ verseTotal .Hebrew v0_172 = 4104 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:41 (Pym 112, 6368). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .He],
    [.He, .Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Vav, .Tav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Shin, .Mem, .He],
    [.Vav, .Yod, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tav, .Het, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Ayin, .He],
    [.Lamed, .Tsadi, .Alef, .Nun, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 112 ∧ verseTotal .Hebrew v0_173 = 6368 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:42 (Pym 72, 4682). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Lamed, .He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Pe, .Lamed, .Tet, .Yod, .He],
    [.Vav, .Nun, .Ayin, .Resh, .Yod, .He],
    [.Vav, .Resh, .Pe, .Yod, .He],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 72 ∧ verseTotal .Hebrew v0_174 = 4682 := ⟨rfl, rfl⟩

/-- 1 Chronicles 4:43 (Pym 37, 2569). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Pe, .Lamed, .Tet, .He],
    [.Lamed, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 37 ∧ verseTotal .Hebrew v0_175 = 2569 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:1 (Pym 81, 4679). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Vav, .Bet, .Het, .Lamed, .Lamed, .Vav],
    [.Yod, .Tsadi, .Vav, .Ayin, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .He, .Tav, .Yod, .Het, .Shin],
    [.Lamed, .Bet, .Kaf, .Resh, .He]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 81 ∧ verseTotal .Hebrew v0_176 = 4679 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:2 (Pym 36, 955). -/
def v0_177 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Gimel, .Bet, .Resh],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .He, .Bet, .Kaf, .Resh, .He],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 36 ∧ verseTotal .Hebrew v0_177 = 955 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:3 (Pym 36, 1927). -/
def v0_178 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Vav, .Pe, .Lamed, .Vav, .Alef],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 36 ∧ verseTotal .Hebrew v0_178 = 1927 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:4 (Pym 28, 1140). -/
def v0_179 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Gimel, .Vav, .Gimel],
    [.Bet, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 28 ∧ verseTotal .Hebrew v0_179 = 1140 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:5 (Pym 20, 567). -/
def v0_180 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Kaf, .He],
    [.Bet, .Nun, .Vav],
    [.Resh, .Alef, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 20 ∧ verseTotal .Hebrew v0_180 = 567 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:6 (Pym 44, 3327). -/
def v0_181 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Tav, .Lamed, .Gimel, .Tav],
    [.Pe, .Lamed, .Nun, .Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 44 ∧ verseTotal .Hebrew v0_181 = 3327 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:7 (Pym 42, 3421). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Yod, .Vav],
    [.Bet, .He, .Tav, .Yod, .Het, .Shin],
    [.Lamed, .Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He, .Vav]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 42 ∧ verseTotal .Hebrew v0_182 = 3421 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:8 (Pym 46, 2089). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Zayin],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Ayin, .Resh, .Ayin, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Nun, .Bet, .Vav],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 46 ∧ verseTotal .Hebrew v0_183 = 2089 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:9 (Pym 49, 2910). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Zayin, .Resh, .Het],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Dalet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Dalet, .Bet, .Resh, .He],
    [.Lamed, .Mem, .NunFinal],
    [.He, .Nun, .He, .Resh],
    [.Pe, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Resh, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 49 ∧ verseTotal .Hebrew v0_184 = 2910 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:10 (Pym 63, 2565). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.He, .He, .Gimel, .Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Resh, .Het],
    [.Lamed, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 63 ∧ verseTotal .Hebrew v0_185 = 2565 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:11 (Pym 29, 1359). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Lamed, .Nun, .Gimel, .Dalet, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Ayin, .Dalet],
    [.Samekh, .Lamed, .Kaf, .He]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 29 ∧ verseTotal .Hebrew v0_186 = 1359 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:12 (Pym 30, 2274). -/
def v0_187 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Shin, .Pe, .MemFinal],
    [.He, .Mem, .Shin, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Nun, .Yod],
    [.Vav, .Shin, .Pe, .Tet],
    [.Bet, .Bet, .Shin, .NunFinal]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 30 ∧ verseTotal .Hebrew v0_187 = 2274 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:13 (Pym 53, 3007). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Vav, .Resh, .Yod],
    [.Vav, .Yod, .Ayin, .Kaf, .NunFinal],
    [.Vav, .Zayin, .Yod, .Ayin],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Shin, .Bet, .Ayin, .He]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 53 ∧ verseTotal .Hebrew v0_188 = 3007 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:14 (Pym 55, 1852). -/
def v0_189 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Het, .Yod, .Lamed],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Vav, .Het],
    [.Bet, .NunFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Bet, .NunFinal],
    [.Bet, .Vav, .Zayin]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 55 ∧ verseTotal .Hebrew v0_189 = 1852 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:15 (Pym 29, 1701). -/
def v0_190 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Gimel, .Vav, .Nun, .Yod],
    [.Resh, .Alef, .Shin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 29 ∧ verseTotal .Hebrew v0_190 = 1701 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:16 (Pym 43, 3472). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Vav, .Bet, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Gimel, .Resh, .Shin, .Yod],
    [.Shin, .Resh, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Tav, .Vav, .Tsadi, .Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 43 ∧ verseTotal .Hebrew v0_191 = 3472 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:17 (Pym 43, 2478). -/
def v0_192 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.He, .Tav, .Yod, .Het, .Shin, .Vav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 43 ∧ verseTotal .Hebrew v0_192 = 2478 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:18 (Pym 101, 6097). -/
def v0_193 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Gimel, .Dalet, .Yod],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Vav, .Dalet, .Resh, .Kaf, .Yod],
    [.Qof, .Shin, .Tav],
    [.Vav, .Lamed, .Mem, .Vav, .Dalet, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 101 ∧ verseTotal .Hebrew v0_193 = 6097 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:19 (Pym 35, 1644). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.He, .He, .Gimel, .Resh, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .Vav, .Resh],
    [.Vav, .Nun, .Pe, .Yod, .Shin],
    [.Vav, .Nun, .Vav, .Dalet, .Bet]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 35 ∧ verseTotal .Hebrew v0_194 = 1644 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:20 (Pym 72, 3141). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Nun, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.He, .He, .Gimel, .Resh, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Ayin, .Mem, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Ayin, .Qof, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Ayin, .Tav, .Vav, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Tet, .Het, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 72 ∧ verseTotal .Hebrew v0_195 = 3141 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:21 (Pym 68, 3468). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Het, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 68 ∧ verseTotal .Hebrew v0_196 = 3468 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:22 (Pym 47, 2159). -/
def v0_197 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Mem, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tav, .Het, .Tav, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Gimel, .Lamed, .He]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 47 ∧ verseTotal .Hebrew v0_197 = 2159 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:23 (Pym 55, 3704). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Bet, .Shin, .NunFinal],
    [.Ayin, .Dalet],
    [.Bet, .Ayin, .Lamed],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Shin, .Nun, .Yod, .Resh],
    [.Vav, .He, .Resh],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.He, .Mem, .He],
    [.Resh, .Bet, .Vav]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 55 ∧ verseTotal .Hebrew v0_198 = 3704 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:24 (Pym 93, 6169). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Vav, .Yod, .Shin, .Ayin, .Yod],
    [.Vav, .Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Mem, .Yod, .He],
    [.Vav, .He, .Vav, .Dalet, .Vav, .Yod, .He],
    [.Vav, .Yod, .Het, .Dalet, .Yod, .Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Shin, .Mem, .Vav, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 93 ∧ verseTotal .Hebrew v0_199 = 6169 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:25 (Pym 57, 2605). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Zayin, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 57 ∧ verseTotal .Hebrew v0_200 = 2605 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:26 (Pym 115, 7021). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Pe, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Tav, .Lamed, .Gimel, .Tav],
    [.Pe, .Lamed, .Nun, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Gimel, .Lamed, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Dalet, .Yod],
    [.Vav, .Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Lamed, .Het, .Lamed, .Het],
    [.Vav, .Het, .Bet, .Vav, .Resh],
    [.Vav, .He, .Resh, .Alef],
    [.Vav, .Nun, .He, .Resh],
    [.Gimel, .Vav, .Zayin, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 115 ∧ verseTotal .Hebrew v0_201 = 7021 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:27 (Pym 19, 1628). -/
def v0_202 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Qof, .He, .Tav],
    [.Vav, .Mem, .Resh, .Resh, .Yod]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 19 ∧ verseTotal .Hebrew v0_202 = 1628 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:28 (Pym 27, 1624). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Yod, .Tsadi, .He, .Resh],
    [.Vav, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 27 ∧ verseTotal .Hebrew v0_203 = 1624 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:29 (Pym 50, 2697). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Shin, .He],
    [.Vav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 50 ∧ verseTotal .Hebrew v0_204 = 2697 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:30 (Pym 34, 2019). -/
def v0_205 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.He, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Vav, .Ayin]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 34 ∧ verseTotal .Hebrew v0_205 = 2019 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:31 (Pym 31, 1624). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Vav, .Ayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Qof, .Yod],
    [.Vav, .Bet, .Qof, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Yod]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 31 ∧ verseTotal .Hebrew v0_206 = 1624 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:32 (Pym 34, 2127). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Het, .Yod, .He],
    [.Vav, .Zayin, .Resh, .Het, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Resh, .Yod, .Vav, .Tav]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 34 ∧ verseTotal .Hebrew v0_207 = 2127 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:33 (Pym 36, 2122). -/
def v0_208 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Yod, .Vav, .Tav],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 36 ∧ verseTotal .Hebrew v0_208 = 2122 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:34 (Pym 36, 1579). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 36 ∧ verseTotal .Hebrew v0_209 = 1579 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:35 (Pym 37, 1851). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Vav, .Het, .Nun, .NunFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 37 ∧ verseTotal .Hebrew v0_210 = 1851 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:36 (Pym 48, 3401). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Kaf, .He, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 48 ∧ verseTotal .Hebrew v0_211 = 3401 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:37 (Pym 36, 1759). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Alef, .Tav],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 36 ∧ verseTotal .Hebrew v0_212 = 1759 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:38 (Pym 34, 1736). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 34 ∧ verseTotal .Hebrew v0_213 = 1736 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:39 (Pym 35, 1898). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Vav, .Het, .Lamed, .Qof, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .He]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 35 ∧ verseTotal .Hebrew v0_214 = 1898 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:40 (Pym 35, 2461). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod, .He],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Tsadi, .Dalet, .Qof]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 35 ∧ verseTotal .Hebrew v0_215 = 2461 := ⟨rfl, rfl⟩

/-- 1 Chronicles 5:41 (Pym 45, 2204). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Tsadi, .Dalet, .Qof],
    [.He, .Lamed, .KafFinal],
    [.Bet, .He, .Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 45 ∧ verseTotal .Hebrew v0_216 = 2204 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:1 (Pym 18, 1612). -/
def v0_217 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Gimel, .Resh, .Shin, .MemFinal],
    [.Qof, .He, .Tav],
    [.Vav, .Mem, .Resh, .Resh, .Yod]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 18 ∧ verseTotal .Hebrew v0_217 = 1612 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:2 (Pym 25, 1917). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Yod]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 25 ∧ verseTotal .Hebrew v0_218 = 1917 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:3 (Pym 28, 1630). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 28 ∧ verseTotal .Hebrew v0_219 = 1630 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:4 (Pym 37, 2377). -/
def v0_220 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Vav, .Mem, .Shin, .Yod],
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 37 ∧ verseTotal .Hebrew v0_220 = 2377 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:5 (Pym 25, 1315). -/
def v0_221 : VerseOf .Hebrew := [
    [.Lamed, .Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Vav],
    [.Yod, .Het, .Tav],
    [.Bet, .Nun, .Vav],
    [.Zayin, .Mem, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 25 ∧ verseTotal .Hebrew v0_221 = 1315 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:6 (Pym 27, 1173). -/
def v0_222 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Alef, .Het],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Dalet, .Vav],
    [.Bet, .Nun, .Vav],
    [.Zayin, .Resh, .Het],
    [.Bet, .Nun, .Vav],
    [.Yod, .Alef, .Tav, .Resh, .Yod],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 27 ∧ verseTotal .Hebrew v0_222 = 1173 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:7 (Pym 28, 1496). -/
def v0_223 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet],
    [.Bet, .Nun, .Vav],
    [.Qof, .Resh, .Het],
    [.Bet, .Nun, .Vav],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 28 ∧ verseTotal .Hebrew v0_223 = 1496 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:8 (Pym 25, 796). -/
def v0_224 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Yod, .Samekh, .PeFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Samekh, .Yod, .Resh],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 25 ∧ verseTotal .Hebrew v0_224 = 796 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:9 (Pym 30, 1723). -/
def v0_225 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Bet, .Nun, .Vav],
    [.Alef, .Vav, .Resh, .Yod, .Alef, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Zayin, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 30 ∧ verseTotal .Hebrew v0_225 = 1723 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:10 (Pym 20, 1145). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Ayin, .Mem, .Shin, .Yod],
    [.Vav, .Alef, .Het, .Yod, .Mem, .Vav, .Tav]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 20 ∧ verseTotal .Hebrew v0_226 = 1145 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:11 (Pym 27, 1196). -/
def v0_227 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Tsadi, .Vav, .Pe, .Yod],
    [.Bet, .Nun, .Vav],
    [.Vav, .Nun, .Het, .Tav],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 27 ∧ verseTotal .Hebrew v0_227 = 1196 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:12 (Pym 23, 662). -/
def v0_228 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .Nun, .Vav],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 23 ∧ verseTotal .Hebrew v0_228 = 662 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:13 (Pym 22, 1062). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Bet, .Kaf, .Resh],
    [.Vav, .Shin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .He]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 22 ∧ verseTotal .Hebrew v0_229 = 1062 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:14 (Pym 31, 1368). -/
def v0_230 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Zayin, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 31 ∧ verseTotal .Hebrew v0_230 = 1368 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:15 (Pym 21, 996). -/
def v0_231 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Alef],
    [.Bet, .Nun, .Vav],
    [.Het, .Gimel, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Shin, .Yod, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 21 ∧ verseTotal .Hebrew v0_231 = 996 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:16 (Pym 41, 2174). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Mem, .Yod, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Shin, .Yod, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Nun, .Vav, .Het],
    [.He, .Alef, .Resh, .Vav, .NunFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 41 ∧ verseTotal .Hebrew v0_232 = 2174 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:17 (Pym 76, 5856). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Bet, .Shin, .Yod, .Resh],
    [.Ayin, .Dalet],
    [.Bet, .Nun, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav, .MemFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 76 ∧ verseTotal .Hebrew v0_233 = 5856 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:18 (Pym 48, 2330). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Qof, .He, .Tav, .Yod],
    [.He, .Yod, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Vav, .Resh, .Resh],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 48 ∧ verseTotal .Hebrew v0_234 = 2330 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:19 (Pym 25, 1138). -/
def v0_235 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Tav, .Vav, .Het]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 25 ∧ verseTotal .Hebrew v0_235 = 1138 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:20 (Pym 23, 1442). -/
def v0_236 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Tsadi, .Yod, .PeFinal],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Bet, .NunFinal],
    [.Mem, .Het, .Tav],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Shin, .Yod]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 23 ∧ verseTotal .Hebrew v0_236 = 1442 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:21 (Pym 27, 968). -/
def v0_237 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Nun, .Yod, .He]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 27 ∧ verseTotal .Hebrew v0_237 = 968 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:22 (Pym 23, 1748). -/
def v0_238 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 23 ∧ verseTotal .Hebrew v0_238 = 1748 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:23 (Pym 23, 1605). -/
def v0_239 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Yod, .Tsadi, .He, .Resh],
    [.Bet, .NunFinal],
    [.Qof, .He, .Tav],
    [.Bet, .NunFinal],
    [.Lamed, .Vav, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 23 ∧ verseTotal .Hebrew v0_239 = 1605 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:24 (Pym 36, 1406). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Alef, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Alef]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 36 ∧ verseTotal .Hebrew v0_240 = 1406 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:25 (Pym 21, 749). -/
def v0_241 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Shin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .He]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 21 ∧ verseTotal .Hebrew v0_241 = 749 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:26 (Pym 17, 921). -/
def v0_242 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Tav, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Yod, .He]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 17 ∧ verseTotal .Hebrew v0_242 = 921 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:27 (Pym 17, 1089). -/
def v0_243 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Zayin, .Mem, .He],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 17 ∧ verseTotal .Hebrew v0_243 = 1089 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:28 (Pym 16, 1163). -/
def v0_244 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Yod, .Het, .Tav],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Shin, .MemFinal],
    [.Bet, .NunFinal],
    [.Lamed, .Vav, .Yod]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 16 ∧ verseTotal .Hebrew v0_244 = 1163 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:29 (Pym 43, 2283). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Yod, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Vav, .KafFinal]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 43 ∧ verseTotal .Hebrew v0_245 = 2283 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:30 (Pym 21, 780). -/
def v0_246 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 21 ∧ verseTotal .Hebrew v0_246 = 780 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:31 (Pym 16, 899). -/
def v0_247 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Yod],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Resh]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 16 ∧ verseTotal .Hebrew v0_247 = 899 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:32 (Pym 23, 1148). -/
def v0_248 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Mem, .Het, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Vav, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Resh, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Lamed, .Vav, .Yod]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 23 ∧ verseTotal .Hebrew v0_248 = 1148 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:33 (Pym 38, 2192). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Tav, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 38 ∧ verseTotal .Hebrew v0_249 = 2192 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:34 (Pym 90, 5490). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .Qof, .Tet, .Yod, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 90 ∧ verseTotal .Hebrew v0_250 = 5490 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:35 (Pym 36, 1439). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .Nun, .Vav],
    [.Alef, .Bet, .Yod, .Shin, .Vav, .Ayin],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 36 ∧ verseTotal .Hebrew v0_251 = 1439 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:36 (Pym 20, 603). -/
def v0_252 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Yod],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Zayin, .Yod],
    [.Bet, .Nun, .Vav],
    [.Zayin, .Resh, .Het, .Yod, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 20 ∧ verseTotal .Hebrew v0_252 = 603 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:37 (Pym 25, 1122). -/
def v0_253 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Yod, .Vav, .Tav],
    [.Bet, .Nun, .Vav],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 25 ∧ verseTotal .Hebrew v0_253 = 1122 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:38 (Pym 16, 535). -/
def v0_254 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .Nun, .Vav],
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 16 ∧ verseTotal .Hebrew v0_254 = 535 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:39 (Pym 56, 3709). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Vav, .Shin, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Tet, .Yod, .Resh, .Vav, .Tav, .MemFinal],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .He, .MemFinal],
    [.He, .Yod, .He],
    [.He, .Gimel, .Vav, .Resh, .Lamed]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 56 ∧ verseTotal .Hebrew v0_255 = 3709 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:40 (Pym 40, 2991). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 40 ∧ verseTotal .Hebrew v0_256 = 2991 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:41 (Pym 32, 2506). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Dalet, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Tsadi, .Resh, .Yod, .He],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 32 ∧ verseTotal .Hebrew v0_257 = 2506 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:42 (Pym 69, 7051). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Qof, .Lamed, .Tet],
    [.Alef, .Tav],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav, .Mem, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 69 ∧ verseTotal .Hebrew v0_258 = 7051 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:43 (Pym 31, 3009). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Yod, .Lamed, .Zayin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 31 ∧ verseTotal .Hebrew v0_259 = 3009 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:44 (Pym 33, 4216). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 33 ∧ verseTotal .Hebrew v0_260 = 4216 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:45 (Pym 84, 8654). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Mem, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 84 ∧ verseTotal .Hebrew v0_261 = 8654 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:46 (Pym 53, 4517). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Mem, .Tet, .He],
    [.Mem, .Mem, .Het, .Tsadi, .Yod, .Tav],
    [.Mem, .Tet, .He],
    [.Het, .Tsadi, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 53 ∧ verseTotal .Hebrew v0_262 = 4517 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:47 (Pym 69, 6120). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 69 ∧ verseTotal .Hebrew v0_263 = 6120 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:48 (Pym 59, 3987). -/
def v0_264 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 59 ∧ verseTotal .Hebrew v0_264 = 3987 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:49 (Pym 35, 2922). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 35 ∧ verseTotal .Hebrew v0_265 = 2922 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:50 (Pym 76, 4620). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .He, .MemFinal],
    [.Bet, .Shin, .Mem, .Vav, .Tav]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 76 ∧ verseTotal .Hebrew v0_266 = 4620 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:51 (Pym 35, 2264). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 35 ∧ verseTotal .Hebrew v0_267 = 2264 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:52 (Pym 55, 5258). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Qof, .Lamed, .Tet],
    [.Alef, .Tav],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 55 ∧ verseTotal .Hebrew v0_268 = 5258 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:53 (Pym 37, 3686). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Qof, .Mem, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 37 ∧ verseTotal .Hebrew v0_269 = 3686 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:54 (Pym 35, 3540). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Tav],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 35 ∧ verseTotal .Hebrew v0_270 = 3540 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:55 (Pym 64, 6409). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Het, .Tsadi, .Yod, .Tav],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 64 ∧ verseTotal .Hebrew v0_271 = 6409 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:56 (Pym 62, 6623). -/
def v0_272 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Lamed, .NunFinal],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 62 ∧ verseTotal .Hebrew v0_272 = 6623 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:57 (Pym 39, 4672). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 39 ∧ verseTotal .Hebrew v0_273 = 4672 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:58 (Pym 32, 3551). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Nun, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 32 ∧ verseTotal .Hebrew v0_274 = 3551 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:59 (Pym 39, 3841). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Mem, .Shin, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 39 ∧ verseTotal .Hebrew v0_275 = 3841 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:60 (Pym 31, 3168). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Qof, .Qof],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Het, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 31 ∧ verseTotal .Hebrew v0_276 = 3168 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:61 (Pym 63, 6123). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Gimel, .Lamed, .Yod, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 63 ∧ verseTotal .Hebrew v0_277 = 6123 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:62 (Pym 55, 5084). -/
def v0_278 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Tav],
    [.Resh, .Mem, .Vav, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Alef, .Tav],
    [.Tav, .Bet, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 55 ∧ verseTotal .Hebrew v0_278 = 5084 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:63 (Pym 68, 5131). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav],
    [.Lamed, .Mem, .Zayin, .Resh, .Het],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Tsadi, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Tsadi, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 68 ∧ verseTotal .Hebrew v0_279 = 5131 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:64 (Pym 34, 3894). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Pe, .Ayin, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 34 ∧ verseTotal .Hebrew v0_280 = 3894 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:65 (Pym 45, 3749). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Alef, .Mem, .Vav, .Tav],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 45 ∧ verseTotal .Hebrew v0_281 = 3749 := ⟨rfl, rfl⟩

/-- 1 Chronicles 6:66 (Pym 34, 3407). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Ayin, .Zayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 34 ∧ verseTotal .Hebrew v0_282 = 3407 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:1 (Pym 34, 2734). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Tav, .Vav, .Lamed, .Ayin],
    [.Vav, .Pe, .Vav, .Alef, .He],
    [.Yod, .Shin, .Yod, .Bet],
    [.Vav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 34 ∧ verseTotal .Hebrew v0_283 = 2734 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:2 (Pym 105, 7887). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin],
    [.Ayin, .Zayin, .Yod],
    [.Vav, .Resh, .Pe, .Yod, .He],
    [.Vav, .Yod, .Resh, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Het, .Mem, .Yod],
    [.Vav, .Yod, .Bet, .Shin, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Tav, .Vav, .Lamed, .Ayin],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 105 ∧ verseTotal .Hebrew v0_284 = 7887 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:3 (Pym 55, 2273). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Yod],
    [.Yod, .Zayin, .Resh, .Het, .Yod, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Zayin, .Resh, .Het, .Yod, .He],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Yod, .He],
    [.Het, .Mem, .Shin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 55 ∧ verseTotal .Hebrew v0_285 = 2273 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:4 (Pym 62, 4358). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Resh, .Bet, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 62 ∧ verseTotal .Hebrew v0_286 = 4358 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:5 (Pym 53, 3916). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.Lamed, .Kaf, .Lamed]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 53 ∧ verseTotal .Hebrew v0_287 = 3916 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:6 (Pym 23, 1248). -/
def v0_288 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Lamed, .Ayin],
    [.Vav, .Bet, .Kaf, .Resh],
    [.Vav, .Yod, .Dalet, .Yod, .Ayin, .Alef, .Lamed],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 23 ∧ verseTotal .Hebrew v0_288 = 1248 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:7 (Pym 91, 6384). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Ayin],
    [.Alef, .Tsadi, .Bet, .Vav, .NunFinal],
    [.Vav, .Ayin, .Zayin, .Yod],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Yod, .Resh, .Yod],
    [.Het, .Mem, .Shin, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 91 ∧ verseTotal .Hebrew v0_289 = 6384 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:8 (Pym 71, 4321). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Kaf, .Resh],
    [.Zayin, .Mem, .Yod, .Resh, .He],
    [.Vav, .Yod, .Vav, .Ayin, .Shin],
    [.Vav, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Lamed, .Yod, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Ayin, .Mem, .Resh, .Yod],
    [.Vav, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Bet, .Yod, .He],
    [.Vav, .Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed, .Mem, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Kaf, .Resh]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 71 ∧ verseTotal .Hebrew v0_290 = 4321 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:9 (Pym 48, 4548). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.Lamed, .Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 48 ∧ verseTotal .Hebrew v0_291 = 4548 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:10 (Pym 61, 3428). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Yod, .Ayin, .Alef, .Lamed],
    [.Bet, .Lamed, .He, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Lamed, .He, .NunFinal],
    [.Yod, .Ayin, .Yod, .Shin],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .He, .Vav, .Dalet],
    [.Vav, .Kaf, .Nun, .Ayin, .Nun, .He],
    [.Vav, .Zayin, .Yod, .Tav, .NunFinal],
    [.Vav, .Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Alef, .Het, .Yod, .Shin, .Het, .Resh]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 61 ∧ verseTotal .Hebrew v0_292 = 3428 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:11 (Pym 63, 3459). -/
def v0_293 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Yod, .Ayin, .Alef, .Lamed],
    [.Lamed, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 63 ∧ verseTotal .Hebrew v0_293 = 3459 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:12 (Pym 23, 1521). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .MemFinal],
    [.Vav, .Het, .Pe, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Het, .Shin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Het, .Resh]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 23 ∧ verseTotal .Hebrew v0_294 = 1521 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:13 (Pym 35, 1648). -/
def v0_295 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Yod, .Het, .Tsadi, .Yod, .Alef, .Lamed],
    [.Vav, .Gimel, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .He, .He]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 35 ∧ verseTotal .Hebrew v0_295 = 1648 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:14 (Pym 49, 3079). -/
def v0_296 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Shin, .Resh, .Yod, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.He, .Alef, .Resh, .Mem, .Yod, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 49 ∧ verseTotal .Hebrew v0_296 = 3079 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:15 (Pym 61, 4349). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .Yod, .Resh],
    [.Lamed, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Het, .Pe, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Het, .Tav, .Vav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Vav, .Tav, .He, .Yod, .Nun, .He],
    [.Lamed, .Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 61 ∧ verseTotal .Hebrew v0_297 = 4349 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:16 (Pym 51, 4899). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Mem, .Ayin, .Kaf, .He],
    [.Alef, .Shin, .Tav],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Pe, .Resh, .Shin],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Shin, .Resh, .Shin],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Vav, .Resh, .Qof, .MemFinal]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 51 ∧ verseTotal .Hebrew v0_298 = 4899 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:17 (Pym 33, 1175). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Bet, .Dalet, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 33 ∧ verseTotal .Hebrew v0_299 = 1175 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:18 (Pym 38, 2879). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Tav, .Vav],
    [.He, .Mem, .Lamed, .Kaf, .Tav],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin, .He, .Vav, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Het, .Lamed, .He]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 38 ∧ verseTotal .Hebrew v0_300 = 2879 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:19 (Pym 32, 1289). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Yod, .Dalet, .Ayin],
    [.Alef, .Het, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Yod],
    [.Vav, .Alef, .Nun, .Yod, .Ayin, .MemFinal]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 32 ∧ verseTotal .Hebrew v0_301 = 1289 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:20 (Pym 44, 3331). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Vav, .Tav, .Lamed, .Het],
    [.Vav, .Bet, .Resh, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Vav, .Tav, .Het, .Tav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Lamed, .Ayin, .Dalet, .He],
    [.Bet, .Nun, .Vav],
    [.Vav, .Tav, .Het, .Tav],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 44 ∧ verseTotal .Hebrew v0_302 = 3331 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:21 (Pym 66, 4175). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Bet, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Vav, .Shin, .Vav, .Tav, .Lamed, .Het],
    [.Bet, .Nun, .Vav],
    [.Vav, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Resh, .Gimel, .Vav, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Gimel, .Tav],
    [.He, .Nun, .Vav, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 66 ∧ verseTotal .Hebrew v0_303 = 4175 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:22 (Pym 38, 1374). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Lamed],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Nun, .Het, .Mem, .Vav]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 38 ∧ verseTotal .Hebrew v0_304 = 1374 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:23 (Pym 50, 4358). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Bet, .Resh, .Yod, .Ayin, .He],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Ayin, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 50 ∧ verseTotal .Hebrew v0_305 = 4358 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:24 (Pym 47, 4879). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav, .Vav],
    [.Shin, .Alef, .Resh, .He],
    [.Vav, .Tav, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .Vav, .NunFinal],
    [.He, .Tav, .Het, .Tav, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Zayin, .NunFinal],
    [.Shin, .Alef, .Resh, .He]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 47 ∧ verseTotal .Hebrew v0_306 = 4879 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:25 (Pym 25, 1962). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Pe, .Het],
    [.Bet, .Nun, .Vav],
    [.Vav, .Resh, .Shin, .PeFinal],
    [.Vav, .Tav, .Lamed, .Het],
    [.Bet, .Nun, .Vav],
    [.Vav, .Tav, .Het, .NunFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 25 ∧ verseTotal .Hebrew v0_307 = 1962 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:26 (Pym 25, 914). -/
def v0_308 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Dalet, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 25 ∧ verseTotal .Hebrew v0_308 = 914 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:27 (Pym 14, 613). -/
def v0_309 : VerseOf .Hebrew := [
    [.Nun, .Vav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 14 ∧ verseTotal .Hebrew v0_309 = 613 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:28 (Pym 70, 5335). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Vav, .Mem, .Shin, .Bet, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Lamed, .Mem, .Zayin, .Resh, .Het],
    [.Nun, .Ayin, .Resh, .NunFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .Resh, .Bet],
    [.Gimel, .Zayin, .Resh],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Shin, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Yod, .He],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 70 ∧ verseTotal .Hebrew v0_310 = 5335 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:29 (Pym 78, 5224). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .NunFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Tav, .Ayin, .Nun, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Mem, .Gimel, .Dalet, .Vav],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Bet, .Alef, .Lamed, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 78 ∧ verseTotal .Hebrew v0_311 = 5224 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:30 (Pym 35, 2589). -/
def v0_312 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Nun, .He],
    [.Vav, .Yod, .Shin, .Vav, .He],
    [.Vav, .Yod, .Shin, .Vav, .Yod],
    [.Vav, .Bet, .Resh, .Yod, .Ayin, .He],
    [.Vav, .Shin, .Resh, .Het],
    [.Alef, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 35 ∧ verseTotal .Hebrew v0_312 = 2589 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:31 (Pym 30, 1342). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Resh, .Yod, .Ayin, .He],
    [.Het, .Bet, .Resh],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Bet, .Resh, .Zayin, .Vav, .Tav]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 30 ∧ verseTotal .Hebrew v0_313 = 1342 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:32 (Pym 41, 3854). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Het, .Bet, .Resh],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Pe, .Lamed, .Tet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Mem, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Ayin, .Alef],
    [.Alef, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 41 ∧ verseTotal .Hebrew v0_314 = 3854 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:33 (Pym 31, 1449). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Pe, .Lamed, .Tet],
    [.Pe, .Samekh, .KafFinal],
    [.Vav, .Bet, .Mem, .He, .Lamed],
    [.Vav, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Pe, .Lamed, .Tet]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 31 ∧ verseTotal .Hebrew v0_315 = 1449 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:34 (Pym 24, 1124). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Resh],
    [.Alef, .Het, .Yod],
    [.Vav, .Resh, .Vav, .He, .Gimel, .He],
    [.Yod, .Het, .Bet, .He],
    [.Vav, .Alef, .Resh, .MemFinal]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 24 ∧ verseTotal .Hebrew v0_316 = 1124 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:35 (Pym 27, 1300). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.He, .Lamed, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Tsadi, .Vav, .Pe, .Het],
    [.Vav, .Yod, .Mem, .Nun, .Ayin],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Vav, .Ayin, .Mem, .Lamed]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 27 ∧ verseTotal .Hebrew v0_317 = 1300 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:36 (Pym 30, 1755). -/
def v0_318 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Vav, .Pe, .Het],
    [.Samekh, .Vav, .Het],
    [.Vav, .Het, .Resh, .Nun, .Pe, .Resh],
    [.Vav, .Shin, .Vav, .Ayin, .Lamed],
    [.Vav, .Bet, .Resh, .Yod],
    [.Vav, .Yod, .Mem, .Resh, .He]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 30 ∧ verseTotal .Hebrew v0_318 = 1755 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:37 (Pym 26, 2177). -/
def v0_319 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Resh],
    [.Vav, .He, .Vav, .Dalet],
    [.Vav, .Shin, .Mem, .Alef],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Vav, .Yod, .Tav, .Resh, .NunFinal],
    [.Vav, .Bet, .Alef, .Resh, .Alef]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 26 ∧ verseTotal .Hebrew v0_319 = 2177 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:38 (Pym 20, 1262). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Tav, .Resh],
    [.Yod, .Pe, .Nun, .He],
    [.Vav, .Pe, .Samekh, .Pe, .He],
    [.Vav, .Alef, .Resh, .Alef]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 20 ∧ verseTotal .Hebrew v0_320 = 1262 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:39 (Pym 21, 790). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Alef],
    [.Alef, .Resh, .Het],
    [.Vav, .Het, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Resh, .Tsadi, .Yod, .Alef]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 21 ∧ verseTotal .Hebrew v0_321 = 790 := ⟨rfl, rfl⟩

/-- 1 Chronicles 7:40 (Pym 89, 6842). -/
def v0_322 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Bet, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.Bet, .Tsadi, .Bet, .Alef],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 89 ∧ verseTotal .Hebrew v0_322 = 6842 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:1 (Pym 39, 2520). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Lamed, .Ayin],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Alef, .Shin, .Bet, .Lamed],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Alef, .Het, .Resh, .Het],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 39 ∧ verseTotal .Hebrew v0_323 = 2520 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:2 (Pym 20, 1026). -/
def v0_324 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Het, .He],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Resh, .Pe, .Alef],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 20 ∧ verseTotal .Hebrew v0_324 = 1026 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:3 (Pym 27, 720). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Ayin],
    [.Alef, .Dalet, .Resh],
    [.Vav, .Gimel, .Resh, .Alef],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Dalet]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 27 ∧ verseTotal .Hebrew v0_325 = 720 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:4 (Pym 17, 640). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Nun, .Ayin, .Mem, .NunFinal],
    [.Vav, .Alef, .Het, .Vav, .Het]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 17 ∧ verseTotal .Hebrew v0_326 = 640 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:5 (Pym 15, 992). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Resh, .Alef],
    [.Vav, .Shin, .Pe, .Vav, .Pe, .NunFinal],
    [.Vav, .Het, .Vav, .Resh, .MemFinal]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 15 ∧ verseTotal .Hebrew v0_327 = 992 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:6 (Pym 45, 2181). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Het, .Vav, .Dalet],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Gimel, .Bet, .Ayin],
    [.Vav, .Yod, .Gimel, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Het, .Tav]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 45 ∧ verseTotal .Hebrew v0_328 = 2181 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:7 (Pym 40, 1524). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Mem, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .He],
    [.Vav, .Gimel, .Resh, .Alef],
    [.He, .Vav, .Alef],
    [.He, .Gimel, .Lamed, .MemFinal],
    [.Vav, .He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Alef],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Het, .Dalet]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 40 ∧ verseTotal .Hebrew v0_329 = 1524 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:8 (Pym 44, 3264). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Bet, .Shin, .Dalet, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .NunFinal],
    [.Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Ayin, .Resh, .Alef],
    [.Nun, .Shin, .Yod, .Vav]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 44 ∧ verseTotal .Hebrew v0_330 = 3264 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:9 (Pym 41, 3391). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Mem, .NunFinal],
    [.Het, .Dalet, .Shin],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Bet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Bet, .Yod, .Alef],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Shin, .Alef],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 41 ∧ verseTotal .Hebrew v0_331 = 3391 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:10 (Pym 36, 3041). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Ayin, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Kaf, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Resh, .Mem, .He],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 36 ∧ verseTotal .Hebrew v0_332 = 3041 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:11 (Pym 27, 1508). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Het, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Pe, .Ayin, .Lamed]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 27 ∧ verseTotal .Hebrew v0_333 = 1508 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:12 (Pym 44, 2804). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Pe, .Ayin, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Mem, .Shin, .Ayin, .MemFinal],
    [.Vav, .Shin, .Mem, .Dalet],
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Vav, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Dalet],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 44 ∧ verseTotal .Hebrew v0_334 = 2804 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:13 (Pym 50, 3542). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Ayin, .He],
    [.Vav, .Shin, .Mem, .Ayin],
    [.He, .Mem, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.He, .Mem, .He],
    [.He, .Bet, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Gimel, .Tav]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 50 ∧ verseTotal .Hebrew v0_335 = 3542 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:14 (Pym 14, 1393). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Shin, .Qof],
    [.Vav, .Yod, .Resh, .Mem, .Vav, .Tav]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 14 ∧ verseTotal .Hebrew v0_336 = 1393 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:15 (Pym 14, 594). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Bet, .Dalet, .Yod, .He],
    [.Vav, .Ayin, .Resh, .Dalet],
    [.Vav, .Ayin, .Dalet, .Resh]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 14 ∧ verseTotal .Hebrew v0_337 = 594 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:16 (Pym 24, 888). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Pe, .He],
    [.Vav, .Yod, .Vav, .Het, .Alef],
    [.Bet, .Nun, .Yod],
    [.Bet, .Resh, .Yod, .Ayin, .He]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 24 ∧ verseTotal .Hebrew v0_338 = 888 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:17 (Pym 20, 797). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Bet, .Dalet, .Yod, .He],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Vav, .Het, .Zayin, .Qof, .Yod],
    [.Vav, .Het, .Bet, .Resh]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 20 ∧ verseTotal .Hebrew v0_339 = 797 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:18 (Pym 26, 934). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Resh, .Yod],
    [.Vav, .Yod, .Zayin, .Lamed, .Yod, .Alef, .He],
    [.Vav, .Yod, .Vav, .Bet, .Bet],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Pe, .Ayin, .Lamed]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 26 ∧ verseTotal .Hebrew v0_340 = 934 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:19 (Pym 15, 438). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod],
    [.Vav, .Zayin, .Bet, .Dalet, .Yod]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 15 ∧ verseTotal .Hebrew v0_341 = 438 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:20 (Pym 18, 791). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Ayin, .Nun, .Yod],
    [.Vav, .Tsadi, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Lamed, .Yod, .Alef, .Lamed]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 18 ∧ verseTotal .Hebrew v0_342 = 791 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:21 (Pym 23, 1747). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet, .Yod, .He],
    [.Vav, .Bet, .Resh, .Alef, .Yod, .He],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Yod]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 23 ∧ verseTotal .Hebrew v0_343 = 1747 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:22 (Pym 15, 802). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .NunFinal],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Vav, .Alef, .Lamed, .Yod, .Alef, .Lamed]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 15 ∧ verseTotal .Hebrew v0_344 = 802 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:23 (Pym 15, 495). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod],
    [.Vav, .Het, .Nun, .NunFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 15 ∧ verseTotal .Hebrew v0_345 = 495 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:24 (Pym 18, 1226). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Het, .Nun, .Nun, .Yod, .He],
    [.Vav, .Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Nun, .Tav, .Tav, .Yod, .He]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 18 ∧ verseTotal .Hebrew v0_346 = 1226 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:25 (Pym 18, 1054). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Dalet, .Yod, .He],
    [.Vav, .Pe, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Shin, .Shin, .Qof]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 18 ∧ verseTotal .Hebrew v0_347 = 1054 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:26 (Pym 18, 1906). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Shin, .Resh, .Yod],
    [.Vav, .Shin, .Het, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Tav, .Lamed, .Yod, .He]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 18 ∧ verseTotal .Hebrew v0_348 = 1906 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:27 (Pym 24, 1216). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh, .Shin, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Yod, .He],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Het, .MemFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 24 ∧ verseTotal .Hebrew v0_349 = 1216 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:28 (Pym 37, 3359). -/
def v0_350 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 37 ∧ verseTotal .Hebrew v0_350 = 3359 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:29 (Pym 30, 1789). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav, .Vav],
    [.Mem, .Ayin, .Kaf, .He]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 30 ∧ verseTotal .Hebrew v0_351 = 1789 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:30 (Pym 30, 1317). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Vav, .Qof, .Yod, .Shin],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.Vav, .Nun, .Dalet, .Bet]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 30 ∧ verseTotal .Hebrew v0_352 = 1317 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:31 (Pym 14, 483). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Dalet, .Vav, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Zayin, .Kaf, .Resh]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 14 ∧ verseTotal .Hebrew v0_353 = 483 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:32 (Pym 49, 2722). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Lamed, .Vav, .Tav],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Mem, .Alef, .He],
    [.Vav, .Alef, .PeFinal],
    [.He, .Mem, .He],
    [.Nun, .Gimel, .Dalet],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 49 ∧ verseTotal .Hebrew v0_354 = 2722 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:33 (Pym 73, 5820). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Resh],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Qof, .Yod, .Shin],
    [.Vav, .Qof, .Yod, .Shin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Shin, .Vav, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Bet, .Ayin, .Lamed]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 73 ∧ verseTotal .Hebrew v0_355 = 5820 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:34 (Pym 35, 1824). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Resh, .Yod, .Bet],
    [.Bet, .Ayin, .Lamed],
    [.Vav, .Mem, .Resh, .Yod, .Bet],
    [.Bet, .Ayin, .Lamed],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .He]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 35 ∧ verseTotal .Hebrew v0_356 = 1824 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:35 (Pym 26, 1484). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Yod, .Kaf, .He],
    [.Pe, .Yod, .Tav, .Vav, .NunFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Alef, .Resh, .Ayin],
    [.Vav, .Alef, .Het, .Zayin]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 26 ∧ verseTotal .Hebrew v0_357 = 1484 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:36 (Pym 66, 4130). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Zayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .He, .Vav, .Ayin, .Dalet, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Mem, .Tav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Vav, .Zayin, .Mem, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Vav, .Tsadi, .Alef]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 66 ∧ verseTotal .Hebrew v0_358 = 4130 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:37 (Pym 36, 1708). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Tsadi, .Alef],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Ayin, .Alef],
    [.Resh, .Pe, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Ayin, .Shin, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 36 ∧ verseTotal .Hebrew v0_359 = 1708 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:38 (Pym 65, 3875). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Tsadi, .Lamed],
    [.Shin, .Shin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .Qof, .MemFinal],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He],
    [.Vav, .Het, .Nun, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tsadi, .Lamed]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 65 ∧ verseTotal .Hebrew v0_360 = 3875 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:39 (Pym 39, 2430). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Qof],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Yod, .Ayin, .Vav, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet],
    [.He, .Shin, .Lamed, .Shin, .Yod]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 39 ∧ verseTotal .Hebrew v0_361 = 2430 := ⟨rfl, rfl⟩

/-- 1 Chronicles 8:40 (Pym 72, 3234). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Gimel, .Bet, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Qof, .Shin, .Tav],
    [.Vav, .Mem, .Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Mem, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 72 ∧ verseTotal .Hebrew v0_362 = 3234 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:1 (Pym 57, 3312). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Tav, .Yod, .Het, .Shin, .Vav],
    [.Vav, .He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Gimel, .Lamed, .Vav],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Bet, .Mem, .Ayin, .Lamed, .MemFinal]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 57 ∧ verseTotal .Hebrew v0_363 = 3312 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:2 (Pym 54, 3604). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 54 ∧ verseTotal .Hebrew v0_364 = 3604 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:3 (Pym 49, 2294). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 49 ∧ verseTotal .Hebrew v0_365 = 2294 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:4 (Pym 44, 2066). -/
def v0_366 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Tav, .Yod],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 44 ∧ verseTotal .Hebrew v0_366 = 2066 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:5 (Pym 24, 1199). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Shin, .Yod, .Lamed, .Vav, .Nun, .Yod],
    [.Ayin, .Shin, .Yod, .He],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Vav, .Bet, .Nun, .Yod, .Vav]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 24 ∧ verseTotal .Hebrew v0_367 = 1199 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:6 (Pym 32, 2433). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Zayin, .Resh, .Het],
    [.Yod, .Ayin, .Vav, .Alef, .Lamed],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Tav, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 32 ∧ verseTotal .Hebrew v0_368 = 2433 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:7 (Pym 36, 1130). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Samekh, .Lamed, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.He, .Vav, .Dalet, .Vav, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Samekh, .Nun, .Alef, .He]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 36 ∧ verseTotal .Hebrew v0_369 = 1130 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:8 (Pym 53, 2256). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Kaf, .Resh, .Yod],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Bet, .Nun, .Yod, .He]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 53 ∧ verseTotal .Hebrew v0_370 = 2256 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:9 (Pym 58, 5519). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 58 ∧ verseTotal .Hebrew v0_371 = 5519 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:10 (Pym 27, 670). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Yod, .He],
    [.Vav, .Yod, .He, .Vav, .Yod, .Resh, .Yod, .Bet],
    [.Vav, .Yod, .Kaf, .Yod, .NunFinal]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 27 ∧ verseTotal .Hebrew v0_372 = 670 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:11 (Pym 53, 2583). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .NunFinal],
    [.Mem, .Resh, .Yod, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 53 ∧ verseTotal .Hebrew v0_373 = 2583 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:12 (Pym 63, 3710). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Bet, .NunFinal],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Mem, .Ayin, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Het, .Zayin, .Resh, .He],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .Mem, .Yod, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 63 ∧ verseTotal .Hebrew v0_374 = 3710 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:13 (Pym 63, 4849). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 63 ∧ verseTotal .Hebrew v0_375 = 4849 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:14 (Pym 43, 2438). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Shin, .Vav, .Bet],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 43 ∧ verseTotal .Hebrew v0_376 = 2438 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:15 (Pym 36, 2103). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Bet, .Qof, .Resh],
    [.Het, .Resh, .Shin],
    [.Vav, .Gimel, .Lamed, .Lamed],
    [.Vav, .Mem, .Tav, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Alef],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .PeFinal]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 36 ∧ verseTotal .Hebrew v0_377 = 2103 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:16 (Pym 60, 3000). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Gimel, .Lamed, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Vav, .Bet, .Resh, .Kaf, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Tsadi, .Resh, .Yod],
    [.Nun, .Tet, .Vav, .Pe, .Tav, .Yod]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 60 ∧ verseTotal .Hebrew v0_378 = 3000 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:17 (Pym 41, 2393). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Ayin, .Qof, .Vav, .Bet],
    [.Vav, .Tet, .Lamed, .Mem, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 41 ∧ verseTotal .Hebrew v0_379 = 2393 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:18 (Pym 40, 2384). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet],
    [.He, .Nun, .He],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.He, .Mem, .He],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Nun, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 40 ∧ verseTotal .Hebrew v0_380 = 2384 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:19 (Pym 94, 4952). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Qof, .Vav, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.He, .Qof, .Resh, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Ayin, .Bet, .Vav, .Dalet, .He],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Lamed],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Mem, .Bet, .Vav, .Alef]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 94 ∧ verseTotal .Hebrew v0_381 = 4952 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:20 (Pym 37, 1168). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 37 ∧ verseTotal .Hebrew v0_382 = 1168 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:21 (Pym 27, 1963). -/
def v0_383 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .Mem, .Yod, .He],
    [.Shin, .Ayin, .Resh],
    [.Pe, .Tav, .Het],
    [.Lamed, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 27 ∧ verseTotal .Hebrew v0_383 = 1963 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:22 (Pym 77, 5311). -/
def v0_384 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.He, .Bet, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Samekh, .Pe, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Bet, .Het, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.He, .Mem, .He],
    [.Yod, .Samekh, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Alef, .He],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .Tav, .MemFinal]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 77 ∧ verseTotal .Hebrew v0_384 = 5311 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:23 (Pym 40, 2856). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Vav, .Tav]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 40 ∧ verseTotal .Hebrew v0_385 = 2856 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:24 (Pym 37, 2186). -/
def v0_386 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.Yod, .He, .Yod, .Vav],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.Yod, .Mem, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Nun, .Gimel, .Bet, .He]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 37 ∧ verseTotal .Hebrew v0_386 = 2186 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:25 (Pym 39, 2528). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 39 ∧ verseTotal .Hebrew v0_387 = 2528 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:26 (Pym 63, 4032). -/
def v0_388 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.He, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Gimel, .Bet, .Resh, .Yod],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 63 ∧ verseTotal .Hebrew v0_388 = 4032 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:27 (Pym 52, 3614). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Vav, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Pe, .Tav, .Het],
    [.Vav, .Lamed, .Bet, .Qof, .Resh],
    [.Lamed, .Bet, .Qof, .Resh]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 52 ∧ verseTotal .Hebrew v0_389 = 3614 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:28 (Pym 41, 1375). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Ayin, .Bet, .Vav, .Dalet, .He],
    [.Kaf, .Yod],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Vav, .Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav, .MemFinal]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 41 ∧ verseTotal .Hebrew v0_390 = 1375 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:29 (Pym 59, 2691). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.He, .Samekh, .Lamed, .Tav],
    [.Vav, .He, .Yod, .Yod, .NunFinal],
    [.Vav, .He, .Shin, .Mem, .NunFinal],
    [.Vav, .He, .Lamed, .Bet, .Vav, .Nun, .He],
    [.Vav, .He, .Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 59 ∧ verseTotal .Hebrew v0_391 = 2691 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:30 (Pym 28, 1781). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Resh, .Qof, .Het, .Yod],
    [.He, .Mem, .Resh, .Qof, .Het, .Tav],
    [.Lamed, .Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 28 ∧ verseTotal .Hebrew v0_392 = 1781 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:31 (Pym 48, 3094). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Tav, .Yod, .He],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Lamed, .Shin, .Lamed, .MemFinal],
    [.He, .Qof, .Resh, .Het, .Yod],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Het, .Bet, .Tav, .Yod, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 48 ∧ verseTotal .Hebrew v0_393 = 3094 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:32 (Pym 40, 3264). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Lamed, .He, .Kaf, .Yod, .NunFinal],
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Tav]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 40 ∧ verseTotal .Hebrew v0_394 = 3264 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:33 (Pym 57, 3434). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Lamed, .Shin, .Kaf, .Tav],
    [.Pe, .Tet, .Yod, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 57 ∧ verseTotal .Hebrew v0_395 = 3434 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:34 (Pym 43, 3480). -/
def v0_396 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Tav, .Lamed, .Dalet, .Vav, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 43 ∧ verseTotal .Hebrew v0_396 = 3480 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:35 (Pym 35, 1906). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Alef, .Bet, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Yod, .Ayin, .Vav, .Alef, .Lamed],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav, .Vav],
    [.Mem, .Ayin, .Kaf, .He]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 35 ∧ verseTotal .Hebrew v0_397 = 1906 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:36 (Pym 33, 1573). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Vav, .Qof, .Yod, .Shin],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.Vav, .Nun, .Resh],
    [.Vav, .Nun, .Dalet, .Bet]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 33 ∧ verseTotal .Hebrew v0_398 = 1573 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:37 (Pym 22, 1080). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Dalet, .Vav, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He],
    [.Vav, .Mem, .Qof, .Lamed, .Vav, .Tav]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 22 ∧ verseTotal .Hebrew v0_399 = 1080 := ⟨rfl, rfl⟩
