/-!
# The Tapestry — Quran 055, part 1 of 1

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


/-- 55:1 (Pym 25, 1115). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 25 ∧ verseTotal .Arabic v0_0 = 1115 := ⟨rfl, rfl⟩

/-- 55:2 (Pym 9, 522). -/
def v0_1 : VerseOf .Arabic := [
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 9 ∧ verseTotal .Arabic v0_1 = 522 := ⟨rfl, rfl⟩

/-- 55:3 (Pym 10, 923). -/
def v0_2 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 10 ∧ verseTotal .Arabic v0_2 = 923 := ⟨rfl, rfl⟩

/-- 55:4 (Pym 10, 239). -/
def v0_3 : VerseOf .Arabic := [
    [.Ain, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Ba, .Ya, .Alif, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 10 ∧ verseTotal .Arabic v0_3 = 239 := ⟨rfl, rfl⟩

/-- 55:5 (Pym 17, 931). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Ba, .Hha, .Seen, .Ba, .Alif, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 17 ∧ verseTotal .Arabic v0_4 = 931 := ⟨rfl, rfl⟩

/-- 55:6 (Pym 18, 798). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Nun, .Jim, .Mim],
    [.Waw, .Alif, .Lam, .Shin, .Jim, .Ra],
    [.Ya, .Seen, .Jim, .Dal, .Alif, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 18 ∧ verseTotal .Arabic v0_5 = 798 := ⟨rfl, rfl⟩

/-- 55:7 (Pym 23, 1516). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ra, .Fa, .Ain, .Ha, .Alif],
    [.Waw, .Waw, .Dad, .Ain],
    [.Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 23 ∧ verseTotal .Arabic v0_6 = 1516 := ⟨rfl, rfl⟩

/-- 55:8 (Pym 17, 1677). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Tta, .Ghain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 17 ∧ verseTotal .Arabic v0_7 = 1677 := ⟨rfl, rfl⟩

/-- 55:9 (Pym 34, 1903). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Waw, .Zay, .Nun],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 34 ∧ verseTotal .Arabic v0_8 = 1903 := ⟨rfl, rfl⟩

/-- 55:10 (Pym 17, 2072). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Dad, .Ain, .Ha, .Alif],
    [.Lam, .Lam, .Alif, .Nun, .Alif, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 17 ∧ verseTotal .Arabic v0_9 = 2072 := ⟨rfl, rfl⟩

/-- 55:11 (Pym 25, 2158). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Kha, .Lam],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Alif, .Kaf, .Mim, .Alif, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 25 ∧ verseTotal .Arabic v0_10 = 2158 := ⟨rfl, rfl⟩

/-- 55:12 (Pym 20, 1330). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Hha, .Ba],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Ain, .Sad, .Fa],
    [.Waw, .Alif, .Lam, .Ra, .Ya, .Hha, .Alif, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 20 ∧ verseTotal .Arabic v0_11 = 1330 := ⟨rfl, rfl⟩

/-- 55:13 (Pym 19, 1562). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 19 ∧ verseTotal .Arabic v0_12 = 1562 := ⟨rfl, rfl⟩

/-- 55:14 (Pym 24, 2186). -/
def v0_13 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Sad, .Lam, .Sad, .Alif, .Lam],
    [.Kaf, .Alif, .Lam, .Fa, .Kha, .Alif, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 24 ∧ verseTotal .Arabic v0_13 = 2186 := ⟨rfl, rfl⟩

/-- 55:15 (Pym 20, 1496). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Jim, .Alif, .Nun],
    [.Mim, .Nun],
    [.Mim, .Alif, .Ra, .Jim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Ra]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 20 ∧ verseTotal .Arabic v0_14 = 1496 := ⟨rfl, rfl⟩

/-- 55:16 (Pym 19, 1562). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 19 ∧ verseTotal .Arabic v0_15 = 1562 := ⟨rfl, rfl⟩

/-- 55:17 (Pym 21, 2474). -/
def v0_16 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf, .Ya, .Nun],
    [.Waw, .Ra, .Ba],
    [.Alif, .Lam, .Mim, .Ghain, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 21 ∧ verseTotal .Arabic v0_16 = 2474 := ⟨rfl, rfl⟩

/-- 55:18 (Pym 19, 1562). -/
def v0_17 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 19 ∧ verseTotal .Arabic v0_17 = 1562 := ⟨rfl, rfl⟩

/-- 55:19 (Pym 17, 1145). -/
def v0_18 : VerseOf .Arabic := [
    [.Mim, .Ra, .Jim],
    [.Alif, .Lam, .Ba, .Hha, .Ra, .Ya, .Nun],
    [.Ya, .Lam, .Ta, .Qaf, .Ya, .Alif, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 17 ∧ verseTotal .Arabic v0_18 = 1145 := ⟨rfl, rfl⟩

/-- 55:20 (Pym 18, 2021). -/
def v0_19 : VerseOf .Arabic := [
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Ba, .Ra, .Zay, .Kha],
    [.Lam, .Alif],
    [.Ya, .Ba, .Ghain, .Ya, .Alif, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 18 ∧ verseTotal .Arabic v0_19 = 2021 := ⟨rfl, rfl⟩

/-- 55:21 (Pym 19, 1562). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 19 ∧ verseTotal .Arabic v0_20 = 1562 := ⟨rfl, rfl⟩

/-- 55:22 (Pym 23, 1383). -/
def v0_21 : VerseOf .Arabic := [
    [.Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Waw, .Lam, .Waw],
    [.Waw, .Alif, .Lam, .Mim, .Ra, .Jim, .Alif, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 23 ∧ verseTotal .Arabic v0_21 = 1383 := ⟨rfl, rfl⟩

/-- 55:23 (Pym 19, 1562). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 19 ∧ verseTotal .Arabic v0_22 = 1562 := ⟨rfl, rfl⟩

/-- 55:24 (Pym 31, 1628). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Jim, .Waw, .Alif, .Ra],
    [.Alif, .Lam, .Mim, .Nun, .Shin, .Alif, .Ta],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Kaf, .Alif, .Lam, .Alif, .Ain, .Lam, .Alif, .Mim]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 31 ∧ verseTotal .Arabic v0_23 = 1628 := ⟨rfl, rfl⟩

/-- 55:25 (Pym 19, 1562). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 19 ∧ verseTotal .Arabic v0_24 = 1562 := ⟨rfl, rfl⟩

/-- 55:26 (Pym 12, 387). -/
def v0_25 : VerseOf .Arabic := [
    [.Kaf, .Lam],
    [.Mim, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 12 ∧ verseTotal .Arabic v0_25 = 387 := ⟨rfl, rfl⟩

/-- 55:27 (Pym 27, 1464). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ba, .Qaf, .Ya],
    [.Waw, .Jim, .Ha],
    [.Ra, .Ba, .Kaf],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Jim, .Lam, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Kaf, .Ra, .Alif, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 27 ∧ verseTotal .Arabic v0_26 = 1464 := ⟨rfl, rfl⟩

/-- 55:28 (Pym 19, 1562). -/
def v0_27 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 19 ∧ verseTotal .Arabic v0_27 = 1562 := ⟨rfl, rfl⟩

/-- 55:29 (Pym 35, 2421). -/
def v0_28 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Lam],
    [.Ya, .Waw, .Mim],
    [.Ha, .Waw],
    [.Fa, .Ya],
    [.Shin, .Alif, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 35 ∧ verseTotal .Arabic v0_28 = 2421 := ⟨rfl, rfl⟩

/-- 55:30 (Pym 19, 1562). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 19 ∧ verseTotal .Arabic v0_29 = 1562 := ⟨rfl, rfl⟩

/-- 55:31 (Pym 18, 2208). -/
def v0_30 : VerseOf .Arabic := [
    [.Seen, .Nun, .Fa, .Ra, .Ghain],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Ha],
    [.Alif, .Lam, .Tha, .Qaf, .Lam, .Alif, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 18 ∧ verseTotal .Arabic v0_30 = 2208 := ⟨rfl, rfl⟩

/-- 55:32 (Pym 19, 1562). -/
def v0_31 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 19 ∧ verseTotal .Arabic v0_31 = 1562 := ⟨rfl, rfl⟩

/-- 55:33 (Pym 78, 7569). -/
def v0_32 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Mim, .Ain, .Shin, .Ra],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Alif, .Nun],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ta, .Nun, .Fa, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Qaf, .Tta, .Alif, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Nun, .Fa, .Dhal, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Nun, .Fa, .Dhal, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 78 ∧ verseTotal .Arabic v0_32 = 7569 := ⟨rfl, rfl⟩

/-- 55:34 (Pym 19, 1562). -/
def v0_33 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 19 ∧ verseTotal .Arabic v0_33 = 1562 := ⟨rfl, rfl⟩

/-- 55:35 (Pym 34, 3446). -/
def v0_34 : VerseOf .Arabic := [
    [.Ya, .Ra, .Seen, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim, .Alif],
    [.Shin, .Waw, .Alif, .Zah],
    [.Mim, .Nun],
    [.Nun, .Alif, .Ra],
    [.Waw, .Nun, .Hha, .Alif, .Seen],
    [.Fa, .Lam, .Alif],
    [.Ta, .Nun, .Ta, .Sad, .Ra, .Alif, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 34 ∧ verseTotal .Arabic v0_34 = 3446 := ⟨rfl, rfl⟩

/-- 55:36 (Pym 19, 1562). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 19 ∧ verseTotal .Arabic v0_35 = 1562 := ⟨rfl, rfl⟩

/-- 55:37 (Pym 31, 2643). -/
def v0_36 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Shin, .Qaf, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Kaf, .Alif, .Nun, .Ta],
    [.Waw, .Ra, .Dal, .Ha],
    [.Kaf, .Alif, .Lam, .Dal, .Ha, .Alif, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 31 ∧ verseTotal .Arabic v0_36 = 2643 := ⟨rfl, rfl⟩

/-- 55:38 (Pym 19, 1562). -/
def v0_37 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 19 ∧ verseTotal .Arabic v0_37 = 1562 := ⟨rfl, rfl⟩

/-- 55:39 (Pym 27, 2057). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Alif],
    [.Ya, .Seen, .Alif, .Lam],
    [.Ain, .Nun],
    [.Dhal, .Nun, .Ba, .Ha],
    [.Alif, .Nun, .Seen],
    [.Waw, .Lam, .Alif],
    [.Jim, .Alif, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 27 ∧ verseTotal .Arabic v0_38 = 2057 := ⟨rfl, rfl⟩

/-- 55:40 (Pym 19, 1562). -/
def v0_39 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 19 ∧ verseTotal .Arabic v0_39 = 1562 := ⟨rfl, rfl⟩

/-- 55:41 (Pym 40, 2657). -/
def v0_40 : VerseOf .Arabic := [
    [.Ya, .Ain, .Ra, .Fa],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun],
    [.Ba, .Seen, .Ya, .Mim, .Alif, .Ha, .Mim],
    [.Fa, .Ya, .Waw, .Kha, .Dhal],
    [.Ba, .Alif, .Lam, .Nun, .Waw, .Alif, .Sad, .Ya],
    [.Waw, .Alif, .Lam, .Alif, .Qaf, .Dal, .Alif, .Mim]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 40 ∧ verseTotal .Arabic v0_40 = 2657 := ⟨rfl, rfl⟩

/-- 55:42 (Pym 19, 1562). -/
def v0_41 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 19 ∧ verseTotal .Arabic v0_41 = 1562 := ⟨rfl, rfl⟩

/-- 55:43 (Pym 26, 2359). -/
def v0_42 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ya, .Kaf, .Dhal, .Ba],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 26 ∧ verseTotal .Arabic v0_42 = 2359 := ⟨rfl, rfl⟩

/-- 55:44 (Pym 21, 446). -/
def v0_43 : VerseOf .Arabic := [
    [.Ya, .Tta, .Waw, .Fa, .Waw, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Alif],
    [.Waw, .Ba, .Ya, .Nun],
    [.Hha, .Mim, .Ya, .Mim],
    [.Alif, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 21 ∧ verseTotal .Arabic v0_43 = 446 := ⟨rfl, rfl⟩

/-- 55:45 (Pym 19, 1562). -/
def v0_44 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 19 ∧ verseTotal .Arabic v0_44 = 1562 := ⟨rfl, rfl⟩

/-- 55:46 (Pym 19, 1699). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Nun],
    [.Kha, .Alif, .Fa],
    [.Mim, .Qaf, .Alif, .Mim],
    [.Ra, .Ba, .Ha],
    [.Jim, .Nun, .Ta, .Alif, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 19 ∧ verseTotal .Arabic v0_45 = 1699 := ⟨rfl, rfl⟩

/-- 55:47 (Pym 19, 1562). -/
def v0_46 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 19 ∧ verseTotal .Arabic v0_46 = 1562 := ⟨rfl, rfl⟩

/-- 55:48 (Pym 10, 1290). -/
def v0_47 : VerseOf .Arabic := [
    [.Dhal, .Waw, .Alif, .Ta, .Alif],
    [.Alif, .Fa, .Nun, .Alif, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 10 ∧ verseTotal .Arabic v0_47 = 1290 := ⟨rfl, rfl⟩

/-- 55:49 (Pym 19, 1562). -/
def v0_48 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 19 ∧ verseTotal .Arabic v0_48 = 1562 := ⟨rfl, rfl⟩

/-- 55:50 (Pym 16, 981). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Ain, .Ya, .Nun, .Alif, .Nun],
    [.Ta, .Jim, .Ra, .Ya, .Alif, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 16 ∧ verseTotal .Arabic v0_49 = 981 := ⟨rfl, rfl⟩

/-- 55:51 (Pym 19, 1562). -/
def v0_50 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 19 ∧ verseTotal .Arabic v0_50 = 1562 := ⟨rfl, rfl⟩

/-- 55:52 (Pym 19, 454). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Zay, .Waw, .Jim, .Alif, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 19 ∧ verseTotal .Arabic v0_51 = 454 := ⟨rfl, rfl⟩

/-- 55:53 (Pym 19, 1562). -/
def v0_52 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 19 ∧ verseTotal .Arabic v0_52 = 1562 := ⟨rfl, rfl⟩

/-- 55:54 (Pym 41, 2819). -/
def v0_53 : VerseOf .Arabic := [
    [.Mim, .Ta, .Kaf, .Ya, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Fa, .Ra, .Shin],
    [.Ba, .Tta, .Alif, .Ya, .Nun, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Ba, .Ra, .Qaf],
    [.Waw, .Jim, .Nun, .Ya],
    [.Alif, .Lam, .Jim, .Nun, .Ta, .Ya, .Nun],
    [.Dal, .Alif, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 41 ∧ verseTotal .Arabic v0_53 = 2819 := ⟨rfl, rfl⟩

/-- 55:55 (Pym 19, 1562). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 19 ∧ verseTotal .Arabic v0_54 = 1562 := ⟨rfl, rfl⟩

/-- 55:56 (Pym 37, 2320). -/
def v0_55 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Nun],
    [.Qaf, .Alif, .Sad, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Tta, .Ra, .Fa],
    [.Lam, .Mim],
    [.Ya, .Tta, .Mim, .Tha, .Ha, .Nun],
    [.Alif, .Nun, .Seen],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Jim, .Alif, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 37 ∧ verseTotal .Arabic v0_55 = 2320 := ⟨rfl, rfl⟩

/-- 55:57 (Pym 19, 1562). -/
def v0_56 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 19 ∧ verseTotal .Arabic v0_56 = 1562 := ⟨rfl, rfl⟩

/-- 55:58 (Pym 20, 1005). -/
def v0_57 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun, .Ha, .Nun],
    [.Alif, .Lam, .Ya, .Alif, .Qaf, .Waw, .Ta],
    [.Waw, .Alif, .Lam, .Mim, .Ra, .Jim, .Alif, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 20 ∧ verseTotal .Arabic v0_57 = 1005 := ⟨rfl, rfl⟩

/-- 55:59 (Pym 19, 1562). -/
def v0_58 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 19 ∧ verseTotal .Arabic v0_58 = 1562 := ⟨rfl, rfl⟩

/-- 55:60 (Pym 23, 381). -/
def v0_59 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Alif, .Hha, .Seen, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Hha, .Seen, .Alif, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 23 ∧ verseTotal .Arabic v0_59 = 381 := ⟨rfl, rfl⟩

/-- 55:61 (Pym 19, 1562). -/
def v0_60 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 19 ∧ verseTotal .Arabic v0_60 = 1562 := ⟨rfl, rfl⟩

/-- 55:62 (Pym 14, 706). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha, .Mim, .Alif],
    [.Jim, .Nun, .Ta, .Alif, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 14 ∧ verseTotal .Arabic v0_61 = 706 := ⟨rfl, rfl⟩

/-- 55:63 (Pym 19, 1562). -/
def v0_62 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 19 ∧ verseTotal .Arabic v0_62 = 1562 := ⟨rfl, rfl⟩

/-- 55:64 (Pym 8, 541). -/
def v0_63 : VerseOf .Arabic := [
    [.Mim, .Dal, .Ha, .Alif, .Mim, .Ta, .Alif, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 8 ∧ verseTotal .Arabic v0_63 = 541 := ⟨rfl, rfl⟩

/-- 55:65 (Pym 19, 1562). -/
def v0_64 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 19 ∧ verseTotal .Arabic v0_64 = 1562 := ⟨rfl, rfl⟩

/-- 55:66 (Pym 17, 2219). -/
def v0_65 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Ain, .Ya, .Nun, .Alif, .Nun],
    [.Nun, .Dad, .Alif, .Kha, .Ta, .Alif, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 17 ∧ verseTotal .Arabic v0_65 = 2219 := ⟨rfl, rfl⟩

/-- 55:67 (Pym 19, 1562). -/
def v0_66 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 19 ∧ verseTotal .Arabic v0_66 = 1562 := ⟨rfl, rfl⟩

/-- 55:68 (Pym 19, 1230). -/
def v0_67 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Waw, .Nun, .Kha, .Lam],
    [.Waw, .Ra, .Mim, .Alif, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 19 ∧ verseTotal .Arabic v0_67 = 1230 := ⟨rfl, rfl⟩

/-- 55:69 (Pym 19, 1562). -/
def v0_68 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 19 ∧ verseTotal .Arabic v0_68 = 1562 := ⟨rfl, rfl⟩

/-- 55:70 (Pym 13, 1475). -/
def v0_69 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Nun],
    [.Kha, .Ya, .Ra, .Alif, .Ta],
    [.Hha, .Seen, .Alif, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 13 ∧ verseTotal .Arabic v0_69 = 1475 := ⟨rfl, rfl⟩

/-- 55:71 (Pym 19, 1562). -/
def v0_70 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 19 ∧ verseTotal .Arabic v0_70 = 1562 := ⟨rfl, rfl⟩

/-- 55:72 (Pym 18, 1823). -/
def v0_71 : VerseOf .Arabic := [
    [.Hha, .Waw, .Ra],
    [.Mim, .Qaf, .Sad, .Waw, .Ra, .Alif, .Ta],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Ya, .Alif, .Mim]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 18 ∧ verseTotal .Arabic v0_71 = 1823 := ⟨rfl, rfl⟩

/-- 55:73 (Pym 19, 1562). -/
def v0_72 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 19 ∧ verseTotal .Arabic v0_72 = 1562 := ⟨rfl, rfl⟩

/-- 55:74 (Pym 22, 1063). -/
def v0_73 : VerseOf .Arabic := [
    [.Lam, .Mim],
    [.Ya, .Tta, .Mim, .Tha, .Ha, .Nun],
    [.Alif, .Nun, .Seen],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Jim, .Alif, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 22 ∧ verseTotal .Arabic v0_73 = 1063 := ⟨rfl, rfl⟩

/-- 55:75 (Pym 19, 1562). -/
def v0_74 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 19 ∧ verseTotal .Arabic v0_74 = 1562 := ⟨rfl, rfl⟩

/-- 55:76 (Pym 26, 3307). -/
def v0_75 : VerseOf .Arabic := [
    [.Mim, .Ta, .Kaf, .Ya, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ra, .Fa, .Ra, .Fa],
    [.Kha, .Dad, .Ra],
    [.Waw, .Ain, .Ba, .Qaf, .Ra, .Ya],
    [.Hha, .Seen, .Alif, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 26 ∧ verseTotal .Arabic v0_75 = 3307 := ⟨rfl, rfl⟩

/-- 55:77 (Pym 19, 1562). -/
def v0_76 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Alif, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 19 ∧ verseTotal .Arabic v0_76 = 1562 := ⟨rfl, rfl⟩

/-- 55:78 (Pym 27, 2050). -/
def v0_77 : VerseOf .Arabic := [
    [.Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Seen, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Jim, .Lam, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Kaf, .Ra, .Alif, .Mim]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 27 ∧ verseTotal .Arabic v0_77 = 2050 := ⟨rfl, rfl⟩
