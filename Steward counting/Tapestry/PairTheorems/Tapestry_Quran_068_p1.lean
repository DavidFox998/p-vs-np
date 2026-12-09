/-!
# The Tapestry — Quran 068, part 1 of 1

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


/-- 68:1 (Pym 35, 1425). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Nun],
    [.Waw, .Alif, .Lam, .Qaf, .Lam, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Tta, .Ra, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 35 ∧ verseTotal .Arabic v0_0 = 1425 := ⟨rfl, rfl⟩

/-- 68:2 (Pym 19, 1032). -/
def v0_1 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Nun, .Ain, .Mim, .Ha],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 19 ∧ verseTotal .Arabic v0_1 = 1032 := ⟨rfl, rfl⟩

/-- 68:3 (Pym 18, 1738). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Kaf],
    [.Lam, .Alif, .Jim, .Ra, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 18 ∧ verseTotal .Arabic v0_2 = 1738 := ⟨rfl, rfl⟩

/-- 68:4 (Pym 15, 1967). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Kaf],
    [.Lam, .Ain, .Lam, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 15 ∧ verseTotal .Arabic v0_3 = 1967 := ⟨rfl, rfl⟩

/-- 68:5 (Pym 13, 1196). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ta, .Ba, .Sad, .Ra],
    [.Waw, .Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 13 ∧ verseTotal .Arabic v0_4 = 1196 := ⟨rfl, rfl⟩

/-- 68:6 (Pym 13, 690). -/
def v0_5 : VerseOf .Arabic := [
    [.Ba, .Alif, .Ya, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Ta, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 13 ∧ verseTotal .Arabic v0_5 = 690 := ⟨rfl, rfl⟩

/-- 68:7 (Pym 39, 2274). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 39 ∧ verseTotal .Arabic v0_6 = 2274 := ⟨rfl, rfl⟩

/-- 68:8 (Pym 14, 1443). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Tta, .Ain],
    [.Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 1443 := ⟨rfl, rfl⟩

/-- 68:9 (Pym 17, 717). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Dal, .Waw, .Alif],
    [.Lam, .Waw],
    [.Ta, .Dal, .Ha, .Nun],
    [.Fa, .Ya, .Dal, .Ha, .Nun, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 17 ∧ verseTotal .Arabic v0_8 = 717 := ⟨rfl, rfl⟩

/-- 68:10 (Pym 16, 790). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ain],
    [.Kaf, .Lam],
    [.Hha, .Lam, .Alif, .Fa],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 16 ∧ verseTotal .Arabic v0_9 = 790 := ⟨rfl, rfl⟩

/-- 68:11 (Pym 13, 537). -/
def v0_10 : VerseOf .Arabic := [
    [.Ha, .Mim, .Alif, .Zay],
    [.Mim, .Shin, .Alif, .Alif],
    [.Ba, .Nun, .Mim, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 13 ∧ verseTotal .Arabic v0_10 = 537 := ⟨rfl, rfl⟩

/-- 68:12 (Pym 17, 2096). -/
def v0_11 : VerseOf .Arabic := [
    [.Mim, .Nun, .Alif, .Ain],
    [.Lam, .Lam, .Kha, .Ya, .Ra],
    [.Mim, .Ain, .Ta, .Dal],
    [.Alif, .Tha, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 17 ∧ verseTotal .Arabic v0_11 = 2096 := ⟨rfl, rfl⟩

/-- 68:13 (Pym 13, 1433). -/
def v0_12 : VerseOf .Arabic := [
    [.Ain, .Ta, .Lam],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Zay, .Nun, .Ya, .Mim]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 13 ∧ verseTotal .Arabic v0_12 = 1433 := ⟨rfl, rfl⟩

/-- 68:14 (Pym 15, 1012). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Dhal, .Alif],
    [.Mim, .Alif, .Lam],
    [.Waw, .Ba, .Nun, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 15 ∧ verseTotal .Arabic v0_13 = 1012 := ⟨rfl, rfl⟩

/-- 68:15 (Pym 33, 2660). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 33 ∧ verseTotal .Arabic v0_14 = 2660 := ⟨rfl, rfl⟩

/-- 68:16 (Pym 15, 1211). -/
def v0_15 : VerseOf .Arabic := [
    [.Seen, .Nun, .Seen, .Mim, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kha, .Ra, .Tta, .Waw, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 15 ∧ verseTotal .Arabic v0_15 = 1211 := ⟨rfl, rfl⟩

/-- 68:17 (Pym 50, 2062). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Ba, .Lam, .Waw, .Nun, .Alif, .Ha, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Ba, .Lam, .Waw, .Nun, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Dhal],
    [.Alif, .Qaf, .Seen, .Mim, .Waw, .Alif],
    [.Lam, .Ya, .Sad, .Ra, .Mim, .Nun, .Ha, .Alif],
    [.Mim, .Sad, .Ba, .Hha, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 50 ∧ verseTotal .Arabic v0_16 = 2062 := ⟨rfl, rfl⟩

/-- 68:18 (Pym 10, 1113). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tha, .Nun, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 10 ∧ verseTotal .Arabic v0_17 = 1113 := ⟨rfl, rfl⟩

/-- 68:19 (Pym 27, 906). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Tta, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Tta, .Alif, .Ya, .Fa],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Ha, .Mim],
    [.Nun, .Alif, .Ya, .Mim, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 27 ∧ verseTotal .Arabic v0_18 = 906 := ⟨rfl, rfl⟩

/-- 68:20 (Pym 13, 972). -/
def v0_19 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Ta],
    [.Kaf, .Alif, .Lam, .Sad, .Ra, .Ya, .Mim]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 13 ∧ verseTotal .Arabic v0_19 = 972 := ⟨rfl, rfl⟩

/-- 68:21 (Pym 13, 742). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Ta, .Nun, .Alif, .Dal, .Waw, .Alif],
    [.Mim, .Sad, .Ba, .Hha, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 13 ∧ verseTotal .Arabic v0_20 = 742 := ⟨rfl, rfl⟩

/-- 68:22 (Pym 27, 2893). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Ghain, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Hha, .Ra, .Tha, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 27 ∧ verseTotal .Arabic v0_21 = 2893 := ⟨rfl, rfl⟩

/-- 68:23 (Pym 19, 1875). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Tta, .Lam, .Qaf, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ta, .Kha, .Alif, .Fa, .Ta, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 19 ∧ verseTotal .Arabic v0_22 = 1875 := ⟨rfl, rfl⟩

/-- 68:24 (Pym 26, 1219). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Dal, .Kha, .Lam, .Nun, .Ha, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Seen, .Kaf, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 26 ∧ verseTotal .Arabic v0_23 = 1219 := ⟨rfl, rfl⟩

/-- 68:25 (Pym 17, 1704). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Ghain, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Hha, .Ra, .Dal],
    [.Qaf, .Alif, .Dal, .Ra, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 17 ∧ verseTotal .Arabic v0_24 = 1704 := ⟨rfl, rfl⟩

/-- 68:26 (Pym 23, 1471). -/
def v0_25 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Ha, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Lam, .Dad, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 23 ∧ verseTotal .Arabic v0_25 = 1471 := ⟨rfl, rfl⟩

/-- 68:27 (Pym 12, 490). -/
def v0_26 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Nun, .Hha, .Nun],
    [.Mim, .Hha, .Ra, .Waw, .Mim, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 12 ∧ verseTotal .Arabic v0_26 = 490 := ⟨rfl, rfl⟩

/-- 68:28 (Pym 28, 1137). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Waw, .Seen, .Tta, .Ha, .Mim],
    [.Alif, .Lam, .Mim],
    [.Alif, .Qaf, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ba, .Hha, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 28 ∧ verseTotal .Arabic v0_27 = 1137 := ⟨rfl, rfl⟩

/-- 68:29 (Pym 26, 1666). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 26 ∧ verseTotal .Arabic v0_28 = 1666 := ⟨rfl, rfl⟩

/-- 68:30 (Pym 24, 2655). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Alif, .Qaf, .Ba, .Lam],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Ya, .Ta, .Lam, .Alif, .Waw, .Mim, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 24 ∧ verseTotal .Arabic v0_29 = 2655 := ⟨rfl, rfl⟩

/-- 68:31 (Pym 23, 1439). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Tta, .Alif, .Ghain, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 23 ∧ verseTotal .Arabic v0_30 = 1439 := ⟨rfl, rfl⟩

/-- 68:32 (Pym 39, 3053). -/
def v0_31 : VerseOf .Arabic := [
    [.Ain, .Seen, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ba, .Dal, .Lam, .Nun, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ra, .Alif, .Ghain, .Ba, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 39 ∧ verseTotal .Arabic v0_31 = 3053 := ⟨rfl, rfl⟩

/-- 68:33 (Pym 39, 3763). -/
def v0_32 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 39 ∧ verseTotal .Arabic v0_32 = 3763 := ⟨rfl, rfl⟩

/-- 68:34 (Pym 26, 1737). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 26 ∧ verseTotal .Arabic v0_33 = 1737 := ⟨rfl, rfl⟩

/-- 68:35 (Pym 23, 889). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Fa, .Nun, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun],
    [.Kaf, .Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 23 ∧ verseTotal .Arabic v0_34 = 889 := ⟨rfl, rfl⟩

/-- 68:36 (Pym 14, 765). -/
def v0_35 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Kaf, .Ya, .Fa],
    [.Ta, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 14 ∧ verseTotal .Arabic v0_35 = 765 := ⟨rfl, rfl⟩

/-- 68:37 (Pym 18, 1369). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Kaf, .Mim],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Ya, .Ha],
    [.Ta, .Dal, .Ra, .Seen, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 18 ∧ verseTotal .Arabic v0_36 = 1369 := ⟨rfl, rfl⟩

/-- 68:38 (Pym 17, 1573). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha],
    [.Lam, .Mim, .Alif],
    [.Ta, .Kha, .Ya, .Ra, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 17 ∧ verseTotal .Arabic v0_37 = 1573 := ⟨rfl, rfl⟩

/-- 68:39 (Pym 47, 2452). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Mim, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Ghain, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Mim, .Alif],
    [.Ta, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 47 ∧ verseTotal .Arabic v0_38 = 2452 := ⟨rfl, rfl⟩

/-- 68:40 (Pym 16, 1070). -/
def v0_39 : VerseOf .Arabic := [
    [.Seen, .Lam, .Ha, .Mim],
    [.Alif, .Ya, .Ha, .Mim],
    [.Ba, .Dhal, .Lam, .Kaf],
    [.Zay, .Ain, .Ya, .Mim]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 16 ∧ verseTotal .Arabic v0_39 = 1070 := ⟨rfl, rfl⟩

/-- 68:41 (Pym 38, 2128). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Fa, .Lam, .Ya, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Shin, .Ra, .Kaf, .Alif, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 38 ∧ verseTotal .Arabic v0_40 = 2128 := ⟨rfl, rfl⟩

/-- 68:42 (Pym 38, 1764). -/
def v0_41 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Kaf, .Shin, .Fa],
    [.Ain, .Nun],
    [.Seen, .Alif, .Qaf],
    [.Waw, .Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Jim, .Waw, .Dal],
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 38 ∧ verseTotal .Arabic v0_41 = 1764 := ⟨rfl, rfl⟩

/-- 68:43 (Pym 52, 3511). -/
def v0_42 : VerseOf .Arabic := [
    [.Kha, .Alif, .Shin, .Ain, .Ha],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Ta, .Ra, .Ha, .Qaf, .Ha, .Mim],
    [.Dhal, .Lam, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Jim, .Waw, .Dal],
    [.Waw, .Ha, .Mim],
    [.Seen, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 52 ∧ verseTotal .Arabic v0_42 = 3511 := ⟨rfl, rfl⟩

/-- 68:44 (Pym 44, 4796). -/
def v0_43 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Ra, .Nun, .Ya],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Tha],
    [.Seen, .Nun, .Seen, .Ta, .Dal, .Ra, .Jim, .Ha, .Mim],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 44 ∧ verseTotal .Arabic v0_43 = 4796 := ⟨rfl, rfl⟩

/-- 68:45 (Pym 18, 757). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Lam, .Ya],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Ya, .Dal, .Ya],
    [.Mim, .Ta, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 18 ∧ verseTotal .Arabic v0_44 = 757 := ⟨rfl, rfl⟩

/-- 68:46 (Pym 27, 3003). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ta, .Seen, .Alif, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Alif],
    [.Fa, .Ha, .Mim],
    [.Mim, .Nun],
    [.Mim, .Ghain, .Ra, .Mim],
    [.Mim, .Tha, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 27 ∧ verseTotal .Arabic v0_45 = 3003 := ⟨rfl, rfl⟩

/-- 68:47 (Pym 21, 1866). -/
def v0_46 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ain, .Nun, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Fa, .Ha, .Mim],
    [.Ya, .Kaf, .Ta, .Ba, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 21 ∧ verseTotal .Arabic v0_46 = 1866 := ⟨rfl, rfl⟩

/-- 68:48 (Pym 42, 3555). -/
def v0_47 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Lam, .Hha, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Kaf, .Sad, .Alif, .Hha, .Ba],
    [.Alif, .Lam, .Hha, .Waw, .Ta],
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya],
    [.Waw, .Ha, .Waw],
    [.Mim, .Kaf, .Zah, .Waw, .Mim]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 42 ∧ verseTotal .Arabic v0_47 = 3555 := ⟨rfl, rfl⟩

/-- 68:49 (Pym 40, 3140). -/
def v0_48 : VerseOf .Arabic := [
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Dal, .Alif, .Ra, .Kaf, .Ha],
    [.Nun, .Ain, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Lam, .Nun, .Ba, .Dhal],
    [.Ba, .Alif, .Lam, .Ain, .Ra, .Alif, .Alif],
    [.Waw, .Ha, .Waw],
    [.Mim, .Dhal, .Mim, .Waw, .Mim]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 40 ∧ verseTotal .Arabic v0_48 = 3140 := ⟨rfl, rfl⟩

/-- 68:50 (Pym 25, 1197). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Alif, .Jim, .Ta, .Ba, .Alif, .Ha],
    [.Ra, .Ba, .Ha],
    [.Fa, .Jim, .Ain, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 25 ∧ verseTotal .Arabic v0_49 = 1197 := ⟨rfl, rfl⟩

/-- 68:51 (Pym 62, 3426). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Alif, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Ya, .Zay, .Lam, .Qaf, .Waw, .Nun, .Kaf],
    [.Ba, .Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Lam, .Mim, .Alif],
    [.Seen, .Mim, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 62 ∧ verseTotal .Arabic v0_50 = 3426 := ⟨rfl, rfl⟩

/-- 68:52 (Pym 19, 1271). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 19 ∧ verseTotal .Arabic v0_51 = 1271 := ⟨rfl, rfl⟩
