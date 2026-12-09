/-!
# The Tapestry — Quran 044, part 1 of 1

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


/-- 44:1 (Pym 21, 834). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Hha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 834 := ⟨rfl, rfl⟩

/-- 44:2 (Pym 13, 593). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 593 := ⟨rfl, rfl⟩

/-- 44:3 (Pym 34, 1802). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Lam, .Ya, .Lam, .Ha],
    [.Mim, .Ba, .Alif, .Ra, .Kaf, .Ha],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 34 ∧ verseTotal .Arabic v0_2 = 1802 := ⟨rfl, rfl⟩

/-- 44:4 (Pym 17, 855). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Alif],
    [.Ya, .Fa, .Ra, .Qaf],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ra],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 17 ∧ verseTotal .Arabic v0_3 = 855 := ⟨rfl, rfl⟩

/-- 44:5 (Pym 23, 1020). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Mim, .Ra, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 23 ∧ verseTotal .Arabic v0_4 = 1020 := ⟨rfl, rfl⟩

/-- 44:6 (Pym 26, 1024). -/
def v0_5 : VerseOf .Arabic := [
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 26 ∧ verseTotal .Arabic v0_5 = 1024 := ⟨rfl, rfl⟩

/-- 44:7 (Pym 37, 2751). -/
def v0_6 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Qaf, .Nun, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 37 ∧ verseTotal .Arabic v0_6 = 2751 := ⟨rfl, rfl⟩

/-- 44:8 (Pym 39, 1286). -/
def v0_7 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ra, .Ba],
    [.Alif, .Ba, .Alif, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 39 ∧ verseTotal .Arabic v0_7 = 1286 := ⟨rfl, rfl⟩

/-- 44:9 (Pym 14, 655). -/
def v0_8 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Ya, .Lam, .Ain, .Ba, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 14 ∧ verseTotal .Arabic v0_8 = 655 := ⟨rfl, rfl⟩

/-- 44:10 (Pym 28, 2542). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Ta, .Qaf, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ta, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Dal, .Kha, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 28 ∧ verseTotal .Arabic v0_9 = 2542 := ⟨rfl, rfl⟩

/-- 44:11 (Pym 20, 3022). -/
def v0_10 : VerseOf .Arabic := [
    [.Ya, .Ghain, .Shin, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ha, .Dhal, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 20 ∧ verseTotal .Arabic v0_10 = 3022 := ⟨rfl, rfl⟩

/-- 44:12 (Pym 26, 1823). -/
def v0_11 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Kaf, .Shin, .Fa],
    [.Ain, .Nun, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Nun, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 26 ∧ verseTotal .Arabic v0_11 = 1823 := ⟨rfl, rfl⟩

/-- 44:13 (Pym 28, 1655). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Ya],
    [.Waw, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 28 ∧ verseTotal .Arabic v0_12 = 1655 := ⟨rfl, rfl⟩

/-- 44:14 (Pym 25, 1581). -/
def v0_13 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Ain, .Lam, .Mim],
    [.Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 25 ∧ verseTotal .Arabic v0_13 = 1581 := ⟨rfl, rfl⟩

/-- 44:15 (Pym 29, 1686). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Alif, .Shin, .Fa, .Waw],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ain, .Alif, .Ya, .Dal, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 29 ∧ verseTotal .Arabic v0_14 = 1686 := ⟨rfl, rfl⟩

/-- 44:16 (Pym 29, 1765). -/
def v0_15 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Nun, .Ba, .Tta, .Shin],
    [.Alif, .Lam, .Ba, .Tta, .Shin, .Ha],
    [.Alif, .Lam, .Kaf, .Ba, .Ra, .Ya],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun, .Ta, .Qaf, .Mim, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 29 ∧ verseTotal .Arabic v0_15 = 1765 := ⟨rfl, rfl⟩

/-- 44:17 (Pym 35, 2022). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Fa, .Ta, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 35 ∧ verseTotal .Arabic v0_16 = 2022 := ⟨rfl, rfl⟩

/-- 44:18 (Pym 31, 795). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 31 ∧ verseTotal .Arabic v0_17 = 795 := ⟨rfl, rfl⟩

/-- 44:19 (Pym 35, 1557). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 35 ∧ verseTotal .Arabic v0_18 = 1557 := ⟨rfl, rfl⟩

/-- 44:20 (Pym 24, 2469). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ya],
    [.Ain, .Dhal, .Ta],
    [.Ba, .Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Ra, .Jim, .Mim, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 24 ∧ verseTotal .Arabic v0_19 = 2469 := ⟨rfl, rfl⟩

/-- 44:21 (Pym 21, 1314). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Ya],
    [.Fa, .Alif, .Ain, .Ta, .Zay, .Lam, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 21 ∧ verseTotal .Arabic v0_20 = 1314 := ⟨rfl, rfl⟩

/-- 44:22 (Pym 23, 941). -/
def v0_21 : VerseOf .Arabic := [
    [.Fa, .Dal, .Ain, .Alif],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 23 ∧ verseTotal .Arabic v0_21 = 941 := ⟨rfl, rfl⟩

/-- 44:23 (Pym 24, 1180). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ra],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ya],
    [.Lam, .Ya, .Lam, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Ta, .Ba, .Ain, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 24 ∧ verseTotal .Arabic v0_22 = 1180 := ⟨rfl, rfl⟩

/-- 44:24 (Pym 27, 2629). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ra, .Kaf],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ra, .Ha, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Jim, .Nun, .Dal],
    [.Mim, .Ghain, .Ra, .Qaf, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 27 ∧ verseTotal .Arabic v0_23 = 2629 := ⟨rfl, rfl⟩

/-- 44:25 (Pym 18, 1373). -/
def v0_24 : VerseOf .Arabic := [
    [.Kaf, .Mim],
    [.Ta, .Ra, .Kaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 18 ∧ verseTotal .Arabic v0_24 = 1373 := ⟨rfl, rfl⟩

/-- 44:26 (Pym 14, 746). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Zay, .Ra, .Waw, .Ain],
    [.Waw, .Mim, .Qaf, .Alif, .Mim],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 14 ∧ verseTotal .Arabic v0_25 = 746 := ⟨rfl, rfl⟩

/-- 44:27 (Pym 20, 511). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Nun, .Ain, .Mim, .Ha],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Kaf, .Ha, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 20 ∧ verseTotal .Arabic v0_26 = 511 := ⟨rfl, rfl⟩

/-- 44:28 (Pym 22, 2548). -/
def v0_27 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Waw, .Alif, .Waw, .Ra, .Tha, .Nun, .Alif, .Ha, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 22 ∧ verseTotal .Arabic v0_27 = 2548 := ⟨rfl, rfl⟩

/-- 44:29 (Pym 37, 3244). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Ba, .Kaf, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 37 ∧ verseTotal .Arabic v0_28 = 3244 := ⟨rfl, rfl⟩

/-- 44:30 (Pym 33, 1658). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Nun, .Jim, .Ya, .Nun, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 33 ∧ verseTotal .Arabic v0_29 = 1658 := ⟨rfl, rfl⟩

/-- 44:31 (Pym 28, 1296). -/
def v0_30 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Lam, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 28 ∧ verseTotal .Arabic v0_30 = 1296 := ⟨rfl, rfl⟩

/-- 44:32 (Pym 29, 2029). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Kha, .Ta, .Ra, .Nun, .Alif, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ain, .Lam, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 29 ∧ verseTotal .Arabic v0_31 = 2029 := ⟨rfl, rfl⟩

/-- 44:33 (Pym 29, 1318). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Mim, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ba, .Lam, .Alif, .Alif],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 29 ∧ verseTotal .Arabic v0_32 = 1318 := ⟨rfl, rfl⟩

/-- 44:34 (Pym 14, 326). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 14 ∧ verseTotal .Arabic v0_33 = 326 := ⟨rfl, rfl⟩

/-- 44:35 (Pym 32, 1880). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Ya],
    [.Alif, .Lam, .Alif],
    [.Mim, .Waw, .Ta, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Nun, .Shin, .Ra, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 32 ∧ verseTotal .Arabic v0_34 = 1880 := ⟨rfl, rfl⟩

/-- 44:36 (Pym 24, 1371). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Alif, .Ba, .Alif, .Ya, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 24 ∧ verseTotal .Arabic v0_35 = 1371 := ⟨rfl, rfl⟩

/-- 44:37 (Pym 50, 3248). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Ha, .Mim],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Ta, .Ba, .Ain],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 50 ∧ verseTotal .Arabic v0_36 = 3248 := ⟨rfl, rfl⟩

/-- 44:38 (Pym 37, 2723). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Lam, .Alif, .Ain, .Ba, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 37 ∧ verseTotal .Arabic v0_37 = 2723 := ⟨rfl, rfl⟩

/-- 44:39 (Pym 36, 2150). -/
def v0_38 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 36 ∧ verseTotal .Arabic v0_38 = 2150 := ⟨rfl, rfl⟩

/-- 44:40 (Pym 23, 1108). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Sad, .Lam],
    [.Mim, .Ya, .Qaf, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 23 ∧ verseTotal .Arabic v0_39 = 1108 := ⟨rfl, rfl⟩

/-- 44:41 (Pym 34, 2258). -/
def v0_40 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Mim, .Waw, .Lam, .Ya],
    [.Ain, .Nun],
    [.Mim, .Waw, .Lam, .Ya],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 34 ∧ verseTotal .Arabic v0_40 = 2258 := ⟨rfl, rfl⟩

/-- 44:42 (Pym 29, 917). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 29 ∧ verseTotal .Arabic v0_41 = 917 := ⟨rfl, rfl⟩

/-- 44:43 (Pym 12, 1138). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Shin, .Jim, .Ra, .Ta],
    [.Alif, .Lam, .Zay, .Qaf, .Waw, .Mim]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 12 ∧ verseTotal .Arabic v0_42 = 1138 := ⟨rfl, rfl⟩

/-- 44:44 (Pym 10, 702). -/
def v0_43 : VerseOf .Arabic := [
    [.Tta, .Ain, .Alif, .Mim],
    [.Alif, .Lam, .Alif, .Tha, .Ya, .Mim]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 10 ∧ verseTotal .Arabic v0_43 = 702 := ⟨rfl, rfl⟩

/-- 44:45 (Pym 18, 1364). -/
def v0_44 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Lam, .Mim, .Ha, .Lam],
    [.Ya, .Ghain, .Lam, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Tta, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 18 ∧ verseTotal .Arabic v0_44 = 1364 := ⟨rfl, rfl⟩

/-- 44:46 (Pym 10, 1189). -/
def v0_45 : VerseOf .Arabic := [
    [.Kaf, .Ghain, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 10 ∧ verseTotal .Arabic v0_45 = 1189 := ⟨rfl, rfl⟩

/-- 44:47 (Pym 24, 2104). -/
def v0_46 : VerseOf .Arabic := [
    [.Kha, .Dhal, .Waw, .Ha],
    [.Fa, .Alif, .Ain, .Ta, .Lam, .Waw, .Ha],
    [.Alif, .Lam, .Ya],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 24 ∧ verseTotal .Arabic v0_46 = 2104 := ⟨rfl, rfl⟩

/-- 44:48 (Pym 25, 2083). -/
def v0_47 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Sad, .Ba, .Waw, .Alif],
    [.Fa, .Waw, .Qaf],
    [.Ra, .Alif, .Seen, .Ha],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 25 ∧ verseTotal .Arabic v0_47 = 2083 := ⟨rfl, rfl⟩

/-- 44:49 (Pym 20, 1748). -/
def v0_48 : VerseOf .Arabic := [
    [.Dhal, .Qaf],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 20 ∧ verseTotal .Arabic v0_48 = 1748 := ⟨rfl, rfl⟩

/-- 44:50 (Pym 19, 2411). -/
def v0_49 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Mim, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 19 ∧ verseTotal .Arabic v0_49 = 2411 := ⟨rfl, rfl⟩

/-- 44:51 (Pym 19, 1054). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Mim, .Qaf, .Alif, .Mim],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 19 ∧ verseTotal .Arabic v0_50 = 1054 := ⟨rfl, rfl⟩

/-- 44:52 (Pym 11, 686). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 11 ∧ verseTotal .Arabic v0_51 = 686 := ⟨rfl, rfl⟩

/-- 44:53 (Pym 27, 1824). -/
def v0_52 : VerseOf .Arabic := [
    [.Ya, .Lam, .Ba, .Seen, .Waw, .Nun],
    [.Mim, .Nun],
    [.Seen, .Nun, .Dal, .Seen],
    [.Waw, .Alif, .Seen, .Ta, .Ba, .Ra, .Qaf],
    [.Mim, .Ta, .Qaf, .Alif, .Ba, .Lam, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 27 ∧ verseTotal .Arabic v0_52 = 1824 := ⟨rfl, rfl⟩

/-- 44:54 (Pym 19, 1234). -/
def v0_53 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Waw, .Zay, .Waw, .Jim, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Hha, .Waw, .Ra],
    [.Ain, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 19 ∧ verseTotal .Arabic v0_53 = 1234 := ⟨rfl, rfl⟩

/-- 44:55 (Pym 22, 550). -/
def v0_54 : VerseOf .Arabic := [
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Kaf, .Lam],
    [.Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Alif, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 22 ∧ verseTotal .Arabic v0_54 = 550 := ⟨rfl, rfl⟩

/-- 44:56 (Pym 48, 3091). -/
def v0_55 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Dhal, .Waw, .Qaf, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ha],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya],
    [.Waw, .Waw, .Qaf, .Alif, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 48 ∧ verseTotal .Arabic v0_55 = 3091 := ⟨rfl, rfl⟩

/-- 44:57 (Pym 25, 3159). -/
def v0_56 : VerseOf .Arabic := [
    [.Fa, .Dad, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 25 ∧ verseTotal .Arabic v0_56 = 3159 := ⟨rfl, rfl⟩

/-- 44:58 (Pym 29, 2222). -/
def v0_57 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Seen, .Ra, .Nun, .Alif, .Ha],
    [.Ba, .Lam, .Seen, .Alif, .Nun, .Kaf],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 29 ∧ verseTotal .Arabic v0_57 = 2222 := ⟨rfl, rfl⟩

/-- 44:59 (Pym 17, 1677). -/
def v0_58 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Ta, .Qaf, .Ba],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Ra, .Ta, .Qaf, .Ba, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 17 ∧ verseTotal .Arabic v0_58 = 1677 := ⟨rfl, rfl⟩
