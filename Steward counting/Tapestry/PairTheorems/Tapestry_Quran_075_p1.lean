/-!
# The Tapestry — Quran 075, part 1 of 1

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


/-- 75:1 (Pym 36, 1263). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 36 ∧ verseTotal .Arabic v0_0 = 1263 := ⟨rfl, rfl⟩

/-- 75:2 (Pym 20, 574). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Alif, .Lam, .Nun, .Fa, .Seen],
    [.Alif, .Lam, .Lam, .Waw, .Alif, .Mim, .Ha]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 20 ∧ verseTotal .Arabic v0_1 = 574 := ⟨rfl, rfl⟩

/-- 75:3 (Pym 24, 1534). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Ya, .Hha, .Seen, .Ba],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Lam, .Nun],
    [.Nun, .Jim, .Mim, .Ain],
    [.Ain, .Zah, .Alif, .Mim, .Ha]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 24 ∧ verseTotal .Arabic v0_2 = 1534 := ⟨rfl, rfl⟩

/-- 75:4 (Pym 23, 802). -/
def v0_3 : VerseOf .Arabic := [
    [.Ba, .Lam, .Ya],
    [.Qaf, .Alif, .Dal, .Ra, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Nun, .Seen, .Waw, .Ya],
    [.Ba, .Nun, .Alif, .Nun, .Ha]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 23 ∧ verseTotal .Arabic v0_3 = 802 := ⟨rfl, rfl⟩

/-- 75:5 (Pym 23, 859). -/
def v0_4 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Lam, .Ya, .Fa, .Jim, .Ra],
    [.Alif, .Mim, .Alif, .Mim, .Ha]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 23 ∧ verseTotal .Arabic v0_4 = 859 := ⟨rfl, rfl⟩

/-- 75:6 (Pym 18, 406). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam],
    [.Alif, .Ya, .Alif, .Nun],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 18 ∧ verseTotal .Arabic v0_5 = 406 := ⟨rfl, rfl⟩

/-- 75:7 (Pym 12, 1407). -/
def v0_6 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ba, .Ra, .Qaf],
    [.Alif, .Lam, .Ba, .Sad, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 12 ∧ verseTotal .Arabic v0_6 = 1407 := ⟨rfl, rfl⟩

/-- 75:8 (Pym 9, 1117). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Kha, .Seen, .Fa],
    [.Alif, .Lam, .Qaf, .Mim, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 9 ∧ verseTotal .Arabic v0_7 = 1117 := ⟨rfl, rfl⟩

/-- 75:9 (Pym 15, 927). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Jim, .Mim, .Ain],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 15 ∧ verseTotal .Arabic v0_8 = 927 := ⟨rfl, rfl⟩

/-- 75:10 (Pym 24, 1517). -/
def v0_9 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Ya, .Nun],
    [.Alif, .Lam, .Mim, .Fa, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 24 ∧ verseTotal .Arabic v0_9 = 1517 := ⟨rfl, rfl⟩

/-- 75:11 (Pym 8, 295). -/
def v0_10 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Lam, .Alif],
    [.Waw, .Zay, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 8 ∧ verseTotal .Arabic v0_10 = 295 := ⟨rfl, rfl⟩

/-- 75:12 (Pym 18, 1860). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Qaf, .Ra]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 18 ∧ verseTotal .Arabic v0_11 = 1860 := ⟨rfl, rfl⟩

/-- 75:13 (Pym 26, 2016). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Nun, .Ba, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim],
    [.Waw, .Alif, .Kha, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 26 ∧ verseTotal .Arabic v0_12 = 2016 := ⟨rfl, rfl⟩

/-- 75:14 (Pym 21, 837). -/
def v0_13 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Ba, .Sad, .Ya, .Ra, .Ha]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 21 ∧ verseTotal .Arabic v0_13 = 837 := ⟨rfl, rfl⟩

/-- 75:15 (Pym 14, 1209). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Mim, .Ain, .Alif, .Dhal, .Ya, .Ra, .Ha]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 14 ∧ verseTotal .Arabic v0_14 = 1209 := ⟨rfl, rfl⟩

/-- 75:16 (Pym 20, 1367). -/
def v0_15 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Hha, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Lam, .Seen, .Alif, .Nun, .Kaf],
    [.Lam, .Ta, .Ain, .Jim, .Lam],
    [.Ba, .Ha]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 20 ∧ verseTotal .Arabic v0_15 = 1367 := ⟨rfl, rfl⟩

/-- 75:17 (Pym 17, 692). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Jim, .Mim, .Ain, .Ha],
    [.Waw, .Qaf, .Ra, .Alif, .Nun, .Ha]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 17 ∧ verseTotal .Arabic v0_16 = 692 := ⟨rfl, rfl⟩

/-- 75:18 (Pym 20, 2048). -/
def v0_17 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Qaf, .Ra, .Alif, .Nun, .Alif, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain],
    [.Qaf, .Ra, .Alif, .Nun, .Ha]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 20 ∧ verseTotal .Arabic v0_17 = 2048 := ⟨rfl, rfl⟩

/-- 75:19 (Pym 14, 820). -/
def v0_18 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ba, .Ya, .Alif, .Nun, .Ha]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 14 ∧ verseTotal .Arabic v0_18 = 820 := ⟨rfl, rfl⟩

/-- 75:20 (Pym 17, 689). -/
def v0_19 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Ba, .Lam],
    [.Ta, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Jim, .Lam, .Ha]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 17 ∧ verseTotal .Arabic v0_19 = 689 := ⟨rfl, rfl⟩

/-- 75:21 (Pym 12, 2199). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Ta, .Dhal, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 12 ∧ verseTotal .Arabic v0_20 = 2199 := ⟨rfl, rfl⟩

/-- 75:22 (Pym 14, 1842). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Jim, .Waw, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Nun, .Alif, .Dad, .Ra, .Ha]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 14 ∧ verseTotal .Arabic v0_21 = 1842 := ⟨rfl, rfl⟩

/-- 75:23 (Pym 12, 1405). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Alif],
    [.Nun, .Alif, .Zah, .Ra, .Ha]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 12 ∧ verseTotal .Arabic v0_22 = 1405 := ⟨rfl, rfl⟩

/-- 75:24 (Pym 15, 1060). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Waw, .Jim, .Waw, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ba, .Alif, .Seen, .Ra, .Ha]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 15 ∧ verseTotal .Arabic v0_23 = 1060 := ⟨rfl, rfl⟩

/-- 75:25 (Pym 17, 1985). -/
def v0_24 : VerseOf .Arabic := [
    [.Ta, .Zah, .Nun],
    [.Alif, .Nun],
    [.Ya, .Fa, .Ain, .Lam],
    [.Ba, .Ha, .Alif],
    [.Fa, .Alif, .Qaf, .Ra, .Ha]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 17 ∧ verseTotal .Arabic v0_24 = 1985 := ⟨rfl, rfl⟩

/-- 75:26 (Pym 17, 2927). -/
def v0_25 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain, .Ta],
    [.Alif, .Lam, .Ta, .Ra, .Alif, .Qaf, .Ya]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 17 ∧ verseTotal .Arabic v0_25 = 2927 := ⟨rfl, rfl⟩

/-- 75:27 (Pym 9, 537). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam],
    [.Mim, .Nun],
    [.Ra, .Alif, .Qaf]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 9 ∧ verseTotal .Arabic v0_26 = 537 := ⟨rfl, rfl⟩

/-- 75:28 (Pym 12, 1424). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Zah, .Nun],
    [.Alif, .Nun, .Ha],
    [.Alif, .Lam, .Fa, .Ra, .Alif, .Qaf]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 12 ∧ verseTotal .Arabic v0_27 = 1424 := ⟨rfl, rfl⟩

/-- 75:29 (Pym 17, 1303). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ta, .Fa, .Ta],
    [.Alif, .Lam, .Seen, .Alif, .Qaf],
    [.Ba, .Alif, .Lam, .Seen, .Alif, .Qaf]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 17 ∧ verseTotal .Arabic v0_28 = 1303 := ⟨rfl, rfl⟩

/-- 75:30 (Pym 17, 1261). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Lam, .Mim, .Seen, .Alif, .Qaf]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 17 ∧ verseTotal .Arabic v0_29 = 1261 := ⟨rfl, rfl⟩

/-- 75:31 (Pym 12, 472). -/
def v0_30 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Sad, .Dal, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Sad, .Lam, .Ya]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 12 ∧ verseTotal .Arabic v0_30 = 472 := ⟨rfl, rfl⟩

/-- 75:32 (Pym 12, 1280). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Dhal, .Ba],
    [.Waw, .Ta, .Waw, .Lam, .Ya]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 12 ∧ verseTotal .Arabic v0_31 = 1280 := ⟨rfl, rfl⟩

/-- 75:33 (Pym 17, 1798). -/
def v0_32 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Dhal, .Ha, .Ba],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha],
    [.Ya, .Ta, .Mim, .Tta, .Ya]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 17 ∧ verseTotal .Arabic v0_32 = 1798 := ⟨rfl, rfl⟩

/-- 75:34 (Pym 11, 224). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya],
    [.Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 11 ∧ verseTotal .Arabic v0_33 = 224 := ⟨rfl, rfl⟩

/-- 75:35 (Pym 13, 764). -/
def v0_34 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Waw, .Lam, .Ya],
    [.Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 13 ∧ verseTotal .Arabic v0_34 = 764 := ⟨rfl, rfl⟩

/-- 75:36 (Pym 21, 1029). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Ya, .Hha, .Seen, .Ba],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ra, .Kaf],
    [.Seen, .Dal, .Ya]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 21 ∧ verseTotal .Arabic v0_35 = 1029 := ⟨rfl, rfl⟩

/-- 75:37 (Pym 18, 545). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Kaf],
    [.Nun, .Tta, .Fa, .Ha],
    [.Mim, .Nun],
    [.Mim, .Nun, .Ya],
    [.Ya, .Mim, .Nun, .Ya]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 18 ∧ verseTotal .Arabic v0_36 = 545 := ⟨rfl, rfl⟩

/-- 75:38 (Pym 17, 1782). -/
def v0_37 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Qaf, .Ha],
    [.Fa, .Kha, .Lam, .Qaf],
    [.Fa, .Seen, .Waw, .Ya]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 17 ∧ verseTotal .Arabic v0_37 = 1782 := ⟨rfl, rfl⟩

/-- 75:39 (Pym 26, 1934). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Jim, .Ain, .Lam],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Zay, .Waw, .Jim, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Tha, .Ya]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 26 ∧ verseTotal .Arabic v0_38 = 1934 := ⟨rfl, rfl⟩

/-- 75:40 (Pym 27, 1844). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya, .Seen],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Qaf, .Alif, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 27 ∧ verseTotal .Arabic v0_39 = 1844 := ⟨rfl, rfl⟩
