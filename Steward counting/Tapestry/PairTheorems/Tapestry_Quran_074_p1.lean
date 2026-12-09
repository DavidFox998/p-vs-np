/-!
# The Tapestry — Quran 074, part 1 of 1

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


/-- 74:1 (Pym 31, 1589). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Dal, .Tha, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 31 ∧ verseTotal .Arabic v0_0 = 1589 := ⟨rfl, rfl⟩

/-- 74:2 (Pym 7, 1171). -/
def v0_1 : VerseOf .Arabic := [
    [.Qaf, .Mim],
    [.Fa, .Alif, .Nun, .Dhal, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 7 ∧ verseTotal .Arabic v0_1 = 1171 := ⟨rfl, rfl⟩

/-- 74:3 (Pym 8, 530). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Ra, .Ba, .Kaf],
    [.Fa, .Kaf, .Ba, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 8 ∧ verseTotal .Arabic v0_2 = 530 := ⟨rfl, rfl⟩

/-- 74:4 (Pym 10, 833). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Tha, .Ya, .Alif, .Ba, .Kaf],
    [.Fa, .Tta, .Ha, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 10 ∧ verseTotal .Arabic v0_3 = 833 := ⟨rfl, rfl⟩

/-- 74:5 (Pym 11, 536). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ra, .Jim, .Zay],
    [.Fa, .Alif, .Ha, .Jim, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 11 ∧ verseTotal .Arabic v0_4 = 536 := ⟨rfl, rfl⟩

/-- 74:6 (Pym 13, 2157). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Nun, .Nun],
    [.Ta, .Seen, .Ta, .Kaf, .Tha, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 13 ∧ verseTotal .Arabic v0_5 = 2157 := ⟨rfl, rfl⟩

/-- 74:7 (Pym 10, 631). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ra, .Ba, .Kaf],
    [.Fa, .Alif, .Sad, .Ba, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 10 ∧ verseTotal .Arabic v0_6 = 631 := ⟨rfl, rfl⟩

/-- 74:8 (Pym 16, 1610). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Nun, .Qaf, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Qaf, .Waw, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 16 ∧ verseTotal .Arabic v0_7 = 1610 := ⟨rfl, rfl⟩

/-- 74:9 (Pym 16, 1992). -/
def v0_8 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Waw, .Mim],
    [.Ain, .Seen, .Ya, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 16 ∧ verseTotal .Arabic v0_8 = 1992 := ⟨rfl, rfl⟩

/-- 74:10 (Pym 18, 1992). -/
def v0_9 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 18 ∧ verseTotal .Arabic v0_9 = 1992 := ⟨rfl, rfl⟩

/-- 74:11 (Pym 16, 2215). -/
def v0_10 : VerseOf .Arabic := [
    [.Dhal, .Ra, .Nun, .Ya],
    [.Waw, .Mim, .Nun],
    [.Kha, .Lam, .Qaf, .Ta],
    [.Waw, .Hha, .Ya, .Dal, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 16 ∧ verseTotal .Arabic v0_10 = 2215 := ⟨rfl, rfl⟩

/-- 74:12 (Pym 17, 711). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Ta],
    [.Lam, .Ha],
    [.Mim, .Alif, .Lam, .Alif],
    [.Mim, .Mim, .Dal, .Waw, .Dal, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 17 ∧ verseTotal .Arabic v0_11 = 711 := ⟨rfl, rfl⟩

/-- 74:13 (Pym 10, 434). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Ba, .Nun, .Ya, .Nun],
    [.Shin, .Ha, .Waw, .Dal, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 10 ∧ verseTotal .Arabic v0_12 = 434 := ⟨rfl, rfl⟩

/-- 74:14 (Pym 13, 950). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Mim, .Ha, .Dal, .Ta],
    [.Lam, .Ha],
    [.Ta, .Mim, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 13 ∧ verseTotal .Arabic v0_13 = 950 := ⟨rfl, rfl⟩

/-- 74:15 (Pym 12, 742). -/
def v0_14 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Tta, .Mim, .Ain],
    [.Alif, .Nun],
    [.Alif, .Zay, .Ya, .Dal]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 12 ∧ verseTotal .Arabic v0_14 = 742 := ⟨rfl, rfl⟩

/-- 74:16 (Pym 21, 806). -/
def v0_15 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ain, .Nun, .Ya, .Dal, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 21 ∧ verseTotal .Arabic v0_15 = 806 := ⟨rfl, rfl⟩

/-- 74:17 (Pym 11, 542). -/
def v0_16 : VerseOf .Arabic := [
    [.Seen, .Alif, .Ra, .Ha, .Qaf, .Ha],
    [.Sad, .Ain, .Waw, .Dal, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 11 ∧ verseTotal .Arabic v0_16 = 542 := ⟨rfl, rfl⟩

/-- 74:18 (Pym 10, 666). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Fa, .Kaf, .Ra],
    [.Waw, .Qaf, .Dal, .Ra]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 10 ∧ verseTotal .Arabic v0_17 = 666 := ⟨rfl, rfl⟩

/-- 74:19 (Pym 10, 1024). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Ta, .Lam],
    [.Kaf, .Ya, .Fa],
    [.Qaf, .Dal, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 10 ∧ verseTotal .Arabic v0_18 = 1024 := ⟨rfl, rfl⟩

/-- 74:20 (Pym 11, 1484). -/
def v0_19 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Qaf, .Ta, .Lam],
    [.Kaf, .Ya, .Fa],
    [.Qaf, .Dal, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 11 ∧ verseTotal .Arabic v0_19 = 1484 := ⟨rfl, rfl⟩

/-- 74:21 (Pym 5, 1690). -/
def v0_20 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Nun, .Zah, .Ra]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 5 ∧ verseTotal .Arabic v0_20 = 1690 := ⟨rfl, rfl⟩

/-- 74:22 (Pym 9, 940). -/
def v0_21 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ain, .Ba, .Seen],
    [.Waw, .Ba, .Seen, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 9 ∧ verseTotal .Arabic v0_21 = 940 := ⟨rfl, rfl⟩

/-- 74:23 (Pym 13, 1436). -/
def v0_22 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Dal, .Ba, .Ra],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 13 ∧ verseTotal .Arabic v0_22 = 1436 := ⟨rfl, rfl⟩

/-- 74:24 (Pym 19, 1984). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Hha, .Ra],
    [.Ya, .Waw, .Tha, .Ra]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 19 ∧ verseTotal .Arabic v0_23 = 1984 := ⟨rfl, rfl⟩

/-- 74:25 (Pym 16, 1458). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Ba, .Shin, .Ra]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 16 ∧ verseTotal .Arabic v0_24 = 1458 := ⟨rfl, rfl⟩

/-- 74:26 (Pym 9, 556). -/
def v0_25 : VerseOf .Arabic := [
    [.Seen, .Alif, .Sad, .Lam, .Ya, .Ha],
    [.Seen, .Qaf, .Ra]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 9 ∧ verseTotal .Arabic v0_25 = 556 := ⟨rfl, rfl⟩

/-- 74:27 (Pym 13, 674). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Seen, .Qaf, .Ra]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 13 ∧ verseTotal .Arabic v0_26 = 674 := ⟨rfl, rfl⟩

/-- 74:28 (Pym 12, 1880). -/
def v0_27 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Ba, .Qaf, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dhal, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 12 ∧ verseTotal .Arabic v0_27 = 1880 := ⟨rfl, rfl⟩

/-- 74:29 (Pym 10, 612). -/
def v0_28 : VerseOf .Arabic := [
    [.Lam, .Waw, .Alif, .Hha, .Ha],
    [.Lam, .Lam, .Ba, .Shin, .Ra]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 10 ∧ verseTotal .Arabic v0_28 = 612 := ⟨rfl, rfl⟩

/-- 74:30 (Pym 12, 1221). -/
def v0_29 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Ta, .Seen, .Ain, .Ha],
    [.Ain, .Shin, .Ra]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 12 ∧ verseTotal .Arabic v0_29 = 1221 := ⟨rfl, rfl⟩

/-- 74:31 (Pym 250, 18617) — word-decomposed (long verse). -/
def v0_30_w0 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_30_w1 : WordOf .Arabic := [.Jim, .Ain, .Lam, .Nun, .Alif]
def v0_30_w2 : WordOf .Arabic := [.Alif, .Sad, .Hha, .Alif, .Ba]
def v0_30_w3 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Ra]
def v0_30_w4 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_30_w5 : WordOf .Arabic := [.Mim, .Lam, .Alif, .Ya, .Kaf, .Ha]
def v0_30_w6 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_30_w7 : WordOf .Arabic := [.Jim, .Ain, .Lam, .Nun, .Alif]
def v0_30_w8 : WordOf .Arabic := [.Ain, .Dal, .Ta, .Ha, .Mim]
def v0_30_w9 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_30_w10 : WordOf .Arabic := [.Fa, .Ta, .Nun, .Ha]
def v0_30_w11 : WordOf .Arabic := [.Lam, .Lam, .Dhal, .Ya, .Nun]
def v0_30_w12 : WordOf .Arabic := [.Kaf, .Fa, .Ra, .Waw, .Alif]
def v0_30_w13 : WordOf .Arabic := [.Lam, .Ya, .Seen, .Ta, .Ya, .Qaf, .Nun]
def v0_30_w14 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_30_w15 : WordOf .Arabic := [.Alif, .Waw, .Ta, .Waw, .Alif]
def v0_30_w16 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_30_w17 : WordOf .Arabic := [.Waw, .Ya, .Zay, .Dal, .Alif, .Dal]
def v0_30_w18 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_30_w19 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_30_w20 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Alif]
def v0_30_w21 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_30_w22 : WordOf .Arabic := [.Ya, .Ra, .Ta, .Alif, .Ba]
def v0_30_w23 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_30_w24 : WordOf .Arabic := [.Alif, .Waw, .Ta, .Waw, .Alif]
def v0_30_w25 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_30_w26 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
def v0_30_w27 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Qaf, .Waw, .Lam]
def v0_30_w28 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_30_w29 : WordOf .Arabic := [.Fa, .Ya]
def v0_30_w30 : WordOf .Arabic := [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim]
def v0_30_w31 : WordOf .Arabic := [.Mim, .Ra, .Dad]
def v0_30_w32 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
def v0_30_w33 : WordOf .Arabic := [.Mim, .Alif, .Dhal, .Alif]
def v0_30_w34 : WordOf .Arabic := [.Alif, .Ra, .Alif, .Dal]
def v0_30_w35 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_30_w36 : WordOf .Arabic := [.Ba, .Ha, .Dhal, .Alif]
def v0_30_w37 : WordOf .Arabic := [.Mim, .Tha, .Lam, .Alif]
def v0_30_w38 : WordOf .Arabic := [.Kaf, .Dhal, .Lam, .Kaf]
def v0_30_w39 : WordOf .Arabic := [.Ya, .Dad, .Lam]
def v0_30_w40 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_30_w41 : WordOf .Arabic := [.Mim, .Nun]
def v0_30_w42 : WordOf .Arabic := [.Ya, .Shin, .Alif, .Alif]
def v0_30_w43 : WordOf .Arabic := [.Waw, .Ya, .Ha, .Dal, .Ya]
def v0_30_w44 : WordOf .Arabic := [.Mim, .Nun]
def v0_30_w45 : WordOf .Arabic := [.Ya, .Shin, .Alif, .Alif]
def v0_30_w46 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_30_w47 : WordOf .Arabic := [.Ya, .Ain, .Lam, .Mim]
def v0_30_w48 : WordOf .Arabic := [.Jim, .Nun, .Waw, .Dal]
def v0_30_w49 : WordOf .Arabic := [.Ra, .Ba, .Kaf]
def v0_30_w50 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_30_w51 : WordOf .Arabic := [.Ha, .Waw]
def v0_30_w52 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_30_w53 : WordOf .Arabic := [.Ha, .Ya]
def v0_30_w54 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_30_w55 : WordOf .Arabic := [.Dhal, .Kaf, .Ra, .Ya]
def v0_30_w56 : WordOf .Arabic := [.Lam, .Lam, .Ba, .Shin, .Ra]
def v0_30 : VerseOf .Arabic := [v0_30_w0, v0_30_w1, v0_30_w2, v0_30_w3, v0_30_w4, v0_30_w5, v0_30_w6, v0_30_w7, v0_30_w8, v0_30_w9, v0_30_w10, v0_30_w11, v0_30_w12, v0_30_w13, v0_30_w14, v0_30_w15, v0_30_w16, v0_30_w17, v0_30_w18, v0_30_w19, v0_30_w20, v0_30_w21, v0_30_w22, v0_30_w23, v0_30_w24, v0_30_w25, v0_30_w26, v0_30_w27, v0_30_w28, v0_30_w29, v0_30_w30, v0_30_w31, v0_30_w32, v0_30_w33, v0_30_w34, v0_30_w35, v0_30_w36, v0_30_w37, v0_30_w38, v0_30_w39, v0_30_w40, v0_30_w41, v0_30_w42, v0_30_w43, v0_30_w44, v0_30_w45, v0_30_w46, v0_30_w47, v0_30_w48, v0_30_w49, v0_30_w50, v0_30_w51, v0_30_w52, v0_30_w53, v0_30_w54, v0_30_w55, v0_30_w56]
theorem v0_30_pair : verseCount .Arabic v0_30 = 250 ∧ verseTotal .Arabic v0_30 = 18617 := ⟨rfl, rfl⟩

/-- 74:32 (Pym 9, 428). -/
def v0_31 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 9 ∧ verseTotal .Arabic v0_31 = 428 := ⟨rfl, rfl⟩

/-- 74:33 (Pym 12, 1015). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Dhal],
    [.Alif, .Dal, .Ba, .Ra]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 12 ∧ verseTotal .Arabic v0_32 = 1015 := ⟨rfl, rfl⟩

/-- 74:34 (Pym 13, 1180). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Sad, .Ba, .Hha],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Seen, .Fa, .Ra]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 13 ∧ verseTotal .Arabic v0_33 = 1180 := ⟨rfl, rfl⟩

/-- 74:35 (Pym 14, 363). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Alif],
    [.Lam, .Alif, .Hha, .Dal, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ra]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 14 ∧ verseTotal .Arabic v0_34 = 363 := ⟨rfl, rfl⟩

/-- 74:36 (Pym 10, 1523). -/
def v0_35 : VerseOf .Arabic := [
    [.Nun, .Dhal, .Ya, .Ra, .Alif],
    [.Lam, .Lam, .Ba, .Shin, .Ra]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 10 ∧ verseTotal .Arabic v0_35 = 1523 := ⟨rfl, rfl⟩

/-- 74:37 (Pym 24, 2395). -/
def v0_36 : VerseOf .Arabic := [
    [.Lam, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Ta, .Qaf, .Dal, .Mim],
    [.Alif, .Waw],
    [.Ya, .Ta, .Alif, .Kha, .Ra]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 24 ∧ verseTotal .Arabic v0_36 = 2395 := ⟨rfl, rfl⟩

/-- 74:38 (Pym 17, 1035). -/
def v0_37 : VerseOf .Arabic := [
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Ra, .Ha, .Ya, .Nun, .Ha]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 17 ∧ verseTotal .Arabic v0_37 = 1035 := ⟨rfl, rfl⟩

/-- 74:39 (Pym 14, 275). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 14 ∧ verseTotal .Arabic v0_38 = 275 := ⟨rfl, rfl⟩

/-- 74:40 (Pym 14, 1102). -/
def v0_39 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 14 ∧ verseTotal .Arabic v0_39 = 1102 := ⟨rfl, rfl⟩

/-- 74:41 (Pym 10, 494). -/
def v0_40 : VerseOf .Arabic := [
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 10 ∧ verseTotal .Arabic v0_40 = 494 := ⟨rfl, rfl⟩

/-- 74:42 (Pym 12, 661). -/
def v0_41 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Seen, .Lam, .Kaf, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Seen, .Qaf, .Ra]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 12 ∧ verseTotal .Arabic v0_41 = 661 := ⟨rfl, rfl⟩

/-- 74:43 (Pym 18, 619). -/
def v0_42 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Mim],
    [.Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Sad, .Lam, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 18 ∧ verseTotal .Arabic v0_42 = 619 := ⟨rfl, rfl⟩

/-- 74:44 (Pym 16, 526). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim],
    [.Nun, .Kaf],
    [.Nun, .Tta, .Ain, .Mim],
    [.Alif, .Lam, .Mim, .Seen, .Kaf, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 16 ∧ verseTotal .Arabic v0_43 = 526 := ⟨rfl, rfl⟩

/-- 74:45 (Pym 18, 3145). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Nun, .Alif],
    [.Nun, .Kha, .Waw, .Dad],
    [.Mim, .Ain],
    [.Alif, .Lam, .Kha, .Alif, .Ya, .Dad, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 18 ∧ verseTotal .Arabic v0_44 = 3145 := ⟨rfl, rfl⟩

/-- 74:46 (Pym 17, 1002). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Nun, .Alif],
    [.Nun, .Kaf, .Dhal, .Ba],
    [.Ba, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 17 ∧ verseTotal .Arabic v0_45 = 1002 := ⟨rfl, rfl⟩

/-- 74:47 (Pym 14, 1072). -/
def v0_46 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Ta, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Qaf, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 14 ∧ verseTotal .Arabic v0_46 = 1072 := ⟨rfl, rfl⟩

/-- 74:48 (Pym 22, 1764). -/
def v0_47 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Ta, .Nun, .Fa, .Ain, .Ha, .Mim],
    [.Shin, .Fa, .Alif, .Ain, .Ha],
    [.Alif, .Lam, .Shin, .Alif, .Fa, .Ain, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 22 ∧ verseTotal .Arabic v0_47 = 1764 := ⟨rfl, rfl⟩

/-- 74:49 (Pym 21, 2842). -/
def v0_48 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ta, .Dhal, .Kaf, .Ra, .Ha],
    [.Mim, .Ain, .Ra, .Dad, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 21 ∧ verseTotal .Arabic v0_48 = 2842 := ⟨rfl, rfl⟩

/-- 74:50 (Pym 15, 1199). -/
def v0_49 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Hha, .Mim, .Ra],
    [.Mim, .Seen, .Ta, .Nun, .Fa, .Ra, .Ha]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 15 ∧ verseTotal .Arabic v0_49 = 1199 := ⟨rfl, rfl⟩

/-- 74:51 (Pym 10, 1141). -/
def v0_50 : VerseOf .Arabic := [
    [.Fa, .Ra, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Seen, .Waw, .Ra, .Ha]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 10 ∧ verseTotal .Arabic v0_50 = 1141 := ⟨rfl, rfl⟩

/-- 74:52 (Pym 31, 1943). -/
def v0_51 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ya, .Ra, .Ya, .Dal],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ra, .Ya],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Waw, .Ta, .Ya],
    [.Sad, .Hha, .Fa, .Alif],
    [.Mim, .Nun, .Shin, .Ra, .Ha]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 31 ∧ verseTotal .Arabic v0_51 = 1943 := ⟨rfl, rfl⟩

/-- 74:53 (Pym 19, 1698). -/
def v0_52 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Ba, .Lam],
    [.Lam, .Alif],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 19 ∧ verseTotal .Arabic v0_52 = 1698 := ⟨rfl, rfl⟩

/-- 74:54 (Pym 11, 1432). -/
def v0_53 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ta, .Dhal, .Kaf, .Ra, .Ha]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 11 ∧ verseTotal .Arabic v0_53 = 1432 := ⟨rfl, rfl⟩

/-- 74:55 (Pym 10, 1397). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Dhal, .Kaf, .Ra, .Ha]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 10 ∧ verseTotal .Arabic v0_54 = 1397 := ⟨rfl, rfl⟩

/-- 74:56 (Pym 44, 3486). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Waw, .Alif, .Ha, .Lam],
    [.Alif, .Lam, .Mim, .Ghain, .Fa, .Ra, .Ha]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 44 ∧ verseTotal .Arabic v0_55 = 3486 := ⟨rfl, rfl⟩
