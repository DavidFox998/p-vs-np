/-!
# The Tapestry — Quran 056, part 1 of 1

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


/-- 56:1 (Pym 33, 2277). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Waw, .Qaf, .Ain, .Ta],
    [.Alif, .Lam, .Waw, .Alif, .Qaf, .Ain, .Ha]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 33 ∧ verseTotal .Arabic v0_0 = 2277 := ⟨rfl, rfl⟩

/-- 56:2 (Pym 15, 1440). -/
def v0_1 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Lam, .Waw, .Qaf, .Ain, .Ta, .Ha, .Alif],
    [.Kaf, .Alif, .Dhal, .Ba, .Ha]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 15 ∧ verseTotal .Arabic v0_1 = 1440 := ⟨rfl, rfl⟩

/-- 56:3 (Pym 10, 1842). -/
def v0_2 : VerseOf .Arabic := [
    [.Kha, .Alif, .Fa, .Dad, .Ha],
    [.Ra, .Alif, .Fa, .Ain, .Ha]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 10 ∧ verseTotal .Arabic v0_2 = 1842 := ⟨rfl, rfl⟩

/-- 56:4 (Pym 14, 2541). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Alif],
    [.Ra, .Jim, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ra, .Jim, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 14 ∧ verseTotal .Arabic v0_3 = 2541 := ⟨rfl, rfl⟩

/-- 56:5 (Pym 13, 598). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Ba, .Seen, .Ta],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ba, .Seen, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 13 ∧ verseTotal .Arabic v0_4 = 598 := ⟨rfl, rfl⟩

/-- 56:6 (Pym 14, 1153). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Alif, .Nun, .Ta],
    [.Ha, .Ba, .Alif, .Alif],
    [.Mim, .Nun, .Ba, .Tha, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 14 ∧ verseTotal .Arabic v0_5 = 1153 := ⟨rfl, rfl⟩

/-- 56:7 (Pym 16, 1571). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Tha, .Lam, .Alif, .Tha, .Ha]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 16 ∧ verseTotal .Arabic v0_6 = 1571 := ⟨rfl, rfl⟩

/-- 56:8 (Pym 27, 677). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ya, .Mim, .Nun, .Ha],
    [.Mim, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ya, .Mim, .Nun, .Ha]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 27 ∧ verseTotal .Arabic v0_7 = 677 := ⟨rfl, rfl⟩

/-- 56:9 (Pym 27, 1085). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Alif, .Mim, .Ha],
    [.Mim, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Alif, .Mim, .Ha]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 27 ∧ verseTotal .Arabic v0_8 = 1085 := ⟨rfl, rfl⟩

/-- 56:10 (Pym 17, 506). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Alif, .Ba, .Qaf, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ba, .Qaf, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 17 ∧ verseTotal .Arabic v0_9 = 506 := ⟨rfl, rfl⟩

/-- 56:11 (Pym 13, 496). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 13 ∧ verseTotal .Arabic v0_10 = 496 := ⟨rfl, rfl⟩

/-- 56:12 (Pym 12, 745). -/
def v0_11 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 12 ∧ verseTotal .Arabic v0_11 = 745 := ⟨rfl, rfl⟩

/-- 56:13 (Pym 12, 753). -/
def v0_12 : VerseOf .Arabic := [
    [.Tha, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 12 ∧ verseTotal .Arabic v0_12 = 753 := ⟨rfl, rfl⟩

/-- 56:14 (Pym 14, 1158). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam, .Ya, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 14 ∧ verseTotal .Arabic v0_13 = 1158 := ⟨rfl, rfl⟩

/-- 56:15 (Pym 12, 1477). -/
def v0_14 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Seen, .Ra, .Ra],
    [.Mim, .Waw, .Dad, .Waw, .Nun, .Ha]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 12 ∧ verseTotal .Arabic v0_14 = 1477 := ⟨rfl, rfl⟩

/-- 56:16 (Pym 19, 1279). -/
def v0_15 : VerseOf .Arabic := [
    [.Mim, .Ta, .Kaf, .Ya, .Ya, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Mim, .Ta, .Qaf, .Alif, .Ba, .Lam, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 19 ∧ verseTotal .Arabic v0_15 = 1279 := ⟨rfl, rfl⟩

/-- 56:17 (Pym 20, 1081). -/
def v0_16 : VerseOf .Arabic := [
    [.Ya, .Tta, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Dal, .Alif, .Nun],
    [.Mim, .Kha, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 20 ∧ verseTotal .Arabic v0_16 = 1081 := ⟨rfl, rfl⟩

/-- 56:18 (Pym 23, 699). -/
def v0_17 : VerseOf .Arabic := [
    [.Ba, .Alif, .Kaf, .Waw, .Alif, .Ba],
    [.Waw, .Alif, .Ba, .Alif, .Ra, .Ya, .Qaf],
    [.Waw, .Kaf, .Alif, .Seen],
    [.Mim, .Nun],
    [.Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 23 ∧ verseTotal .Arabic v0_17 = 699 := ⟨rfl, rfl⟩

/-- 56:19 (Pym 21, 627). -/
def v0_18 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Sad, .Dal, .Ain, .Waw, .Nun],
    [.Ain, .Nun, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Zay, .Fa, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 21 ∧ verseTotal .Arabic v0_18 = 627 := ⟨rfl, rfl⟩

/-- 56:20 (Pym 16, 1474). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ya, .Ta, .Kha, .Ya, .Ra, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 16 ∧ verseTotal .Arabic v0_19 = 1474 := ⟨rfl, rfl⟩

/-- 56:21 (Pym 16, 1155). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Lam, .Hha, .Mim],
    [.Tta, .Ya, .Ra],
    [.Mim, .Mim, .Alif],
    [.Ya, .Shin, .Ta, .Ha, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 16 ∧ verseTotal .Arabic v0_20 = 1155 := ⟨rfl, rfl⟩

/-- 56:22 (Pym 7, 350). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Hha, .Waw, .Ra],
    [.Ain, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 7 ∧ verseTotal .Arabic v0_21 = 350 := ⟨rfl, rfl⟩

/-- 56:23 (Pym 19, 892). -/
def v0_22 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Mim, .Kaf, .Nun, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 19 ∧ verseTotal .Arabic v0_22 = 892 := ⟨rfl, rfl⟩

/-- 56:24 (Pym 18, 339). -/
def v0_23 : VerseOf .Arabic := [
    [.Jim, .Zay, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 18 ∧ verseTotal .Arabic v0_23 = 339 := ⟨rfl, rfl⟩

/-- 56:25 (Pym 25, 2389). -/
def v0_24 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Ghain, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Alif, .Tha, .Ya, .Mim, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 25 ∧ verseTotal .Arabic v0_24 = 2389 := ⟨rfl, rfl⟩

/-- 56:26 (Pym 17, 437). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Qaf, .Ya, .Lam, .Alif],
    [.Seen, .Lam, .Alif, .Mim, .Alif],
    [.Seen, .Lam, .Alif, .Mim, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 17 ∧ verseTotal .Arabic v0_25 = 437 := ⟨rfl, rfl⟩

/-- 56:27 (Pym 25, 533). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun],
    [.Mim, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 25 ∧ verseTotal .Arabic v0_26 = 533 := ⟨rfl, rfl⟩

/-- 56:28 (Pym 10, 1804). -/
def v0_27 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Seen, .Dal, .Ra],
    [.Mim, .Kha, .Dad, .Waw, .Dal]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 10 ∧ verseTotal .Arabic v0_27 = 1804 := ⟨rfl, rfl⟩

/-- 56:29 (Pym 9, 953). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Tta, .Lam, .Hha],
    [.Mim, .Nun, .Dad, .Waw, .Dal]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 9 ∧ verseTotal .Arabic v0_28 = 953 := ⟨rfl, rfl⟩

/-- 56:30 (Pym 8, 1030). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Zah, .Lam],
    [.Mim, .Mim, .Dal, .Waw, .Dal]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 8 ∧ verseTotal .Arabic v0_29 = 1030 := ⟨rfl, rfl⟩

/-- 56:31 (Pym 9, 176). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif, .Alif],
    [.Mim, .Seen, .Kaf, .Waw, .Ba]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 9 ∧ verseTotal .Arabic v0_30 = 176 := ⟨rfl, rfl⟩

/-- 56:32 (Pym 11, 852). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Ha]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 11 ∧ verseTotal .Arabic v0_31 = 852 := ⟨rfl, rfl⟩

/-- 56:33 (Pym 17, 509). -/
def v0_32 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Mim, .Qaf, .Tta, .Waw, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Mim, .Mim, .Nun, .Waw, .Ain, .Ha]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 17 ∧ verseTotal .Arabic v0_32 = 509 := ⟨rfl, rfl⟩

/-- 56:34 (Pym 10, 987). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ra, .Shin],
    [.Mim, .Ra, .Fa, .Waw, .Ain, .Ha]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 10 ∧ verseTotal .Arabic v0_33 = 987 := ⟨rfl, rfl⟩

/-- 56:35 (Pym 16, 863). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Shin, .Alif, .Nun, .Alif, .Ha, .Nun],
    [.Alif, .Nun, .Shin, .Alif, .Alif]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 16 ∧ verseTotal .Arabic v0_34 = 863 := ⟨rfl, rfl⟩

/-- 56:36 (Pym 14, 514). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Nun],
    [.Alif, .Ba, .Kaf, .Alif, .Ra, .Alif]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 14 ∧ verseTotal .Arabic v0_35 = 514 := ⟨rfl, rfl⟩

/-- 56:37 (Pym 10, 878). -/
def v0_36 : VerseOf .Arabic := [
    [.Ain, .Ra, .Ba, .Alif],
    [.Alif, .Ta, .Ra, .Alif, .Ba, .Alif]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 10 ∧ verseTotal .Arabic v0_36 = 878 := ⟨rfl, rfl⟩

/-- 56:38 (Pym 12, 273). -/
def v0_37 : VerseOf .Arabic := [
    [.Lam, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 12 ∧ verseTotal .Arabic v0_37 = 273 := ⟨rfl, rfl⟩

/-- 56:39 (Pym 12, 753). -/
def v0_38 : VerseOf .Arabic := [
    [.Tha, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 12 ∧ verseTotal .Arabic v0_38 = 753 := ⟨rfl, rfl⟩

/-- 56:40 (Pym 13, 1523). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Tha, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 13 ∧ verseTotal .Arabic v0_39 = 1523 := ⟨rfl, rfl⟩

/-- 56:41 (Pym 25, 1055). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Shin, .Mim, .Alif, .Lam],
    [.Mim, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Shin, .Mim, .Alif, .Lam]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 25 ∧ verseTotal .Arabic v0_40 = 1055 := ⟨rfl, rfl⟩

/-- 56:42 (Pym 11, 340). -/
def v0_41 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Seen, .Mim, .Waw, .Mim],
    [.Waw, .Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 11 ∧ verseTotal .Arabic v0_41 = 340 := ⟨rfl, rfl⟩

/-- 56:43 (Pym 10, 1130). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Zah, .Lam],
    [.Mim, .Nun],
    [.Ya, .Hha, .Mim, .Waw, .Mim]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 10 ∧ verseTotal .Arabic v0_42 = 1130 := ⟨rfl, rfl⟩

/-- 56:44 (Pym 13, 545). -/
def v0_43 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ba, .Alif, .Ra, .Dal],
    [.Waw, .Lam, .Alif],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 13 ∧ verseTotal .Arabic v0_43 = 545 := ⟨rfl, rfl⟩

/-- 56:45 (Pym 21, 1836). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Ta, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 21 ∧ verseTotal .Arabic v0_44 = 1836 := ⟨rfl, rfl⟩

/-- 56:46 (Pym 25, 2190). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Sad, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Nun, .Tha],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 25 ∧ verseTotal .Arabic v0_45 = 2190 := ⟨rfl, rfl⟩

/-- 56:47 (Pym 47, 3945). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Ya, .Dhal, .Alif],
    [.Mim, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Waw, .Ain, .Zah, .Alif, .Mim, .Alif],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Ba, .Ain, .Waw, .Tha, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 47 ∧ verseTotal .Arabic v0_46 = 3945 := ⟨rfl, rfl⟩

/-- 56:48 (Pym 15, 192). -/
def v0_47 : VerseOf .Arabic := [
    [.Alif, .Waw, .Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 15 ∧ verseTotal .Arabic v0_47 = 192 := ⟨rfl, rfl⟩

/-- 56:49 (Pym 19, 1207). -/
def v0_48 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 19 ∧ verseTotal .Arabic v0_48 = 1207 := ⟨rfl, rfl⟩

/-- 56:50 (Pym 24, 1079). -/
def v0_49 : VerseOf .Arabic := [
    [.Lam, .Mim, .Jim, .Mim, .Waw, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ya, .Qaf, .Alif, .Ta],
    [.Ya, .Waw, .Mim],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 24 ∧ verseTotal .Arabic v0_49 = 1079 := ⟨rfl, rfl⟩

/-- 56:51 (Pym 25, 2435). -/
def v0_50 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 25 ∧ verseTotal .Arabic v0_50 = 2435 := ⟨rfl, rfl⟩

/-- 56:52 (Pym 17, 973). -/
def v0_51 : VerseOf .Arabic := [
    [.Lam, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Mim, .Nun],
    [.Shin, .Jim, .Ra],
    [.Mim, .Nun],
    [.Zay, .Qaf, .Waw, .Mim]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 17 ∧ verseTotal .Arabic v0_51 = 973 := ⟨rfl, rfl⟩

/-- 56:53 (Pym 17, 411). -/
def v0_52 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif, .Lam, .Ya, .Waw, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Lam, .Ba, .Tta, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 17 ∧ verseTotal .Arabic v0_52 = 411 := ⟨rfl, rfl⟩

/-- 56:54 (Pym 19, 973). -/
def v0_53 : VerseOf .Arabic := [
    [.Fa, .Shin, .Alif, .Ra, .Ba, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 19 ∧ verseTotal .Arabic v0_53 = 973 := ⟨rfl, rfl⟩

/-- 56:55 (Pym 15, 1227). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Shin, .Alif, .Ra, .Ba, .Waw, .Nun],
    [.Shin, .Ra, .Ba],
    [.Alif, .Lam, .Ha, .Ya, .Mim]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 15 ∧ verseTotal .Arabic v0_54 = 1227 := ⟨rfl, rfl⟩

/-- 56:56 (Pym 16, 989). -/
def v0_55 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Nun, .Zay, .Lam, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 16 ∧ verseTotal .Arabic v0_55 = 989 := ⟨rfl, rfl⟩

/-- 56:57 (Pym 21, 1746). -/
def v0_56 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Ta, .Sad, .Dal, .Qaf, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 21 ∧ verseTotal .Arabic v0_56 = 1746 := ⟨rfl, rfl⟩

/-- 56:58 (Pym 14, 1319). -/
def v0_57 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Mim, .Alif],
    [.Ta, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 14 ∧ verseTotal .Arabic v0_57 = 1319 := ⟨rfl, rfl⟩

/-- 56:59 (Pym 25, 2650). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Kha, .Lam, .Qaf, .Waw, .Nun, .Ha],
    [.Alif, .Mim],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Qaf, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 25 ∧ verseTotal .Arabic v0_58 = 2650 := ⟨rfl, rfl⟩

/-- 56:60 (Pym 32, 1487). -/
def v0_59 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Qaf, .Dal, .Ra, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Seen, .Ba, .Waw, .Qaf, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 32 ∧ verseTotal .Arabic v0_59 = 1487 := ⟨rfl, rfl⟩

/-- 56:61 (Pym 35, 2113). -/
def v0_60 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Nun, .Ba, .Dal, .Lam],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Nun, .Nun, .Shin, .Ya, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 35 ∧ verseTotal .Arabic v0_60 = 2113 := ⟨rfl, rfl⟩

/-- 56:62 (Pym 32, 2708). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta, .Mim],
    [.Alif, .Lam, .Nun, .Shin, .Alif, .Ha],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya],
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 32 ∧ verseTotal .Arabic v0_61 = 2708 := ⟨rfl, rfl⟩

/-- 56:63 (Pym 15, 1937). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Mim, .Alif],
    [.Ta, .Hha, .Ra, .Tha, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 15 ∧ verseTotal .Arabic v0_62 = 1937 := ⟨rfl, rfl⟩

/-- 56:64 (Pym 25, 1744). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Zay, .Ra, .Ain, .Waw, .Nun, .Ha],
    [.Alif, .Mim],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Zay, .Alif, .Ra, .Ain, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 25 ∧ verseTotal .Arabic v0_63 = 1744 := ⟨rfl, rfl⟩

/-- 56:65 (Pym 29, 2647). -/
def v0_64 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Lam, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Hha, .Tta, .Alif, .Mim, .Alif],
    [.Fa, .Zah, .Lam, .Ta, .Mim],
    [.Ta, .Fa, .Kaf, .Ha, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 29 ∧ verseTotal .Arabic v0_64 = 2647 := ⟨rfl, rfl⟩

/-- 56:66 (Pym 10, 1418). -/
def v0_65 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Lam, .Mim, .Ghain, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 10 ∧ verseTotal .Arabic v0_65 = 1418 := ⟨rfl, rfl⟩

/-- 56:67 (Pym 12, 490). -/
def v0_66 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Nun, .Hha, .Nun],
    [.Mim, .Hha, .Ra, .Waw, .Mim, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 12 ∧ verseTotal .Arabic v0_66 = 490 := ⟨rfl, rfl⟩

/-- 56:68 (Pym 22, 2504). -/
def v0_67 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Shin, .Ra, .Ba, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 22 ∧ verseTotal .Arabic v0_67 = 2504 := ⟨rfl, rfl⟩

/-- 56:69 (Pym 33, 1612). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Nun, .Zay, .Lam, .Ta, .Mim, .Waw, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Zay, .Nun],
    [.Alif, .Mim],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Zay, .Lam, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 33 ∧ verseTotal .Arabic v0_68 = 1612 := ⟨rfl, rfl⟩

/-- 56:70 (Pym 28, 1679). -/
def v0_69 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Alif, .Jim, .Alif, .Jim, .Alif],
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 28 ∧ verseTotal .Arabic v0_69 = 1679 := ⟨rfl, rfl⟩

/-- 56:71 (Pym 21, 2117). -/
def v0_70 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ta, .Waw, .Ra, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 21 ∧ verseTotal .Arabic v0_70 = 2117 := ⟨rfl, rfl⟩

/-- 56:72 (Pym 30, 2829). -/
def v0_71 : VerseOf .Arabic := [
    [.Alif, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Nun, .Shin, .Alif, .Ta, .Mim],
    [.Shin, .Jim, .Ra, .Ta, .Ha, .Alif],
    [.Alif, .Mim],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Shin, .Ya, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 30 ∧ verseTotal .Arabic v0_71 = 2829 := ⟨rfl, rfl⟩

/-- 56:73 (Pym 28, 2377). -/
def v0_72 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Ha],
    [.Waw, .Mim, .Ta, .Alif, .Ain, .Alif],
    [.Lam, .Lam, .Mim, .Qaf, .Waw, .Ya, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 28 ∧ verseTotal .Arabic v0_72 = 2377 := ⟨rfl, rfl⟩

/-- 56:74 (Pym 17, 1526). -/
def v0_73 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ba, .Hha],
    [.Ba, .Alif, .Seen, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 17 ∧ verseTotal .Arabic v0_73 = 1526 := ⟨rfl, rfl⟩

/-- 56:75 (Pym 19, 661). -/
def v0_74 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Mim, .Waw, .Alif, .Qaf, .Ain],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Mim]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 19 ∧ verseTotal .Arabic v0_74 = 661 := ⟨rfl, rfl⟩

/-- 56:76 (Pym 20, 1944). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Qaf, .Seen, .Mim],
    [.Lam, .Waw],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 20 ∧ verseTotal .Arabic v0_75 = 1944 := ⟨rfl, rfl⟩

/-- 56:77 (Pym 12, 707). -/
def v0_76 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 12 ∧ verseTotal .Arabic v0_76 = 707 := ⟨rfl, rfl⟩

/-- 56:78 (Pym 11, 679). -/
def v0_77 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Kaf, .Nun, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 11 ∧ verseTotal .Arabic v0_77 = 679 := ⟨rfl, rfl⟩

/-- 56:79 (Pym 17, 519). -/
def v0_78 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Mim, .Seen, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Tta, .Ha, .Ra, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 17 ∧ verseTotal .Arabic v0_78 = 519 := ⟨rfl, rfl⟩

/-- 56:80 (Pym 17, 1021). -/
def v0_79 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 17 ∧ verseTotal .Arabic v0_79 = 1021 := ⟨rfl, rfl⟩

/-- 56:81 (Pym 22, 1988). -/
def v0_80 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Tha],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Dal, .Ha, .Nun, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 22 ∧ verseTotal .Arabic v0_80 = 1988 := ⟨rfl, rfl⟩

/-- 56:82 (Pym 22, 2221). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Ta, .Jim, .Ain, .Lam, .Waw, .Nun],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 22 ∧ verseTotal .Arabic v0_81 = 2221 := ⟨rfl, rfl⟩

/-- 56:83 (Pym 19, 2496). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain, .Ta],
    [.Alif, .Lam, .Hha, .Lam, .Qaf, .Waw, .Mim]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 19 ∧ verseTotal .Arabic v0_82 = 2496 := ⟨rfl, rfl⟩

/-- 56:84 (Pym 16, 2881). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Hha, .Ya, .Nun, .Ya, .Dhal],
    [.Ta, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 16 ∧ verseTotal .Arabic v0_83 = 2881 := ⟨rfl, rfl⟩

/-- 56:85 (Pym 28, 1498). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Nun, .Hha, .Nun],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 28 ∧ verseTotal .Arabic v0_84 = 1498 := ⟨rfl, rfl⟩

/-- 56:86 (Pym 20, 2082). -/
def v0_85 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Dal, .Ya, .Nun, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 20 ∧ verseTotal .Arabic v0_85 = 2082 := ⟨rfl, rfl⟩

/-- 56:87 (Pym 20, 1551). -/
def v0_86 : VerseOf .Arabic := [
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun, .Ha, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 20 ∧ verseTotal .Arabic v0_86 = 1551 := ⟨rfl, rfl⟩

/-- 56:88 (Pym 19, 767). -/
def v0_87 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 19 ∧ verseTotal .Arabic v0_87 = 767 := ⟨rfl, rfl⟩

/-- 56:89 (Pym 18, 1198). -/
def v0_88 : VerseOf .Arabic := [
    [.Fa, .Ra, .Waw, .Hha],
    [.Waw, .Ra, .Ya, .Hha, .Alif, .Nun],
    [.Waw, .Jim, .Nun, .Ta],
    [.Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 18 ∧ verseTotal .Arabic v0_88 = 1198 := ⟨rfl, rfl⟩

/-- 56:90 (Pym 22, 503). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 22 ∧ verseTotal .Arabic v0_89 = 503 := ⟨rfl, rfl⟩

/-- 56:91 (Pym 20, 594). -/
def v0_90 : VerseOf .Arabic := [
    [.Fa, .Seen, .Lam, .Alif, .Mim],
    [.Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 20 ∧ verseTotal .Arabic v0_90 = 594 := ⟨rfl, rfl⟩

/-- 56:92 (Pym 26, 2035). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 26 ∧ verseTotal .Arabic v0_91 = 2035 := ⟨rfl, rfl⟩

/-- 56:93 (Pym 10, 355). -/
def v0_92 : VerseOf .Arabic := [
    [.Fa, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 10 ∧ verseTotal .Arabic v0_92 = 355 := ⟨rfl, rfl⟩

/-- 56:94 (Pym 10, 602). -/
def v0_93 : VerseOf .Arabic := [
    [.Waw, .Ta, .Sad, .Lam, .Ya, .Ha],
    [.Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 10 ∧ verseTotal .Arabic v0_93 = 602 := ⟨rfl, rfl⟩

/-- 56:95 (Pym 16, 1107). -/
def v0_94 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ha, .Waw],
    [.Hha, .Qaf],
    [.Alif, .Lam, .Ya, .Qaf, .Ya, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 16 ∧ verseTotal .Arabic v0_94 = 1107 := ⟨rfl, rfl⟩

/-- 56:96 (Pym 17, 1526). -/
def v0_95 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ba, .Hha],
    [.Ba, .Alif, .Seen, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 17 ∧ verseTotal .Arabic v0_95 = 1526 := ⟨rfl, rfl⟩
