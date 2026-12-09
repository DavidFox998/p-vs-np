/-!
# The Tapestry — Quran 079, part 1 of 1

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


/-- 79:1 (Pym 32, 2653). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Zay, .Ain, .Alif, .Ta],
    [.Ghain, .Ra, .Qaf, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 32 ∧ verseTotal .Arabic v0_0 = 2653 := ⟨rfl, rfl⟩

/-- 79:2 (Pym 13, 1158). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Shin, .Tta, .Alif, .Ta],
    [.Nun, .Shin, .Tta, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 1158 := ⟨rfl, rfl⟩

/-- 79:3 (Pym 13, 580). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Alif, .Ba, .Hha, .Alif, .Ta],
    [.Seen, .Ba, .Hha, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 13 ∧ verseTotal .Arabic v0_2 = 580 := ⟨rfl, rfl⟩

/-- 79:4 (Pym 13, 838). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Seen, .Alif, .Ba, .Qaf, .Alif, .Ta],
    [.Seen, .Ba, .Qaf, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 13 ∧ verseTotal .Arabic v0_3 = 838 := ⟨rfl, rfl⟩

/-- 79:5 (Pym 13, 1000). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Mim, .Dal, .Ba, .Ra, .Alif, .Ta],
    [.Alif, .Mim, .Ra, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 13 ∧ verseTotal .Arabic v0_4 = 1000 := ⟨rfl, rfl⟩

/-- 79:6 (Pym 14, 1059). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Ra, .Jim, .Fa],
    [.Alif, .Lam, .Ra, .Alif, .Jim, .Fa, .Ha]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 14 ∧ verseTotal .Arabic v0_5 = 1059 := ⟨rfl, rfl⟩

/-- 79:7 (Pym 13, 1199). -/
def v0_6 : VerseOf .Arabic := [
    [.Ta, .Ta, .Ba, .Ain, .Ha, .Alif],
    [.Alif, .Lam, .Ra, .Alif, .Dal, .Fa, .Ha]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 13 ∧ verseTotal .Arabic v0_6 = 1199 := ⟨rfl, rfl⟩

/-- 79:8 (Pym 14, 999). -/
def v0_7 : VerseOf .Arabic := [
    [.Qaf, .Lam, .Waw, .Ba],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Waw, .Alif, .Jim, .Fa, .Ha]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 999 := ⟨rfl, rfl⟩

/-- 79:9 (Pym 12, 1276). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Alif],
    [.Kha, .Alif, .Shin, .Ain, .Ha]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 12 ∧ verseTotal .Arabic v0_8 = 1276 := ⟨rfl, rfl⟩

/-- 79:10 (Pym 27, 1010). -/
def v0_9 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Ra, .Dal, .Waw, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Alif, .Fa, .Ra, .Ha]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 27 ∧ verseTotal .Arabic v0_9 = 1010 := ⟨rfl, rfl⟩

/-- 79:11 (Pym 16, 2641). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Alif, .Dhal, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Zah, .Alif, .Mim, .Alif],
    [.Nun, .Kha, .Ra, .Ha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 16 ∧ verseTotal .Arabic v0_10 = 2641 := ⟨rfl, rfl⟩

/-- 79:12 (Pym 19, 2381). -/
def v0_11 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ta, .Lam, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Kaf, .Ra, .Ha],
    [.Kha, .Alif, .Seen, .Ra, .Ha]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 19 ∧ verseTotal .Arabic v0_11 = 2381 := ⟨rfl, rfl⟩

/-- 79:13 (Pym 16, 426). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ha, .Ya],
    [.Zay, .Jim, .Ra, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 16 ∧ verseTotal .Arabic v0_12 = 426 := ⟨rfl, rfl⟩

/-- 79:14 (Pym 14, 1131). -/
def v0_13 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ba, .Alif, .Lam, .Seen, .Alif, .Ha, .Ra, .Ha]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 14 ∧ verseTotal .Arabic v0_13 = 1131 := ⟨rfl, rfl⟩

/-- 79:15 (Pym 14, 1095). -/
def v0_14 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Alif, .Ta, .Alif, .Kaf],
    [.Hha, .Dal, .Ya, .Tha],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 14 ∧ verseTotal .Arabic v0_14 = 1095 := ⟨rfl, rfl⟩

/-- 79:16 (Pym 25, 1273). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Alif, .Ha],
    [.Ra, .Ba, .Ha],
    [.Ba, .Alif, .Lam, .Waw, .Alif, .Dal],
    [.Alif, .Lam, .Mim, .Qaf, .Dal, .Seen],
    [.Tta, .Waw, .Ya]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 25 ∧ verseTotal .Arabic v0_15 = 1273 := ⟨rfl, rfl⟩

/-- 79:17 (Pym 18, 2230). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Ha, .Ba],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Tta, .Ghain, .Ya]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 18 ∧ verseTotal .Arabic v0_16 = 2230 := ⟨rfl, rfl⟩

/-- 79:18 (Pym 16, 824). -/
def v0_17 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Lam],
    [.Ha, .Lam],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ta, .Zay, .Kaf, .Ya]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 16 ∧ verseTotal .Arabic v0_17 = 824 := ⟨rfl, rfl⟩

/-- 79:19 (Pym 17, 1699). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ha, .Dal, .Ya, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Ta, .Kha, .Shin, .Ya]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 17 ∧ verseTotal .Arabic v0_18 = 1699 := ⟨rfl, rfl⟩

/-- 79:20 (Pym 16, 597). -/
def v0_19 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Alif, .Ha],
    [.Alif, .Lam, .Alif, .Ya, .Ha],
    [.Alif, .Lam, .Kaf, .Ba, .Ra, .Ya]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 16 ∧ verseTotal .Arabic v0_19 = 597 := ⟨rfl, rfl⟩

/-- 79:21 (Pym 8, 978). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba],
    [.Waw, .Ain, .Sad, .Ya]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 8 ∧ verseTotal .Arabic v0_20 = 978 := ⟨rfl, rfl⟩

/-- 79:22 (Pym 10, 897). -/
def v0_21 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Dal, .Ba, .Ra],
    [.Ya, .Seen, .Ain, .Ya]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 10 ∧ verseTotal .Arabic v0_21 = 897 := ⟨rfl, rfl⟩

/-- 79:23 (Pym 9, 733). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Hha, .Shin, .Ra],
    [.Fa, .Nun, .Alif, .Dal, .Ya]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 9 ∧ verseTotal .Arabic v0_22 = 733 := ⟨rfl, rfl⟩

/-- 79:24 (Pym 17, 667). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 17 ∧ verseTotal .Arabic v0_23 = 667 := ⟨rfl, rfl⟩

/-- 79:25 (Pym 26, 2474). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Kaf, .Alif, .Lam],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 26 ∧ verseTotal .Arabic v0_24 = 2474 := ⟨rfl, rfl⟩

/-- 79:26 (Pym 19, 2238). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ain, .Ba, .Ra, .Ha],
    [.Lam, .Mim, .Nun],
    [.Ya, .Kha, .Shin, .Ya]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 19 ∧ verseTotal .Arabic v0_25 = 2238 := ⟨rfl, rfl⟩

/-- 79:27 (Pym 25, 1761). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Shin, .Dal],
    [.Kha, .Lam, .Qaf, .Alif],
    [.Alif, .Mim],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Nun, .Alif, .Ha, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 25 ∧ verseTotal .Arabic v0_26 = 1761 := ⟨rfl, rfl⟩

/-- 79:28 (Pym 14, 629). -/
def v0_27 : VerseOf .Arabic := [
    [.Ra, .Fa, .Ain],
    [.Seen, .Mim, .Kaf, .Ha, .Alif],
    [.Fa, .Seen, .Waw, .Alif, .Ha, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 14 ∧ verseTotal .Arabic v0_27 = 629 := ⟨rfl, rfl⟩

/-- 79:29 (Pym 20, 3017). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ghain, .Tta, .Shin],
    [.Lam, .Ya, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Kha, .Ra, .Jim],
    [.Dad, .Hha, .Alif, .Ha, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 20 ∧ verseTotal .Arabic v0_28 = 3017 := ⟨rfl, rfl⟩

/-- 79:30 (Pym 17, 1883). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Dal, .Hha, .Alif, .Ha, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 17 ∧ verseTotal .Arabic v0_29 = 1883 := ⟨rfl, rfl⟩

/-- 79:31 (Pym 20, 1271). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Mim, .Alif, .Alif, .Ha, .Alif],
    [.Waw, .Mim, .Ra, .Ain, .Alif, .Ha, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 20 ∧ verseTotal .Arabic v0_30 = 1271 := ⟨rfl, rfl⟩

/-- 79:32 (Pym 13, 341). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Alif, .Ra, .Seen, .Alif, .Ha, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 13 ∧ verseTotal .Arabic v0_31 = 341 := ⟨rfl, rfl⟩

/-- 79:33 (Pym 17, 860). -/
def v0_32 : VerseOf .Arabic := [
    [.Mim, .Ta, .Alif, .Ain, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim, .Kaf, .Mim]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 17 ∧ verseTotal .Arabic v0_32 = 860 := ⟨rfl, rfl⟩

/-- 79:34 (Pym 20, 1536). -/
def v0_33 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta],
    [.Alif, .Lam, .Tta, .Alif, .Mim, .Ha],
    [.Alif, .Lam, .Kaf, .Ba, .Ra, .Ya]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 20 ∧ verseTotal .Arabic v0_33 = 1536 := ⟨rfl, rfl⟩

/-- 79:35 (Pym 20, 1760). -/
def v0_34 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Alif],
    [.Seen, .Ain, .Ya]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 20 ∧ verseTotal .Arabic v0_34 = 1760 := ⟨rfl, rfl⟩

/-- 79:36 (Pym 17, 1047). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Ba, .Ra, .Zay, .Ta],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim],
    [.Lam, .Mim, .Nun],
    [.Ya, .Ra, .Ya]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 17 ∧ verseTotal .Arabic v0_35 = 1047 := ⟨rfl, rfl⟩

/-- 79:37 (Pym 9, 1231). -/
def v0_36 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Tta, .Ghain, .Ya]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 9 ∧ verseTotal .Arabic v0_36 = 1231 := ⟨rfl, rfl⟩

/-- 79:38 (Pym 16, 858). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Tha, .Ra],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 16 ∧ verseTotal .Arabic v0_37 = 858 := ⟨rfl, rfl⟩

/-- 79:39 (Pym 17, 326). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim],
    [.Ha, .Ya],
    [.Alif, .Lam, .Mim, .Alif, .Waw, .Ya]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 17 ∧ verseTotal .Arabic v0_38 = 326 := ⟨rfl, rfl⟩

/-- 79:40 (Pym 32, 1671). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Kha, .Alif, .Fa],
    [.Mim, .Qaf, .Alif, .Mim],
    [.Ra, .Ba, .Ha],
    [.Waw, .Nun, .Ha, .Ya],
    [.Alif, .Lam, .Nun, .Fa, .Seen],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ha, .Waw, .Ya]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 32 ∧ verseTotal .Arabic v0_39 = 1671 := ⟨rfl, rfl⟩

/-- 79:41 (Pym 16, 323). -/
def v0_40 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ha, .Ya],
    [.Alif, .Lam, .Mim, .Alif, .Waw, .Ya]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 16 ∧ verseTotal .Arabic v0_40 = 323 := ⟨rfl, rfl⟩

/-- 79:42 (Pym 25, 833). -/
def v0_41 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Ya, .Alif, .Nun],
    [.Mim, .Ra, .Seen, .Alif, .Ha, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 25 ∧ verseTotal .Arabic v0_41 = 833 := ⟨rfl, rfl⟩

/-- 79:43 (Pym 14, 1598). -/
def v0_42 : VerseOf .Arabic := [
    [.Fa, .Ya, .Mim],
    [.Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra, .Alif, .Ha, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 14 ∧ verseTotal .Arabic v0_42 = 1598 := ⟨rfl, rfl⟩

/-- 79:44 (Pym 13, 765). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun, .Ta, .Ha, .Alif, .Ha, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 13 ∧ verseTotal .Arabic v0_43 = 765 := ⟨rfl, rfl⟩

/-- 79:45 (Pym 19, 2540). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Nun, .Dhal, .Ra],
    [.Mim, .Nun],
    [.Ya, .Kha, .Shin, .Alif, .Ha, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 19 ∧ verseTotal .Arabic v0_44 = 2540 := ⟨rfl, rfl⟩

/-- 79:46 (Pym 36, 2302). -/
def v0_45 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ra, .Waw, .Nun, .Ha, .Alif],
    [.Lam, .Mim],
    [.Ya, .Lam, .Ba, .Tha, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ain, .Shin, .Ya, .Ha],
    [.Alif, .Waw],
    [.Dad, .Hha, .Alif, .Ha, .Alif]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 36 ∧ verseTotal .Arabic v0_45 = 2302 := ⟨rfl, rfl⟩
