/-!
# The Tapestry — Quran 089, part 1 of 1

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


/-- 89:1 (Pym 25, 1106). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Fa, .Jim, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 25 ∧ verseTotal .Arabic v0_0 = 1106 := ⟨rfl, rfl⟩

/-- 89:2 (Pym 8, 647). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Alif, .Lam],
    [.Ain, .Shin, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 8 ∧ verseTotal .Arabic v0_1 = 647 := ⟨rfl, rfl⟩

/-- 89:3 (Pym 12, 1130). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Shin, .Fa, .Ain],
    [.Waw, .Alif, .Lam, .Waw, .Ta, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 12 ∧ verseTotal .Arabic v0_2 = 1130 := ⟨rfl, rfl⟩

/-- 89:4 (Pym 12, 1079). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Ya, .Seen, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 12 ∧ verseTotal .Arabic v0_3 = 1079 := ⟨rfl, rfl⟩

/-- 89:5 (Pym 16, 2026). -/
def v0_4 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Qaf, .Seen, .Mim],
    [.Lam, .Dhal, .Ya],
    [.Hha, .Jim, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 16 ∧ verseTotal .Arabic v0_4 = 2026 := ⟨rfl, rfl⟩

/-- 89:6 (Pym 18, 1260). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Fa, .Ain, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Ain, .Alif, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 18 ∧ verseTotal .Arabic v0_5 = 1260 := ⟨rfl, rfl⟩

/-- 89:7 (Pym 12, 1488). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Ra, .Mim],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Ain, .Mim, .Alif, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 12 ∧ verseTotal .Arabic v0_6 = 1488 := ⟨rfl, rfl⟩

/-- 89:8 (Pym 23, 1985). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ta, .Ya],
    [.Lam, .Mim],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Tha, .Lam, .Ha, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Dal]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 23 ∧ verseTotal .Arabic v0_7 = 1985 := ⟨rfl, rfl⟩

/-- 89:9 (Pym 26, 2325). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Jim, .Alif, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Kha, .Ra],
    [.Ba, .Alif, .Lam, .Waw, .Alif, .Dal]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 26 ∧ verseTotal .Arabic v0_8 = 2325 := ⟨rfl, rfl⟩

/-- 89:10 (Pym 15, 1565). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ra, .Ain, .Waw, .Nun],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Alif, .Waw, .Ta, .Alif, .Dal]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 15 ∧ verseTotal .Arabic v0_9 = 1565 := ⟨rfl, rfl⟩

/-- 89:11 (Pym 17, 1965). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Tta, .Ghain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Dal]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 17 ∧ verseTotal .Arabic v0_10 = 1965 := ⟨rfl, rfl⟩

/-- 89:12 (Pym 17, 1080). -/
def v0_11 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kaf, .Tha, .Ra, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Fa, .Seen, .Alif, .Dal]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 17 ∧ verseTotal .Arabic v0_11 = 1080 := ⟨rfl, rfl⟩

/-- 89:13 (Pym 18, 1397). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Sad, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Seen, .Waw, .Tta],
    [.Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 18 ∧ verseTotal .Arabic v0_12 = 1397 := ⟨rfl, rfl⟩

/-- 89:14 (Pym 14, 671). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ba, .Alif, .Lam, .Mim, .Ra, .Sad, .Alif, .Dal]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 14 ∧ verseTotal .Arabic v0_13 = 671 := ⟨rfl, rfl⟩

/-- 89:15 (Pym 49, 2970). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ba, .Ta, .Lam, .Alif, .Ha],
    [.Ra, .Ba, .Ha],
    [.Fa, .Alif, .Kaf, .Ra, .Mim, .Ha],
    [.Waw, .Nun, .Ain, .Mim, .Ha],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Ra, .Ba, .Ya],
    [.Alif, .Kaf, .Ra, .Mim, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 49 ∧ verseTotal .Arabic v0_14 = 2970 := ⟨rfl, rfl⟩

/-- 89:16 (Pym 40, 2586). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ba, .Ta, .Lam, .Alif, .Ha],
    [.Fa, .Qaf, .Dal, .Ra],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ra, .Zay, .Qaf, .Ha],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Ra, .Ba, .Ya],
    [.Alif, .Ha, .Alif, .Nun, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 40 ∧ verseTotal .Arabic v0_15 = 2586 := ⟨rfl, rfl⟩

/-- 89:17 (Pym 19, 1321). -/
def v0_16 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Ba, .Lam],
    [.Lam, .Alif],
    [.Ta, .Kaf, .Ra, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Ta, .Ya, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 19 ∧ verseTotal .Arabic v0_16 = 1321 := ⟨rfl, rfl⟩

/-- 89:18 (Pym 23, 1743). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Alif, .Dad, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Tta, .Ain, .Alif, .Mim],
    [.Alif, .Lam, .Mim, .Seen, .Kaf, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 23 ∧ verseTotal .Arabic v0_17 = 1743 := ⟨rfl, rfl⟩

/-- 89:19 (Pym 20, 1768). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Ta, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Ta, .Ra, .Alif, .Tha],
    [.Alif, .Kaf, .Lam, .Alif],
    [.Lam, .Mim, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 20 ∧ verseTotal .Arabic v0_18 = 1768 := ⟨rfl, rfl⟩

/-- 89:20 (Pym 17, 629). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Ta, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Lam],
    [.Hha, .Ba, .Alif],
    [.Jim, .Mim, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 17 ∧ verseTotal .Arabic v0_19 = 629 := ⟨rfl, rfl⟩

/-- 89:21 (Pym 20, 2259). -/
def v0_20 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Kaf, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Dal, .Kaf, .Alif],
    [.Dal, .Kaf, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 20 ∧ verseTotal .Arabic v0_20 = 2259 := ⟨rfl, rfl⟩

/-- 89:22 (Pym 19, 702). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Sad, .Fa, .Alif],
    [.Sad, .Fa, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 19 ∧ verseTotal .Arabic v0_21 = 702 := ⟨rfl, rfl⟩

/-- 89:23 (Pym 43, 4238). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ya, .Alif],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ba, .Jim, .Ha, .Nun, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Waw, .Alif, .Nun, .Ya],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Ya]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 43 ∧ verseTotal .Arabic v0_22 = 4238 := ⟨rfl, rfl⟩

/-- 89:24 (Pym 21, 1660). -/
def v0_23 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Waw, .Lam],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Lam, .Hha, .Ya, .Alif, .Ta, .Ya]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 21 ∧ verseTotal .Arabic v0_23 = 1660 := ⟨rfl, rfl⟩

/-- 89:25 (Pym 20, 2450). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Alif],
    [.Ya, .Ain, .Dhal, .Ba],
    [.Ain, .Dhal, .Alif, .Ba, .Ha],
    [.Alif, .Hha, .Dal]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 20 ∧ verseTotal .Arabic v0_24 = 2450 := ⟨rfl, rfl⟩

/-- 89:26 (Pym 15, 1278). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Waw, .Tha, .Qaf],
    [.Waw, .Tha, .Alif, .Qaf, .Ha],
    [.Alif, .Hha, .Dal]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 15 ∧ verseTotal .Arabic v0_25 = 1278 := ⟨rfl, rfl⟩

/-- 89:27 (Pym 20, 834). -/
def v0_26 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Fa, .Seen],
    [.Alif, .Lam, .Mim, .Tta, .Mim, .Ya, .Nun, .Ha]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 20 ∧ verseTotal .Arabic v0_26 = 834 := ⟨rfl, rfl⟩

/-- 89:28 (Pym 21, 2618). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Ra, .Jim, .Ain, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Ra, .Alif, .Dad, .Ya, .Ha],
    [.Mim, .Ra, .Dad, .Ya, .Ha]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 21 ∧ verseTotal .Arabic v0_27 = 2618 := ⟨rfl, rfl⟩

/-- 89:29 (Pym 13, 902). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dal, .Kha, .Lam, .Ya],
    [.Fa, .Ya],
    [.Ain, .Ba, .Alif, .Dal, .Ya]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 13 ∧ verseTotal .Arabic v0_28 = 902 := ⟨rfl, rfl⟩

/-- 89:30 (Pym 10, 1114). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Ya],
    [.Jim, .Nun, .Ta, .Ya]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 10 ∧ verseTotal .Arabic v0_29 = 1114 := ⟨rfl, rfl⟩
