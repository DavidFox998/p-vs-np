/-!
# The Tapestry — Quran 083, part 1 of 1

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


/-- 83:1 (Pym 30, 1161). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Ya, .Lam],
    [.Lam, .Lam, .Mim, .Tta, .Fa, .Fa, .Ya, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 30 ∧ verseTotal .Arabic v0_0 = 1161 := ⟨rfl, rfl⟩

/-- 83:2 (Pym 30, 2816). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Kaf, .Ta, .Alif, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ya, .Seen, .Ta, .Waw, .Fa, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 30 ∧ verseTotal .Arabic v0_1 = 2816 := ⟨rfl, rfl⟩

/-- 83:3 (Pym 24, 1857). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Kaf, .Alif, .Lam, .Waw, .Ha, .Mim],
    [.Alif, .Waw],
    [.Waw, .Zay, .Nun, .Waw, .Ha, .Mim],
    [.Ya, .Kha, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 24 ∧ verseTotal .Arabic v0_2 = 1857 := ⟨rfl, rfl⟩

/-- 83:4 (Pym 22, 1829). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ya, .Zah, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Ba, .Ain, .Waw, .Tha, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 22 ∧ verseTotal .Arabic v0_3 = 1829 := ⟨rfl, rfl⟩

/-- 83:5 (Pym 8, 1106). -/
def v0_4 : VerseOf .Arabic := [
    [.Lam, .Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 8 ∧ verseTotal .Arabic v0_4 = 1106 := ⟨rfl, rfl⟩

/-- 83:6 (Pym 23, 818). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 23 ∧ verseTotal .Arabic v0_5 = 818 := ⟨rfl, rfl⟩

/-- 83:7 (Pym 22, 1083). -/
def v0_6 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Fa, .Jim, .Alif, .Ra],
    [.Lam, .Fa, .Ya],
    [.Seen, .Jim, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 22 ∧ verseTotal .Arabic v0_6 = 1083 := ⟨rfl, rfl⟩

/-- 83:8 (Pym 14, 437). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Seen, .Jim, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 437 := ⟨rfl, rfl⟩

/-- 83:9 (Pym 9, 809). -/
def v0_8 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ra, .Qaf, .Waw, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 9 ∧ verseTotal .Arabic v0_8 = 809 := ⟨rfl, rfl⟩

/-- 83:10 (Pym 16, 1694). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 16 ∧ verseTotal .Arabic v0_9 = 1694 := ⟨rfl, rfl⟩

/-- 83:11 (Pym 20, 1732). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Nun],
    [.Ba, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 20 ∧ verseTotal .Arabic v0_10 = 1732 := ⟨rfl, rfl⟩

/-- 83:12 (Pym 22, 1933). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Kaf, .Dhal, .Ba],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Lam],
    [.Mim, .Ain, .Ta, .Dal],
    [.Alif, .Tha, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 22 ∧ verseTotal .Arabic v0_11 = 1933 := ⟨rfl, rfl⟩

/-- 83:13 (Pym 33, 2660). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 33 ∧ verseTotal .Arabic v0_12 = 2660 := ⟨rfl, rfl⟩

/-- 83:14 (Pym 30, 894). -/
def v0_13 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Ba, .Lam],
    [.Ra, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 30 ∧ verseTotal .Arabic v0_13 = 894 := ⟨rfl, rfl⟩

/-- 83:15 (Pym 26, 1425). -/
def v0_14 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ain, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Mim, .Hha, .Jim, .Waw, .Ba, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 26 ∧ verseTotal .Arabic v0_14 = 1425 := ⟨rfl, rfl⟩

/-- 83:16 (Pym 17, 885). -/
def v0_15 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Sad, .Alif, .Lam, .Waw],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 17 ∧ verseTotal .Arabic v0_15 = 885 := ⟨rfl, rfl⟩

/-- 83:17 (Pym 25, 3823). -/
def v0_16 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 25 ∧ verseTotal .Arabic v0_16 = 3823 := ⟨rfl, rfl⟩

/-- 83:18 (Pym 24, 1250). -/
def v0_17 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Ba, .Ra, .Alif, .Ra],
    [.Lam, .Fa, .Ya],
    [.Ain, .Lam, .Ya, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 24 ∧ verseTotal .Arabic v0_17 = 1250 := ⟨rfl, rfl⟩

/-- 83:19 (Pym 15, 480). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Ain, .Lam, .Ya, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 15 ∧ verseTotal .Arabic v0_18 = 480 := ⟨rfl, rfl⟩

/-- 83:20 (Pym 9, 809). -/
def v0_19 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ra, .Qaf, .Waw, .Mim]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 9 ∧ verseTotal .Arabic v0_19 = 809 := ⟨rfl, rfl⟩

/-- 83:21 (Pym 13, 753). -/
def v0_20 : VerseOf .Arabic := [
    [.Ya, .Shin, .Ha, .Dal, .Ha],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 13 ∧ verseTotal .Arabic v0_20 = 753 := ⟨rfl, rfl⟩

/-- 83:22 (Pym 16, 776). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Ba, .Ra, .Alif, .Ra],
    [.Lam, .Fa, .Ya],
    [.Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 16 ∧ verseTotal .Arabic v0_21 = 776 := ⟨rfl, rfl⟩

/-- 83:23 (Pym 16, 1589). -/
def v0_22 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Alif, .Ya, .Kaf],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 16 ∧ verseTotal .Arabic v0_22 = 1589 := ⟨rfl, rfl⟩

/-- 83:24 (Pym 22, 2161). -/
def v0_23 : VerseOf .Arabic := [
    [.Ta, .Ain, .Ra, .Fa],
    [.Fa, .Ya],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Nun, .Dad, .Ra, .Ha],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 22 ∧ verseTotal .Arabic v0_23 = 2161 := ⟨rfl, rfl⟩

/-- 83:25 (Pym 16, 1720). -/
def v0_24 : VerseOf .Arabic := [
    [.Ya, .Seen, .Qaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ra, .Hha, .Ya, .Qaf],
    [.Mim, .Kha, .Ta, .Waw, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 16 ∧ verseTotal .Arabic v0_24 = 1720 := ⟨rfl, rfl⟩

/-- 83:26 (Pym 32, 3441). -/
def v0_25 : VerseOf .Arabic := [
    [.Kha, .Ta, .Alif, .Mim, .Ha],
    [.Mim, .Seen, .Kaf],
    [.Waw, .Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Lam, .Ya, .Ta, .Nun, .Alif, .Fa, .Seen],
    [.Alif, .Lam, .Mim, .Ta, .Nun, .Alif, .Fa, .Seen, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 32 ∧ verseTotal .Arabic v0_25 = 3441 := ⟨rfl, rfl⟩

/-- 83:27 (Pym 13, 712). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Mim, .Zay, .Alif, .Jim, .Ha],
    [.Mim, .Nun],
    [.Ta, .Seen, .Nun, .Ya, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 13 ∧ verseTotal .Arabic v0_26 = 712 := ⟨rfl, rfl⟩

/-- 83:28 (Pym 19, 1080). -/
def v0_27 : VerseOf .Arabic := [
    [.Ain, .Ya, .Nun, .Alif],
    [.Ya, .Shin, .Ra, .Ba],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 19 ∧ verseTotal .Arabic v0_27 = 1080 := ⟨rfl, rfl⟩

/-- 83:29 (Pym 36, 3044). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Jim, .Ra, .Mim, .Waw, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ya, .Dad, .Hha, .Kaf, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 36 ∧ verseTotal .Arabic v0_28 = 3044 := ⟨rfl, rfl⟩

/-- 83:30 (Pym 19, 2516). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Ra, .Waw, .Alif],
    [.Ba, .Ha, .Mim],
    [.Ya, .Ta, .Ghain, .Alif, .Mim, .Zay, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 19 ∧ verseTotal .Arabic v0_29 = 2516 := ⟨rfl, rfl⟩

/-- 83:31 (Pym 31, 1375). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha, .Mim],
    [.Alif, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Fa, .Kaf, .Ha, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 31 ∧ verseTotal .Arabic v0_30 = 1375 := ⟨rfl, rfl⟩

/-- 83:32 (Pym 27, 2109). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Waw, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Lam, .Dad, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 27 ∧ verseTotal .Arabic v0_31 = 2109 := ⟨rfl, rfl⟩

/-- 83:33 (Pym 20, 1549). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Alif, .Fa, .Zah, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 20 ∧ verseTotal .Arabic v0_32 = 1549 := ⟨rfl, rfl⟩

/-- 83:34 (Pym 30, 2372). -/
def v0_33 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Ya, .Dad, .Hha, .Kaf, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 30 ∧ verseTotal .Arabic v0_33 = 2372 := ⟨rfl, rfl⟩

/-- 83:35 (Pym 16, 1589). -/
def v0_34 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Alif, .Ya, .Kaf],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 16 ∧ verseTotal .Arabic v0_34 = 1589 := ⟨rfl, rfl⟩

/-- 83:36 (Pym 24, 1240). -/
def v0_35 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Tha, .Waw, .Ba],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 24 ∧ verseTotal .Arabic v0_35 = 1240 := ⟨rfl, rfl⟩
