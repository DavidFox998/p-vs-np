/-!
# The Tapestry — Quran 084, part 1 of 1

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


/-- 84:1 (Pym 33, 2472). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Nun, .Shin, .Qaf, .Ta]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 33 ∧ verseTotal .Arabic v0_0 = 2472 := ⟨rfl, rfl⟩

/-- 84:2 (Pym 14, 1909). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Nun, .Ta],
    [.Lam, .Ra, .Ba, .Ha, .Alif],
    [.Waw, .Hha, .Qaf, .Ta]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 14 ∧ verseTotal .Arabic v0_1 = 1909 := ⟨rfl, rfl⟩

/-- 84:3 (Pym 12, 2184). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Dal, .Ta]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 12 ∧ verseTotal .Arabic v0_2 = 2184 := ⟨rfl, rfl⟩

/-- 84:4 (Pym 16, 2110). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Ta],
    [.Mim, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ta, .Kha, .Lam, .Ta]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 16 ∧ verseTotal .Arabic v0_3 = 2110 := ⟨rfl, rfl⟩

/-- 84:5 (Pym 14, 1909). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Nun, .Ta],
    [.Lam, .Ra, .Ba, .Ha, .Alif],
    [.Waw, .Hha, .Qaf, .Ta]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 14 ∧ verseTotal .Arabic v0_4 = 1909 := ⟨rfl, rfl⟩

/-- 84:6 (Pym 37, 887). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Nun, .Kaf],
    [.Kaf, .Alif, .Dal, .Hha],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Kaf, .Dal, .Hha, .Alif],
    [.Fa, .Mim, .Lam, .Alif, .Qaf, .Ya, .Ha]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 37 ∧ verseTotal .Arabic v0_5 = 887 := ⟨rfl, rfl⟩

/-- 84:7 (Pym 21, 1174). -/
def v0_6 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Waw, .Ta, .Ya],
    [.Kaf, .Ta, .Alif, .Ba, .Ha],
    [.Ba, .Ya, .Mim, .Ya, .Nun, .Ha]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 21 ∧ verseTotal .Arabic v0_6 = 1174 := ⟨rfl, rfl⟩

/-- 84:8 (Pym 19, 660). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Hha, .Alif, .Seen, .Ba],
    [.Hha, .Seen, .Alif, .Ba, .Alif],
    [.Ya, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 19 ∧ verseTotal .Arabic v0_7 = 660 := ⟨rfl, rfl⟩

/-- 84:9 (Pym 19, 787). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Ya, .Nun, .Qaf, .Lam, .Ba],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha],
    [.Mim, .Seen, .Ra, .Waw, .Ra, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 19 ∧ verseTotal .Arabic v0_8 = 787 := ⟨rfl, rfl⟩

/-- 84:10 (Pym 23, 2301). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Waw, .Ta, .Ya],
    [.Kaf, .Ta, .Alif, .Ba, .Ha],
    [.Waw, .Ra, .Alif, .Alif],
    [.Zah, .Ha, .Ra, .Ha]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 23 ∧ verseTotal .Arabic v0_9 = 2301 := ⟨rfl, rfl⟩

/-- 84:11 (Pym 13, 1025). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Dal, .Ain, .Waw],
    [.Tha, .Ba, .Waw, .Ra, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 13 ∧ verseTotal .Arabic v0_10 = 1025 := ⟨rfl, rfl⟩

/-- 84:12 (Pym 10, 487). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Ya, .Sad, .Lam, .Ya],
    [.Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 10 ∧ verseTotal .Arabic v0_11 = 487 := ⟨rfl, rfl⟩

/-- 84:13 (Pym 18, 765). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ha, .Lam, .Ha],
    [.Mim, .Seen, .Ra, .Waw, .Ra, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 18 ∧ verseTotal .Arabic v0_12 = 765 := ⟨rfl, rfl⟩

/-- 84:14 (Pym 13, 1361). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Zah, .Nun],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Hha, .Waw, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 13 ∧ verseTotal .Arabic v0_13 = 1361 := ⟨rfl, rfl⟩

/-- 84:15 (Pym 18, 681). -/
def v0_14 : VerseOf .Arabic := [
    [.Ba, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ha],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 18 ∧ verseTotal .Arabic v0_14 = 681 := ⟨rfl, rfl⟩

/-- 84:16 (Pym 13, 825). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Alif, .Lam, .Shin, .Fa, .Qaf]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 13 ∧ verseTotal .Arabic v0_15 = 825 := ⟨rfl, rfl⟩

/-- 84:17 (Pym 12, 320). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Mim, .Alif],
    [.Waw, .Seen, .Qaf]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 12 ∧ verseTotal .Arabic v0_16 = 320 := ⟨rfl, rfl⟩

/-- 84:18 (Pym 13, 1640). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ta, .Seen, .Qaf]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 13 ∧ verseTotal .Arabic v0_17 = 1640 := ⟨rfl, rfl⟩

/-- 84:19 (Pym 15, 1045). -/
def v0_18 : VerseOf .Arabic := [
    [.Lam, .Ta, .Ra, .Kaf, .Ba, .Nun],
    [.Tta, .Ba, .Qaf, .Alif],
    [.Ain, .Nun],
    [.Tta, .Ba, .Qaf]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 15 ∧ verseTotal .Arabic v0_18 = 1045 := ⟨rfl, rfl⟩

/-- 84:20 (Pym 14, 389). -/
def v0_19 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 14 ∧ verseTotal .Arabic v0_19 = 389 := ⟨rfl, rfl⟩

/-- 84:21 (Pym 26, 1719). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ra, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Seen, .Jim, .Dal, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 26 ∧ verseTotal .Arabic v0_20 = 1719 := ⟨rfl, rfl⟩

/-- 84:22 (Pym 18, 1918). -/
def v0_21 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 18 ∧ verseTotal .Arabic v0_21 = 1918 := ⟨rfl, rfl⟩

/-- 84:23 (Pym 17, 398). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Waw, .Ain, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 17 ∧ verseTotal .Arabic v0_22 = 398 := ⟨rfl, rfl⟩

/-- 84:24 (Pym 15, 1483). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Ba, .Shin, .Ra, .Ha, .Mim],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 15 ∧ verseTotal .Arabic v0_23 = 1483 := ⟨rfl, rfl⟩

/-- 84:25 (Pym 41, 3310). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 41 ∧ verseTotal .Arabic v0_24 = 3310 := ⟨rfl, rfl⟩
