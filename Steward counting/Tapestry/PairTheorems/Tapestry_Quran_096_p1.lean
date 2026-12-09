/-!
# The Tapestry — Quran 096, part 1 of 1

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


/-- 96:1 (Pym 37, 2884). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Qaf, .Ra, .Alif],
    [.Ba, .Alif, .Seen, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 37 ∧ verseTotal .Arabic v0_0 = 2884 := ⟨rfl, rfl⟩

/-- 96:2 (Pym 15, 1213). -/
def v0_1 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ain, .Lam, .Qaf]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 15 ∧ verseTotal .Arabic v0_1 = 1213 := ⟨rfl, rfl⟩

/-- 96:3 (Pym 14, 822). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Qaf, .Ra, .Alif],
    [.Waw, .Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Alif, .Kaf, .Ra, .Mim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 14 ∧ verseTotal .Arabic v0_2 = 822 := ⟨rfl, rfl⟩

/-- 96:4 (Pym 13, 1084). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Qaf, .Lam, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 13 ∧ verseTotal .Arabic v0_3 = 1084 := ⟨rfl, rfl⟩

/-- 96:5 (Pym 18, 594). -/
def v0_4 : VerseOf .Arabic := [
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Ain, .Lam, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 18 ∧ verseTotal .Arabic v0_4 = 594 := ⟨rfl, rfl⟩

/-- 96:6 (Pym 17, 1354). -/
def v0_5 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Lam, .Ya, .Tta, .Ghain, .Ya]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 17 ∧ verseTotal .Arabic v0_5 = 1354 := ⟨rfl, rfl⟩

/-- 96:7 (Pym 11, 1778). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Alif, .Ha],
    [.Alif, .Seen, .Ta, .Ghain, .Nun, .Ya]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 11 ∧ verseTotal .Arabic v0_6 = 1778 := ⟨rfl, rfl⟩

/-- 96:8 (Pym 14, 628). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ra, .Jim, .Ain, .Ya]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 628 := ⟨rfl, rfl⟩

/-- 96:9 (Pym 13, 1428). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Ra, .Alif, .Ya, .Ta],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Nun, .Ha, .Ya]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 13 ∧ verseTotal .Arabic v0_8 = 1428 := ⟨rfl, rfl⟩

/-- 96:10 (Pym 10, 909). -/
def v0_9 : VerseOf .Arabic := [
    [.Ain, .Ba, .Dal, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Sad, .Lam, .Ya]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 10 ∧ verseTotal .Arabic v0_9 = 909 := ⟨rfl, rfl⟩

/-- 96:11 (Pym 18, 894). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Ra, .Alif, .Ya, .Ta],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 18 ∧ verseTotal .Arabic v0_10 = 894 := ⟨rfl, rfl⟩

/-- 96:12 (Pym 12, 797). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Alif, .Mim, .Ra],
    [.Ba, .Alif, .Lam, .Ta, .Qaf, .Waw, .Ya]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 12 ∧ verseTotal .Arabic v0_11 = 797 := ⟨rfl, rfl⟩

/-- 96:13 (Pym 15, 1837). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Ra, .Alif, .Ya, .Ta],
    [.Alif, .Nun],
    [.Kaf, .Dhal, .Ba],
    [.Waw, .Ta, .Waw, .Lam, .Ya]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 15 ∧ verseTotal .Arabic v0_12 = 1837 := ⟨rfl, rfl⟩

/-- 96:14 (Pym 17, 560). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Ya]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 17 ∧ verseTotal .Arabic v0_13 = 560 := ⟨rfl, rfl⟩

/-- 96:15 (Pym 26, 1156). -/
def v0_14 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Nun, .Ta, .Ha],
    [.Lam, .Nun, .Seen, .Fa, .Ain, .Alif],
    [.Ba, .Alif, .Lam, .Nun, .Alif, .Sad, .Ya, .Ha]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 26 ∧ verseTotal .Arabic v0_14 = 1156 := ⟨rfl, rfl⟩

/-- 96:16 (Pym 15, 1509). -/
def v0_15 : VerseOf .Arabic := [
    [.Nun, .Alif, .Sad, .Ya, .Ha],
    [.Kaf, .Alif, .Dhal, .Ba, .Ha],
    [.Kha, .Alif, .Tta, .Ya, .Ha]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 15 ∧ verseTotal .Arabic v0_15 = 1509 := ⟨rfl, rfl⟩

/-- 96:17 (Pym 10, 264). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ya, .Dal, .Ain],
    [.Nun, .Alif, .Dal, .Ya, .Ha]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 10 ∧ verseTotal .Arabic v0_16 = 264 := ⟨rfl, rfl⟩

/-- 96:18 (Pym 12, 290). -/
def v0_17 : VerseOf .Arabic := [
    [.Seen, .Nun, .Dal, .Ain],
    [.Alif, .Lam, .Zay, .Ba, .Alif, .Nun, .Ya, .Ha]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 12 ∧ verseTotal .Arabic v0_17 = 290 := ⟨rfl, rfl⟩

/-- 96:19 (Pym 20, 1349). -/
def v0_18 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Lam, .Alif],
    [.Ta, .Tta, .Ain, .Ha],
    [.Waw, .Alif, .Seen, .Jim, .Dal],
    [.Waw, .Alif, .Qaf, .Ta, .Ra, .Ba]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 20 ∧ verseTotal .Arabic v0_18 = 1349 := ⟨rfl, rfl⟩
