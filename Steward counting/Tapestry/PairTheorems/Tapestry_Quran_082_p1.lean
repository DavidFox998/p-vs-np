/-!
# The Tapestry — Quran 082, part 1 of 1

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


/-- 82:1 (Pym 34, 2361). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Nun, .Fa, .Tta, .Ra, .Ta]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 34 ∧ verseTotal .Arabic v0_0 = 2361 := ⟨rfl, rfl⟩

/-- 82:2 (Pym 17, 2339). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Kaf, .Waw, .Alif, .Kaf, .Ba],
    [.Alif, .Nun, .Ta, .Tha, .Ra, .Ta]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 17 ∧ verseTotal .Arabic v0_1 = 2339 := ⟨rfl, rfl⟩

/-- 82:3 (Pym 14, 1633). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Ba, .Hha, .Alif, .Ra],
    [.Fa, .Jim, .Ra, .Ta]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 14 ∧ verseTotal .Arabic v0_2 = 1633 := ⟨rfl, rfl⟩

/-- 82:4 (Pym 15, 2219). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ba, .Waw, .Ra],
    [.Ba, .Ain, .Tha, .Ra, .Ta]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 15 ∧ verseTotal .Arabic v0_3 = 2219 := ⟨rfl, rfl⟩

/-- 82:5 (Pym 18, 2522). -/
def v0_4 : VerseOf .Arabic := [
    [.Ain, .Lam, .Mim, .Ta],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Waw, .Alif, .Kha, .Ra, .Ta]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 18 ∧ verseTotal .Arabic v0_4 = 2522 := ⟨rfl, rfl⟩

/-- 82:6 (Pym 28, 2007). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Alif],
    [.Ghain, .Ra, .Kaf],
    [.Ba, .Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 28 ∧ verseTotal .Arabic v0_5 = 2007 := ⟨rfl, rfl⟩

/-- 82:7 (Pym 18, 1862). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf],
    [.Fa, .Seen, .Waw, .Alif, .Kaf],
    [.Fa, .Ain, .Dal, .Lam, .Kaf]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 18 ∧ verseTotal .Arabic v0_6 = 1862 := ⟨rfl, rfl⟩

/-- 82:8 (Pym 17, 987). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Alif, .Ya],
    [.Sad, .Waw, .Ra, .Ha],
    [.Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Ra, .Kaf, .Ba, .Kaf]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 17 ∧ verseTotal .Arabic v0_7 = 987 := ⟨rfl, rfl⟩

/-- 82:9 (Pym 17, 1358). -/
def v0_8 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Ba, .Lam],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 17 ∧ verseTotal .Arabic v0_8 = 1358 := ⟨rfl, rfl⟩

/-- 82:10 (Pym 15, 1306). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Hha, .Alif, .Fa, .Zah, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 15 ∧ verseTotal .Arabic v0_9 = 1306 := ⟨rfl, rfl⟩

/-- 82:11 (Pym 11, 745). -/
def v0_10 : VerseOf .Arabic := [
    [.Kaf, .Ra, .Alif, .Mim, .Alif],
    [.Kaf, .Alif, .Ta, .Ba, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 11 ∧ verseTotal .Arabic v0_10 = 745 := ⟨rfl, rfl⟩

/-- 82:12 (Pym 14, 883). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 14 ∧ verseTotal .Arabic v0_11 = 883 := ⟨rfl, rfl⟩

/-- 82:13 (Pym 16, 776). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Ba, .Ra, .Alif, .Ra],
    [.Lam, .Fa, .Ya],
    [.Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 16 ∧ verseTotal .Arabic v0_12 = 776 := ⟨rfl, rfl⟩

/-- 82:14 (Pym 16, 553). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Fa, .Jim, .Alif, .Ra],
    [.Lam, .Fa, .Ya],
    [.Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 16 ∧ verseTotal .Arabic v0_13 = 553 := ⟨rfl, rfl⟩

/-- 82:15 (Pym 15, 343). -/
def v0_14 : VerseOf .Arabic := [
    [.Ya, .Sad, .Lam, .Waw, .Nun, .Ha, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 15 ∧ verseTotal .Arabic v0_14 = 343 := ⟨rfl, rfl⟩

/-- 82:16 (Pym 16, 1293). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ain, .Nun, .Ha, .Alif],
    [.Ba, .Ghain, .Alif, .Ya, .Ba, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 16 ∧ verseTotal .Arabic v0_15 = 1293 := ⟨rfl, rfl⟩

/-- 82:17 (Pym 18, 465). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 18 ∧ verseTotal .Arabic v0_16 = 465 := ⟨rfl, rfl⟩

/-- 82:18 (Pym 19, 999). -/
def v0_17 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 19 ∧ verseTotal .Arabic v0_17 = 999 := ⟨rfl, rfl⟩

/-- 82:19 (Pym 34, 2417). -/
def v0_18 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ta, .Mim, .Lam, .Kaf],
    [.Nun, .Fa, .Seen],
    [.Lam, .Nun, .Fa, .Seen],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Mim, .Ra],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Ha]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 34 ∧ verseTotal .Arabic v0_18 = 2417 := ⟨rfl, rfl⟩
