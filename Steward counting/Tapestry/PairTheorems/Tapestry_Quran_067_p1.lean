/-!
# The Tapestry — Quran 067, part 1 of 1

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


/-- 67:1 (Pym 52, 3094). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Dal, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 52 ∧ verseTotal .Arabic v0_0 = 3094 := ⟨rfl, rfl⟩

/-- 67:2 (Pym 53, 3937). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Lam, .Ya, .Ba, .Lam, .Waw, .Kaf, .Mim],
    [.Alif, .Ya, .Kaf, .Mim],
    [.Alif, .Hha, .Seen, .Nun],
    [.Ain, .Mim, .Lam, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 53 ∧ verseTotal .Arabic v0_1 = 3937 := ⟨rfl, rfl⟩

/-- 67:3 (Pym 65, 6708). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Seen, .Ba, .Ain],
    [.Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Tta, .Ba, .Alif, .Qaf, .Alif],
    [.Mim, .Alif],
    [.Ta, .Ra, .Ya],
    [.Fa, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Mim, .Nun],
    [.Ta, .Fa, .Alif, .Waw, .Ta],
    [.Fa, .Alif, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Ba, .Sad, .Ra],
    [.Ha, .Lam],
    [.Ta, .Ra, .Ya],
    [.Mim, .Nun],
    [.Fa, .Tta, .Waw, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 65 ∧ verseTotal .Arabic v0_2 = 6708 := ⟨rfl, rfl⟩

/-- 67:4 (Pym 42, 3360). -/
def v0_3 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Ba, .Sad, .Ra],
    [.Kaf, .Ra, .Ta, .Ya, .Nun],
    [.Ya, .Nun, .Qaf, .Lam, .Ba],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Ba, .Sad, .Ra],
    [.Kha, .Alif, .Seen, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Hha, .Seen, .Ya, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 42 ∧ verseTotal .Arabic v0_3 = 3360 := ⟨rfl, rfl⟩

/-- 67:5 (Pym 68, 3197). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Zay, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ba, .Mim, .Sad, .Alif, .Ba, .Ya, .Hha],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Ra, .Jim, .Waw, .Mim, .Alif],
    [.Lam, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 68 ∧ verseTotal .Arabic v0_4 = 3197 := ⟨rfl, rfl⟩

/-- 67:6 (Pym 34, 2702). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 34 ∧ verseTotal .Arabic v0_5 = 2702 := ⟨rfl, rfl⟩

/-- 67:7 (Pym 32, 2272). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Mim, .Ain, .Waw, .Alif],
    [.Lam, .Ha, .Alif],
    [.Shin, .Ha, .Ya, .Qaf, .Alif],
    [.Waw, .Ha, .Ya],
    [.Ta, .Fa, .Waw, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 32 ∧ verseTotal .Arabic v0_6 = 2272 := ⟨rfl, rfl⟩

/-- 67:8 (Pym 53, 6031). -/
def v0_7 : VerseOf .Arabic := [
    [.Ta, .Kaf, .Alif, .Dal],
    [.Ta, .Mim, .Ya, .Zay],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Ya, .Zah],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Waw, .Jim],
    [.Seen, .Alif, .Lam, .Ha, .Mim],
    [.Kha, .Zay, .Nun, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Mim],
    [.Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Nun, .Dhal, .Ya, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 53 ∧ verseTotal .Arabic v0_7 = 6031 := ⟨rfl, rfl⟩

/-- 67:9 (Pym 63, 4692). -/
def v0_8 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Nun, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Fa, .Kaf, .Dhal, .Ba, .Nun, .Alif],
    [.Waw, .Qaf, .Lam, .Nun, .Alif],
    [.Mim, .Alif],
    [.Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 63 ∧ verseTotal .Arabic v0_8 = 4692 := ⟨rfl, rfl⟩

/-- 67:10 (Pym 39, 1403). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Seen, .Mim, .Ain],
    [.Alif, .Waw],
    [.Nun, .Ain, .Qaf, .Lam],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 39 ∧ verseTotal .Arabic v0_9 = 1403 := ⟨rfl, rfl⟩

/-- 67:11 (Pym 31, 2389). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ain, .Ta, .Ra, .Fa, .Waw, .Alif],
    [.Ba, .Dhal, .Nun, .Ba, .Ha, .Mim],
    [.Fa, .Seen, .Hha, .Qaf, .Alif],
    [.Lam, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 31 ∧ verseTotal .Arabic v0_10 = 2389 := ⟨rfl, rfl⟩

/-- 67:12 (Pym 38, 4942). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Shin, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Alif, .Jim, .Ra],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 38 ∧ verseTotal .Arabic v0_11 = 4942 := ⟨rfl, rfl⟩

/-- 67:13 (Pym 38, 2340). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ra, .Waw, .Alif],
    [.Qaf, .Waw, .Lam, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Alif, .Jim, .Ha, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 38 ∧ verseTotal .Arabic v0_12 = 2340 := ⟨rfl, rfl⟩

/-- 67:14 (Pym 27, 2022). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Lam, .Tta, .Ya, .Fa],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 27 ∧ verseTotal .Arabic v0_13 = 2022 := ⟨rfl, rfl⟩

/-- 67:15 (Pym 59, 4485). -/
def v0_14 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Dhal, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Alif, .Mim, .Shin, .Waw, .Alif],
    [.Fa, .Ya],
    [.Mim, .Nun, .Alif, .Kaf, .Ba, .Ha, .Alif],
    [.Waw, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ra, .Zay, .Qaf, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Nun, .Shin, .Waw, .Ra]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 59 ∧ verseTotal .Arabic v0_14 = 4485 := ⟨rfl, rfl⟩

/-- 67:16 (Pym 40, 4183). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Alif, .Mim, .Nun, .Ta, .Mim],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kha, .Seen, .Fa],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Ta, .Mim, .Waw, .Ra]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 40 ∧ verseTotal .Arabic v0_15 = 4183 := ⟨rfl, rfl⟩

/-- 67:17 (Pym 48, 3314). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ra, .Seen, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Hha, .Alif, .Sad, .Ba, .Alif],
    [.Fa, .Seen, .Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Kaf, .Ya, .Fa],
    [.Nun, .Dhal, .Ya, .Ra]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 48 ∧ verseTotal .Arabic v0_16 = 3314 := ⟨rfl, rfl⟩

/-- 67:18 (Pym 30, 2461). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Nun, .Kaf, .Ya, .Ra]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 30 ∧ verseTotal .Arabic v0_17 = 2461 := ⟨rfl, rfl⟩

/-- 67:19 (Pym 62, 3664). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Sad, .Alif, .Fa, .Alif, .Ta],
    [.Waw, .Ya, .Qaf, .Ba, .Dad, .Nun],
    [.Mim, .Alif],
    [.Ya, .Mim, .Seen, .Kaf, .Ha, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Nun, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 62 ∧ verseTotal .Arabic v0_18 = 3664 := ⟨rfl, rfl⟩

/-- 67:20 (Pym 54, 4552). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ha, .Waw],
    [.Jim, .Nun, .Dal],
    [.Lam, .Kaf, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Ghain, .Ra, .Waw, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 54 ∧ verseTotal .Arabic v0_19 = 4552 := ⟨rfl, rfl⟩

/-- 67:21 (Pym 42, 3379). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Mim, .Seen, .Kaf],
    [.Ra, .Zay, .Qaf, .Ha],
    [.Ba, .Lam],
    [.Lam, .Jim, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ain, .Ta, .Waw],
    [.Waw, .Nun, .Fa, .Waw, .Ra]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 42 ∧ verseTotal .Arabic v0_20 = 3379 := ⟨rfl, rfl⟩

/-- 67:22 (Pym 47, 2331). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Ya, .Mim, .Shin, .Ya],
    [.Mim, .Kaf, .Ba, .Alif],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Ha, .Ha],
    [.Alif, .Ha, .Dal, .Ya],
    [.Alif, .Mim, .Nun],
    [.Ya, .Mim, .Shin, .Ya],
    [.Seen, .Waw, .Ya, .Alif],
    [.Ain, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 47 ∧ verseTotal .Arabic v0_21 = 2331 := ⟨rfl, rfl⟩

/-- 67:23 (Pym 55, 3350). -/
def v0_22 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Shin, .Alif, .Kaf, .Mim],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Fa, .Ya, .Dal, .Ha],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 55 ∧ verseTotal .Arabic v0_22 = 3350 := ⟨rfl, rfl⟩

/-- 67:24 (Pym 31, 3981). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Dhal, .Ra, .Alif, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 31 ∧ verseTotal .Arabic v0_23 = 3981 := ⟨rfl, rfl⟩

/-- 67:25 (Pym 30, 2291). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 30 ∧ verseTotal .Arabic v0_24 = 2291 := ⟨rfl, rfl⟩

/-- 67:26 (Pym 34, 1795). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 34 ∧ verseTotal .Arabic v0_25 = 1795 := ⟨rfl, rfl⟩

/-- 67:27 (Pym 52, 4723). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Ha],
    [.Zay, .Lam, .Fa, .Ha],
    [.Seen, .Ya, .Ya, .Ta],
    [.Waw, .Jim, .Waw, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Dal, .Ain, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 52 ∧ verseTotal .Arabic v0_26 = 4723 := ⟨rfl, rfl⟩

/-- 67:28 (Pym 58, 3266). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Ya],
    [.Alif, .Waw],
    [.Ra, .Hha, .Mim, .Nun, .Alif],
    [.Fa, .Mim, .Nun],
    [.Ya, .Jim, .Ya, .Ra],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 58 ∧ verseTotal .Arabic v0_27 = 3266 := ⟨rfl, rfl⟩

/-- 67:29 (Pym 49, 3087). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Waw, .Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Nun, .Alif],
    [.Fa, .Seen, .Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ha, .Waw],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 49 ∧ verseTotal .Arabic v0_28 = 3087 := ⟨rfl, rfl⟩

/-- 67:30 (Pym 40, 3113). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Alif, .Sad, .Ba, .Hha],
    [.Mim, .Alif, .Waw, .Kaf, .Mim],
    [.Ghain, .Waw, .Ra, .Alif],
    [.Fa, .Mim, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif, .Alif],
    [.Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 40 ∧ verseTotal .Arabic v0_29 = 3113 := ⟨rfl, rfl⟩
