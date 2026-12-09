/-!
# The Tapestry — Quran 032, part 1 of 1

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


/-- 32:1 (Pym 22, 857). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 857 := ⟨rfl, rfl⟩

/-- 32:2 (Pym 31, 1813). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 31 ∧ verseTotal .Arabic v0_1 = 1813 := ⟨rfl, rfl⟩

/-- 32:3 (Pym 66, 5381). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Ha],
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ta, .Nun, .Dhal, .Ra],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 66 ∧ verseTotal .Arabic v0_2 = 5381 := ⟨rfl, rfl⟩

/-- 32:4 (Pym 92, 8411). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ta, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Waw, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Shin, .Fa, .Ya, .Ain],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 92 ∧ verseTotal .Arabic v0_3 = 8411 := ⟨rfl, rfl⟩

/-- 32:5 (Pym 63, 4057). -/
def v0_4 : VerseOf .Arabic := [
    [.Ya, .Dal, .Ba, .Ra],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ra, .Jim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Qaf, .Dal, .Alif, .Ra, .Ha],
    [.Alif, .Lam, .Fa],
    [.Seen, .Nun, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 63 ∧ verseTotal .Arabic v0_4 = 4057 := ⟨rfl, rfl⟩

/-- 32:6 (Pym 32, 2700). -/
def v0_5 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 32 ∧ verseTotal .Arabic v0_5 = 2700 := ⟨rfl, rfl⟩

/-- 32:7 (Pym 36, 3051). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Kha, .Lam, .Qaf, .Ha],
    [.Waw, .Ba, .Dal, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 36 ∧ verseTotal .Arabic v0_6 = 3051 := ⟨rfl, rfl⟩

/-- 32:8 (Pym 25, 1241). -/
def v0_7 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam],
    [.Nun, .Seen, .Lam, .Ha],
    [.Mim, .Nun],
    [.Seen, .Lam, .Alif, .Lam, .Ha],
    [.Mim, .Nun],
    [.Mim, .Alif, .Alif],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 25 ∧ verseTotal .Arabic v0_7 = 1241 := ⟨rfl, rfl⟩

/-- 32:9 (Pym 60, 3808). -/
def v0_8 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Seen, .Waw, .Alif, .Ha],
    [.Waw, .Nun, .Fa, .Kha],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Waw, .Hha, .Ha],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Fa, .Ya, .Dal, .Ha],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 60 ∧ verseTotal .Arabic v0_8 = 3808 := ⟨rfl, rfl⟩

/-- 32:10 (Pym 55, 4619). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Alif, .Dhal, .Alif],
    [.Dad, .Lam, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Fa, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Jim, .Dal, .Ya, .Dal],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Ba, .Lam, .Qaf, .Alif, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 55 ∧ verseTotal .Arabic v0_9 = 4619 := ⟨rfl, rfl⟩

/-- 32:11 (Pym 42, 3685). -/
def v0_10 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Ta, .Waw, .Fa, .Alif, .Kaf, .Mim],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Waw, .Kaf, .Lam],
    [.Ba, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 42 ∧ verseTotal .Arabic v0_10 = 3685 := ⟨rfl, rfl⟩

/-- 32:12 (Pym 75, 4396). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ta, .Ra, .Ya],
    [.Alif, .Dhal],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun],
    [.Nun, .Alif, .Kaf, .Seen, .Waw],
    [.Ra, .Alif, .Waw, .Seen, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ba, .Sad, .Ra, .Nun, .Alif],
    [.Waw, .Seen, .Mim, .Ain, .Nun, .Alif],
    [.Fa, .Alif, .Ra, .Jim, .Ain, .Nun, .Alif],
    [.Nun, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 75 ∧ verseTotal .Arabic v0_11 = 4396 := ⟨rfl, rfl⟩

/-- 32:13 (Pym 66, 2383). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Ya, .Nun, .Alif],
    [.Lam, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ha, .Dal, .Alif, .Ha, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Hha, .Qaf],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Mim, .Nun, .Ya],
    [.Lam, .Alif, .Mim, .Lam, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 66 ∧ verseTotal .Arabic v0_12 = 2383 := ⟨rfl, rfl⟩

/-- 32:14 (Pym 64, 6139). -/
def v0_13 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Nun, .Seen, .Ya, .Ta, .Mim],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Ya, .Waw, .Mim, .Kaf, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Seen, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Kha, .Lam, .Dal],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 64 ∧ verseTotal .Arabic v0_13 = 6139 := ⟨rfl, rfl⟩

/-- 32:15 (Pym 66, 5180). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Kha, .Ra, .Waw, .Alif],
    [.Seen, .Jim, .Dal, .Alif],
    [.Waw, .Seen, .Ba, .Hha, .Waw, .Alif],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 66 ∧ verseTotal .Arabic v0_14 = 5180 := ⟨rfl, rfl⟩

/-- 32:16 (Pym 56, 4051). -/
def v0_15 : VerseOf .Arabic := [
    [.Ta, .Ta, .Jim, .Alif, .Fa, .Ya],
    [.Jim, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Dad, .Alif, .Jim, .Ain],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Kha, .Waw, .Fa, .Alif],
    [.Waw, .Tta, .Mim, .Ain, .Alif],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 56 ∧ verseTotal .Arabic v0_15 = 4051 := ⟨rfl, rfl⟩

/-- 32:17 (Pym 46, 2513). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Alif, .Kha, .Fa, .Ya],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ha],
    [.Alif, .Ain, .Ya, .Nun],
    [.Jim, .Zay, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 46 ∧ verseTotal .Arabic v0_16 = 2513 := ⟨rfl, rfl⟩

/-- 32:18 (Pym 31, 1365). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Waw, .Mim, .Nun, .Alif],
    [.Kaf, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Alif, .Seen, .Qaf, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 31 ∧ verseTotal .Arabic v0_17 = 1365 := ⟨rfl, rfl⟩

/-- 32:19 (Pym 59, 2757). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Mim, .Alif, .Waw, .Ya],
    [.Nun, .Zay, .Lam, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 59 ∧ verseTotal .Arabic v0_18 = 2757 := ⟨rfl, rfl⟩

/-- 32:20 (Pym 95, 7525). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Seen, .Qaf, .Waw, .Alif],
    [.Fa, .Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Alif, .Ra, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Ain, .Ya, .Dal, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 95 ∧ verseTotal .Arabic v0_19 = 7525 := ⟨rfl, rfl⟩

/-- 32:21 (Pym 49, 3613). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun, .Dhal, .Ya, .Qaf, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Dal, .Nun, .Ya],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kaf, .Ba, .Ra],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 49 ∧ verseTotal .Arabic v0_20 = 3613 := ⟨rfl, rfl⟩

/-- 32:22 (Pym 51, 5677). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha],
    [.Tha, .Mim],
    [.Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Mim, .Nun, .Ta, .Qaf, .Mim, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 51 ∧ verseTotal .Arabic v0_21 = 5677 := ⟨rfl, rfl⟩

/-- 32:23 (Pym 59, 2922). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Fa, .Ya],
    [.Mim, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Lam, .Qaf, .Alif, .Ya, .Ha],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Ha, .Dal, .Ya],
    [.Lam, .Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 59 ∧ verseTotal .Arabic v0_22 = 2922 := ⟨rfl, rfl⟩

/-- 32:24 (Pym 52, 1861). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Ha],
    [.Ya, .Ha, .Dal, .Waw, .Nun],
    [.Ba, .Alif, .Mim, .Ra, .Nun, .Alif],
    [.Lam, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 52 ∧ verseTotal .Arabic v0_23 = 1861 := ⟨rfl, rfl⟩

/-- 32:25 (Pym 45, 2324). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Ya, .Fa, .Sad, .Lam],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 45 ∧ verseTotal .Arabic v0_24 = 2324 := ⟨rfl, rfl⟩

/-- 32:26 (Pym 69, 3475). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ha, .Dal],
    [.Lam, .Ha, .Mim],
    [.Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Ya, .Mim, .Shin, .Waw, .Nun],
    [.Fa, .Ya],
    [.Mim, .Seen, .Alif, .Kaf, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 69 ∧ verseTotal .Arabic v0_25 = 3475 := ⟨rfl, rfl⟩

/-- 32:27 (Pym 75, 4632). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Seen, .Waw, .Qaf],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Jim, .Ra, .Zay],
    [.Fa, .Nun, .Kha, .Ra, .Jim],
    [.Ba, .Ha],
    [.Zay, .Ra, .Ain, .Alif],
    [.Ta, .Alif, .Kaf, .Lam],
    [.Mim, .Nun, .Ha],
    [.Alif, .Nun, .Ain, .Alif, .Mim, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 75 ∧ verseTotal .Arabic v0_26 = 4632 := ⟨rfl, rfl⟩

/-- 32:28 (Pym 30, 2699). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Fa, .Ta, .Hha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 30 ∧ verseTotal .Arabic v0_27 = 2699 := ⟨rfl, rfl⟩

/-- 32:29 (Pym 44, 3489). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Ta, .Hha],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 44 ∧ verseTotal .Arabic v0_28 = 3489 := ⟨rfl, rfl⟩

/-- 32:30 (Pym 26, 4615). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Zah, .Ra],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Nun, .Ta, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 26 ∧ verseTotal .Arabic v0_29 = 4615 := ⟨rfl, rfl⟩
