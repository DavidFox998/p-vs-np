/-!
# The Tapestry — Quran 038, part 1 of 1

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


/-- 38:1 (Pym 34, 2925). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Sad],
    [.Waw, .Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 34 ∧ verseTotal .Arabic v0_0 = 2925 := ⟨rfl, rfl⟩

/-- 38:2 (Pym 22, 1809). -/
def v0_1 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ain, .Zay, .Ha],
    [.Waw, .Shin, .Qaf, .Alif, .Qaf]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 22 ∧ verseTotal .Arabic v0_1 = 1809 := ⟨rfl, rfl⟩

/-- 38:3 (Pym 37, 1702). -/
def v0_2 : VerseOf .Arabic := [
    [.Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Nun],
    [.Fa, .Nun, .Alif, .Dal, .Waw, .Alif],
    [.Waw, .Lam, .Alif, .Ta],
    [.Hha, .Ya, .Nun],
    [.Mim, .Nun, .Alif, .Sad]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 37 ∧ verseTotal .Arabic v0_2 = 1702 := ⟨rfl, rfl⟩

/-- 38:4 (Pym 44, 3537). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Ain, .Jim, .Ba, .Waw, .Alif],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Nun, .Dhal, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Seen, .Alif, .Hha, .Ra],
    [.Kaf, .Dhal, .Alif, .Ba]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 44 ∧ verseTotal .Arabic v0_3 = 3537 := ⟨rfl, rfl⟩

/-- 38:5 (Pym 32, 1407). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Alif, .Lam, .Ha, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Hha, .Dal, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Shin, .Ya, .Alif],
    [.Ain, .Jim, .Alif, .Ba]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 32 ∧ verseTotal .Arabic v0_4 = 1407 := ⟨rfl, rfl⟩

/-- 38:6 (Pym 51, 3057). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Tta, .Lam, .Qaf],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Mim, .Shin, .Waw, .Alif],
    [.Waw, .Alif, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Ta, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Shin, .Ya, .Alif],
    [.Ya, .Ra, .Alif, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 51 ∧ verseTotal .Arabic v0_5 = 3057 := ⟨rfl, rfl⟩

/-- 38:7 (Pym 38, 3924). -/
def v0_6 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Kha, .Ta, .Lam, .Alif, .Qaf]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 38 ∧ verseTotal .Arabic v0_6 = 3924 := ⟨rfl, rfl⟩

/-- 38:8 (Pym 50, 4564). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Ba, .Lam],
    [.Lam, .Mim, .Alif],
    [.Ya, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 50 ∧ verseTotal .Arabic v0_7 = 4564 := ⟨rfl, rfl⟩

/-- 38:9 (Pym 31, 1523). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ain, .Nun, .Dal, .Ha, .Mim],
    [.Kha, .Zay, .Alif, .Ya, .Nun],
    [.Ra, .Hha, .Mim, .Ha],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Waw, .Ha, .Alif, .Ba]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 31 ∧ verseTotal .Arabic v0_8 = 1523 := ⟨rfl, rfl⟩

/-- 38:10 (Pym 48, 2952). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Fa, .Lam, .Ya, .Ra, .Ta, .Qaf, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Seen, .Ba, .Alif, .Ba]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 48 ∧ verseTotal .Arabic v0_9 = 2952 := ⟨rfl, rfl⟩

/-- 38:11 (Pym 24, 442). -/
def v0_10 : VerseOf .Arabic := [
    [.Jim, .Nun, .Dal],
    [.Mim, .Alif],
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Mim, .Ha, .Zay, .Waw, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 24 ∧ verseTotal .Arabic v0_10 = 442 := ⟨rfl, rfl⟩

/-- 38:12 (Pym 34, 3151). -/
def v0_11 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Ain, .Alif, .Dal],
    [.Waw, .Fa, .Ra, .Ain, .Waw, .Nun],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Alif, .Waw, .Ta, .Alif, .Dal]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 34 ∧ verseTotal .Arabic v0_11 = 3151 := ⟨rfl, rfl⟩

/-- 38:13 (Pym 36, 1045). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Waw, .Qaf, .Waw, .Mim],
    [.Lam, .Waw, .Tta],
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 36 ∧ verseTotal .Arabic v0_12 = 1045 := ⟨rfl, rfl⟩

/-- 38:14 (Pym 22, 1537). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Fa, .Hha, .Qaf],
    [.Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 22 ∧ verseTotal .Arabic v0_13 = 1537 := ⟨rfl, rfl⟩

/-- 38:15 (Pym 35, 1773). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Nun, .Zah, .Ra],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Alif],
    [.Sad, .Ya, .Hha, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Mim, .Alif],
    [.Lam, .Ha, .Alif],
    [.Mim, .Nun],
    [.Fa, .Waw, .Alif, .Qaf]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 35 ∧ verseTotal .Arabic v0_14 = 1773 := ⟨rfl, rfl⟩

/-- 38:16 (Pym 32, 1031). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ain, .Jim, .Lam],
    [.Lam, .Nun, .Alif],
    [.Qaf, .Tta, .Nun, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 32 ∧ verseTotal .Arabic v0_15 = 1031 := ⟨rfl, rfl⟩

/-- 38:17 (Pym 44, 2534). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Sad, .Ba, .Ra],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Ain, .Ba, .Dal, .Nun, .Alif],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Dal],
    [.Alif, .Nun, .Ha],
    [.Alif, .Waw, .Alif, .Ba]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 44 ∧ verseTotal .Arabic v0_16 = 2534 := ⟨rfl, rfl⟩

/-- 38:18 (Pym 36, 2327). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Seen, .Kha, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Mim, .Ain, .Ha],
    [.Ya, .Seen, .Ba, .Hha, .Nun],
    [.Ba, .Alif, .Lam, .Ain, .Shin, .Ya],
    [.Waw, .Alif, .Lam, .Alif, .Shin, .Ra, .Alif, .Qaf]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 36 ∧ verseTotal .Arabic v0_17 = 2327 := ⟨rfl, rfl⟩

/-- 38:19 (Pym 20, 910). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ra],
    [.Mim, .Hha, .Shin, .Waw, .Ra, .Ha],
    [.Kaf, .Lam],
    [.Lam, .Ha],
    [.Alif, .Waw, .Alif, .Ba]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 20 ∧ verseTotal .Arabic v0_18 = 910 := ⟨rfl, rfl⟩

/-- 38:20 (Pym 33, 1886). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Shin, .Dal, .Dal, .Nun, .Alif],
    [.Mim, .Lam, .Kaf, .Ha],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Kha, .Tta, .Alif, .Ba]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 33 ∧ verseTotal .Arabic v0_19 = 1886 := ⟨rfl, rfl⟩

/-- 38:21 (Pym 30, 2933). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Ha, .Lam],
    [.Alif, .Ta, .Alif, .Kaf],
    [.Nun, .Ba, .Alif],
    [.Alif, .Lam, .Kha, .Sad, .Mim],
    [.Alif, .Dhal],
    [.Ta, .Seen, .Waw, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Hha, .Ra, .Alif, .Ba]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 30 ∧ verseTotal .Arabic v0_20 = 2933 := ⟨rfl, rfl⟩

/-- 38:22 (Pym 93, 8457). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Fa, .Fa, .Zay, .Ain],
    [.Mim, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Kha, .Sad, .Mim, .Alif, .Nun],
    [.Ba, .Ghain, .Ya],
    [.Ba, .Ain, .Dad, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Fa, .Alif, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Shin, .Tta, .Tta],
    [.Waw, .Alif, .Ha, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Sad, .Ra, .Alif, .Tta]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 93 ∧ verseTotal .Arabic v0_21 = 8457 := ⟨rfl, rfl⟩

/-- 38:23 (Pym 60, 4135). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Kha, .Ya],
    [.Lam, .Ha],
    [.Ta, .Seen, .Ain],
    [.Waw, .Ta, .Seen, .Ain, .Waw, .Nun],
    [.Nun, .Ain, .Jim, .Ha],
    [.Waw, .Lam, .Ya],
    [.Nun, .Ain, .Jim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Kaf, .Fa, .Lam, .Nun, .Ya, .Ha, .Alif],
    [.Waw, .Ain, .Zay, .Nun, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Tta, .Alif, .Ba]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 60 ∧ verseTotal .Arabic v0_22 = 4135 := ⟨rfl, rfl⟩

/-- 38:24 (Pym 137, 13256). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Dal],
    [.Zah, .Lam, .Mim, .Kaf],
    [.Ba, .Seen, .Waw, .Alif, .Lam],
    [.Nun, .Ain, .Jim, .Ta, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Nun, .Ain, .Alif, .Jim, .Ha],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Lam, .Tta, .Alif, .Alif],
    [.Lam, .Ya, .Ba, .Ghain, .Ya],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Qaf, .Lam, .Ya, .Lam],
    [.Mim, .Alif],
    [.Ha, .Mim],
    [.Waw, .Zah, .Nun],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Alif, .Nun, .Mim, .Alif],
    [.Fa, .Ta, .Nun, .Alif, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Ra, .Ba, .Ha],
    [.Waw, .Kha, .Ra],
    [.Ra, .Alif, .Kaf, .Ain, .Alif],
    [.Waw, .Alif, .Nun, .Alif, .Ba]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 137 ∧ verseTotal .Arabic v0_23 = 13256 := ⟨rfl, rfl⟩

/-- 38:25 (Pym 33, 2787). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Ghain, .Fa, .Ra, .Nun, .Alif],
    [.Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Alif, .Nun],
    [.Lam, .Ha],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Lam, .Zay, .Lam, .Fa, .Ya],
    [.Waw, .Hha, .Seen, .Nun],
    [.Mim, .Alif, .Ba]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 33 ∧ verseTotal .Arabic v0_24 = 2787 := ⟨rfl, rfl⟩

/-- 38:26 (Pym 122, 8298). -/
def v0_25 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Kaf],
    [.Kha, .Lam, .Ya, .Fa, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Ha, .Waw, .Ya],
    [.Fa, .Ya, .Dad, .Lam, .Kaf],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dad, .Lam, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Ba, .Mim, .Alif],
    [.Nun, .Seen, .Waw, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 122 ∧ verseTotal .Arabic v0_25 = 8298 := ⟨rfl, rfl⟩

/-- 38:27 (Pym 70, 6620). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Ba, .Alif, .Tta, .Lam, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Zah, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 70 ∧ verseTotal .Arabic v0_26 = 6620 := ⟨rfl, rfl⟩

/-- 38:28 (Pym 66, 4374). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Nun, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Kaf, .Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Mim],
    [.Nun, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Kaf, .Alif, .Lam, .Fa, .Jim, .Alif, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 66 ∧ verseTotal .Arabic v0_27 = 4374 := ⟨rfl, rfl⟩

/-- 38:29 (Pym 50, 3037). -/
def v0_28 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Ba, .Alif, .Ra, .Kaf],
    [.Lam, .Ya, .Dal, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Lam, .Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 50 ∧ verseTotal .Arabic v0_28 = 3037 := ⟨rfl, rfl⟩

/-- 38:30 (Pym 33, 645). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Dal, .Alif, .Waw, .Waw, .Dal],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Nun, .Ain, .Mim],
    [.Alif, .Lam, .Ain, .Ba, .Dal],
    [.Alif, .Nun, .Ha],
    [.Alif, .Waw, .Alif, .Ba]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 33 ∧ verseTotal .Arabic v0_29 = 645 := ⟨rfl, rfl⟩

/-- 38:31 (Pym 29, 3001). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ain, .Ra, .Dad],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ba, .Alif, .Lam, .Ain, .Shin, .Ya],
    [.Alif, .Lam, .Sad, .Alif, .Fa, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Jim, .Ya, .Alif, .Dal]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 29 ∧ verseTotal .Arabic v0_30 = 3001 := ⟨rfl, rfl⟩

/-- 38:32 (Pym 42, 4260). -/
def v0_31 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Hha, .Ba, .Ba, .Ta],
    [.Hha, .Ba],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Ra, .Ba, .Ya],
    [.Hha, .Ta, .Ya],
    [.Ta, .Waw, .Alif, .Ra, .Ta],
    [.Ba, .Alif, .Lam, .Hha, .Jim, .Alif, .Ba]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 42 ∧ verseTotal .Arabic v0_31 = 4260 := ⟨rfl, rfl⟩

/-- 38:33 (Pym 30, 1162). -/
def v0_32 : VerseOf .Arabic := [
    [.Ra, .Dal, .Waw, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Fa, .Tta, .Fa, .Qaf],
    [.Mim, .Seen, .Hha, .Alif],
    [.Ba, .Alif, .Lam, .Seen, .Waw, .Qaf],
    [.Waw, .Alif, .Lam, .Alif, .Ain, .Nun, .Alif, .Qaf]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 30 ∧ verseTotal .Arabic v0_32 = 1162 := ⟨rfl, rfl⟩

/-- 38:34 (Pym 39, 2127). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Fa, .Ta, .Nun, .Alif],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Alif, .Lam, .Qaf, .Ya, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Ra, .Seen, .Ya, .Ha],
    [.Jim, .Seen, .Dal, .Alif],
    [.Tha, .Mim],
    [.Alif, .Nun, .Alif, .Ba]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 39 ∧ verseTotal .Arabic v0_33 = 2127 := ⟨rfl, rfl⟩

/-- 38:35 (Pym 49, 3687). -/
def v0_34 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Waw, .Ha, .Ba],
    [.Lam, .Ya],
    [.Mim, .Lam, .Kaf, .Alif],
    [.Lam, .Alif],
    [.Ya, .Nun, .Ba, .Ghain, .Ya],
    [.Lam, .Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ya],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Waw, .Ha, .Alif, .Ba]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 49 ∧ verseTotal .Arabic v0_34 = 3687 := ⟨rfl, rfl⟩

/-- 38:36 (Pym 33, 3550). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Seen, .Kha, .Ra, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Ta, .Jim, .Ra, .Ya],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Ra, .Kha, .Alif, .Alif],
    [.Hha, .Ya, .Tha],
    [.Alif, .Sad, .Alif, .Ba]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 33 ∧ verseTotal .Arabic v0_35 = 3550 := ⟨rfl, rfl⟩

/-- 38:37 (Pym 20, 1624). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Kaf, .Lam],
    [.Ba, .Nun, .Alif, .Alif],
    [.Waw, .Ghain, .Waw, .Alif, .Sad]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 20 ∧ verseTotal .Arabic v0_36 = 1624 := ⟨rfl, rfl⟩

/-- 38:38 (Pym 21, 1614). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ra, .Ya, .Nun],
    [.Mim, .Qaf, .Ra, .Nun, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Sad, .Fa, .Alif, .Dal]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 21 ∧ verseTotal .Arabic v0_37 = 1614 := ⟨rfl, rfl⟩

/-- 38:39 (Pym 28, 2475). -/
def v0_38 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ain, .Tta, .Alif, .Waw, .Nun, .Alif],
    [.Fa, .Alif, .Mim, .Nun, .Nun],
    [.Alif, .Waw],
    [.Alif, .Mim, .Seen, .Kaf],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 28 ∧ verseTotal .Arabic v0_38 = 2475 := ⟨rfl, rfl⟩

/-- 38:40 (Pym 22, 591). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Ha],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Lam, .Zay, .Lam, .Fa, .Ya],
    [.Waw, .Hha, .Seen, .Nun],
    [.Mim, .Alif, .Ba]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 22 ∧ verseTotal .Arabic v0_39 = 591 := ⟨rfl, rfl⟩

/-- 38:41 (Pym 46, 3591). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Ain, .Ba, .Dal, .Nun, .Alif],
    [.Alif, .Ya, .Waw, .Ba],
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun, .Ya],
    [.Mim, .Seen, .Nun, .Ya],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ba, .Nun, .Sad, .Ba],
    [.Waw, .Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 46 ∧ verseTotal .Arabic v0_40 = 3591 := ⟨rfl, rfl⟩

/-- 38:42 (Pym 26, 4228). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Ra, .Kaf, .Dad],
    [.Ba, .Ra, .Jim, .Lam, .Kaf],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Ghain, .Ta, .Seen, .Lam],
    [.Ba, .Alif, .Ra, .Dal],
    [.Waw, .Shin, .Ra, .Alif, .Ba]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 26 ∧ verseTotal .Arabic v0_41 = 4228 := ⟨rfl, rfl⟩

/-- 38:43 (Pym 46, 2346). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Ha, .Lam, .Ha],
    [.Waw, .Mim, .Tha, .Lam, .Ha, .Mim],
    [.Mim, .Ain, .Ha, .Mim],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Waw, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 46 ∧ verseTotal .Arabic v0_42 = 2346 := ⟨rfl, rfl⟩

/-- 38:44 (Pym 54, 6476). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Kha, .Dhal],
    [.Ba, .Ya, .Dal, .Kaf],
    [.Dad, .Ghain, .Tha, .Alif],
    [.Fa, .Alif, .Dad, .Ra, .Ba],
    [.Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Nun, .Tha],
    [.Alif, .Nun, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif, .Ha],
    [.Sad, .Alif, .Ba, .Ra, .Alif],
    [.Nun, .Ain, .Mim],
    [.Alif, .Lam, .Ain, .Ba, .Dal],
    [.Alif, .Nun, .Ha],
    [.Alif, .Waw, .Alif, .Ba]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 54 ∧ verseTotal .Arabic v0_43 = 6476 := ⟨rfl, rfl⟩

/-- 38:45 (Pym 48, 2118). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ya, .Dal, .Ya],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 48 ∧ verseTotal .Arabic v0_44 = 2118 := ⟨rfl, rfl⟩

/-- 38:46 (Pym 26, 2763). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Kha, .Lam, .Sad, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Kha, .Alif, .Lam, .Sad, .Ha],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Alif, .Lam, .Dal, .Alif, .Ra]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 26 ∧ verseTotal .Arabic v0_45 = 2763 := ⟨rfl, rfl⟩

/-- 38:47 (Pym 28, 1550). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Sad, .Tta, .Fa, .Ya, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ya, .Alif, .Ra]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 28 ∧ verseTotal .Arabic v0_46 = 1550 := ⟨rfl, rfl⟩

/-- 38:48 (Pym 38, 3173). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Ya, .Seen, .Ain],
    [.Waw, .Dhal, .Alif],
    [.Alif, .Lam, .Kaf, .Fa, .Lam],
    [.Waw, .Kaf, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ya, .Alif, .Ra]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 38 ∧ verseTotal .Arabic v0_47 = 3173 := ⟨rfl, rfl⟩

/-- 38:49 (Pym 23, 2534). -/
def v0_48 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Waw, .Alif, .Nun],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Lam, .Hha, .Seen, .Nun],
    [.Mim, .Alif, .Ba]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 23 ∧ verseTotal .Arabic v0_48 = 2534 := ⟨rfl, rfl⟩

/-- 38:50 (Pym 22, 1229). -/
def v0_49 : VerseOf .Arabic := [
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Mim, .Fa, .Ta, .Hha, .Ha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ba, .Waw, .Alif, .Ba]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 22 ∧ verseTotal .Arabic v0_49 = 1229 := ⟨rfl, rfl⟩

/-- 38:51 (Pym 35, 2219). -/
def v0_50 : VerseOf .Arabic := [
    [.Mim, .Ta, .Kaf, .Ya, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Waw, .Shin, .Ra, .Alif, .Ba]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 35 ∧ verseTotal .Arabic v0_50 = 2219 := ⟨rfl, rfl⟩

/-- 38:52 (Pym 22, 1891). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Ain, .Nun, .Dal, .Ha, .Mim],
    [.Qaf, .Alif, .Sad, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Tta, .Ra, .Fa],
    [.Alif, .Ta, .Ra, .Alif, .Ba]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 22 ∧ verseTotal .Arabic v0_51 = 1891 := ⟨rfl, rfl⟩

/-- 38:53 (Pym 21, 1471). -/
def v0_52 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 21 ∧ verseTotal .Arabic v0_52 = 1471 := ⟨rfl, rfl⟩

/-- 38:54 (Pym 21, 1446). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ra, .Zay, .Qaf, .Nun, .Alif],
    [.Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Nun, .Fa, .Alif, .Dal]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 21 ∧ verseTotal .Arabic v0_53 = 1446 := ⟨rfl, rfl⟩

/-- 38:55 (Pym 19, 2466). -/
def v0_54 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Waw, .Alif, .Nun],
    [.Lam, .Lam, .Tta, .Alif, .Ghain, .Ya, .Nun],
    [.Lam, .Shin, .Ra],
    [.Mim, .Alif, .Ba]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 19 ∧ verseTotal .Arabic v0_54 = 2466 := ⟨rfl, rfl⟩

/-- 38:56 (Pym 21, 523). -/
def v0_55 : VerseOf .Arabic := [
    [.Jim, .Ha, .Nun, .Mim],
    [.Ya, .Sad, .Lam, .Waw, .Nun, .Ha, .Alif],
    [.Fa, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Ha, .Alif, .Dal]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 21 ∧ verseTotal .Arabic v0_55 = 523 := ⟨rfl, rfl⟩

/-- 38:57 (Pym 20, 2908). -/
def v0_56 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Fa, .Lam, .Ya, .Dhal, .Waw, .Qaf, .Waw, .Ha],
    [.Hha, .Mim, .Ya, .Mim],
    [.Waw, .Ghain, .Seen, .Alif, .Qaf]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 20 ∧ verseTotal .Arabic v0_56 = 2908 := ⟨rfl, rfl⟩

/-- 38:58 (Pym 15, 1270). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ra],
    [.Mim, .Nun],
    [.Shin, .Kaf, .Lam, .Ha],
    [.Alif, .Zay, .Waw, .Alif, .Jim]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 15 ∧ verseTotal .Arabic v0_57 = 1270 := ⟨rfl, rfl⟩

/-- 38:59 (Pym 38, 2387). -/
def v0_58 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Fa, .Waw, .Jim],
    [.Mim, .Qaf, .Ta, .Hha, .Mim],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Mim, .Ra, .Hha, .Ba, .Alif],
    [.Ba, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Sad, .Alif, .Lam, .Waw],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 38 ∧ verseTotal .Arabic v0_58 = 2387 := ⟨rfl, rfl⟩

/-- 38:60 (Pym 45, 2856). -/
def v0_59 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Mim, .Ra, .Hha, .Ba, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Qaf, .Dal, .Mim, .Ta, .Mim, .Waw, .Ha],
    [.Lam, .Nun, .Alif],
    [.Fa, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Ra]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 45 ∧ verseTotal .Arabic v0_59 = 2856 := ⟨rfl, rfl⟩

/-- 38:61 (Pym 40, 3605). -/
def v0_60 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Dal, .Mim],
    [.Lam, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Zay, .Dal, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Dad, .Ain, .Fa, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 40 ∧ verseTotal .Arabic v0_60 = 3605 := ⟨rfl, rfl⟩

/-- 38:62 (Pym 38, 1855). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Lam, .Nun, .Alif],
    [.Lam, .Alif],
    [.Nun, .Ra, .Ya],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Ain, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Shin, .Ra, .Alif, .Ra]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 38 ∧ verseTotal .Arabic v0_61 = 1855 := ⟨rfl, rfl⟩

/-- 38:63 (Pym 30, 4607). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Ta, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Seen, .Kha, .Ra, .Ya, .Alif],
    [.Alif, .Mim],
    [.Zay, .Alif, .Ghain, .Ta],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 30 ∧ verseTotal .Arabic v0_62 = 4607 := ⟨rfl, rfl⟩

/-- 38:64 (Pym 21, 2388). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Hha, .Qaf],
    [.Ta, .Kha, .Alif, .Sad, .Mim],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 21 ∧ verseTotal .Arabic v0_63 = 2388 := ⟨rfl, rfl⟩

/-- 38:65 (Pym 40, 1922). -/
def v0_64 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun, .Dhal, .Ra],
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Waw, .Alif, .Hha, .Dal],
    [.Alif, .Lam, .Qaf, .Ha, .Alif, .Ra]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 40 ∧ verseTotal .Arabic v0_64 = 1922 := ⟨rfl, rfl⟩

/-- 38:66 (Pym 37, 3371). -/
def v0_65 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ghain, .Fa, .Alif, .Ra]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 37 ∧ verseTotal .Arabic v0_65 = 3371 := ⟨rfl, rfl⟩

/-- 38:67 (Pym 11, 1214). -/
def v0_66 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Nun, .Ba, .Alif],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 11 ∧ verseTotal .Arabic v0_66 = 1214 := ⟨rfl, rfl⟩

/-- 38:68 (Pym 13, 1782). -/
def v0_67 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ta, .Mim],
    [.Ain, .Nun, .Ha],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 13 ∧ verseTotal .Arabic v0_67 = 1782 := ⟨rfl, rfl⟩

/-- 38:69 (Pym 33, 2525). -/
def v0_68 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ya],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya],
    [.Alif, .Dhal],
    [.Ya, .Kha, .Ta, .Sad, .Mim, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 33 ∧ verseTotal .Arabic v0_68 = 2525 := ⟨rfl, rfl⟩

/-- 38:70 (Pym 27, 1364). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 27 ∧ verseTotal .Arabic v0_69 = 1364 := ⟨rfl, rfl⟩

/-- 38:71 (Pym 32, 2674). -/
def v0_70 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun, .Ya],
    [.Kha, .Alif, .Lam, .Qaf],
    [.Ba, .Shin, .Ra, .Alif],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 32 ∧ verseTotal .Arabic v0_70 = 2674 := ⟨rfl, rfl⟩

/-- 38:72 (Pym 36, 3228). -/
def v0_71 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Seen, .Waw, .Ya, .Ta, .Ha],
    [.Waw, .Nun, .Fa, .Kha, .Ta],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Waw, .Hha, .Ya],
    [.Fa, .Qaf, .Ain, .Waw, .Alif],
    [.Lam, .Ha],
    [.Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 36 ∧ verseTotal .Arabic v0_71 = 3228 := ⟨rfl, rfl⟩

/-- 38:73 (Pym 22, 549). -/
def v0_72 : VerseOf .Arabic := [
    [.Fa, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Kaf, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 22 ∧ verseTotal .Arabic v0_72 = 549 := ⟨rfl, rfl⟩

/-- 38:74 (Pym 28, 1377). -/
def v0_73 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 28 ∧ verseTotal .Arabic v0_73 = 1377 := ⟨rfl, rfl⟩

/-- 38:75 (Pym 54, 4087). -/
def v0_74 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Mim, .Alif],
    [.Mim, .Nun, .Ain, .Kaf],
    [.Alif, .Nun],
    [.Ta, .Seen, .Jim, .Dal],
    [.Lam, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Ta],
    [.Ba, .Ya, .Dal, .Ya],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Ta],
    [.Alif, .Mim],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 54 ∧ verseTotal .Arabic v0_74 = 4087 := ⟨rfl, rfl⟩

/-- 38:76 (Pym 34, 3919). -/
def v0_75 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Alif],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun, .Ha],
    [.Kha, .Lam, .Qaf, .Ta, .Nun, .Ya],
    [.Mim, .Nun],
    [.Nun, .Alif, .Ra],
    [.Waw, .Kha, .Lam, .Qaf, .Ta, .Ha],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 34 ∧ verseTotal .Arabic v0_75 = 3919 := ⟨rfl, rfl⟩

/-- 38:77 (Pym 20, 1515). -/
def v0_76 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Ra, .Jim, .Ya, .Mim]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 20 ∧ verseTotal .Arabic v0_76 = 1515 := ⟨rfl, rfl⟩

/-- 38:78 (Pym 23, 939). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Lam, .Ain, .Nun, .Ta, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 23 ∧ verseTotal .Arabic v0_77 = 939 := ⟨rfl, rfl⟩

/-- 38:79 (Pym 24, 2359). -/
def v0_78 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Nun, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 24 ∧ verseTotal .Arabic v0_78 = 2359 := ⟨rfl, rfl⟩

/-- 38:80 (Pym 17, 1653). -/
def v0_79 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 17 ∧ verseTotal .Arabic v0_79 = 1653 := ⟨rfl, rfl⟩

/-- 38:81 (Pym 18, 851). -/
def v0_80 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Waw, .Qaf, .Ta],
    [.Alif, .Lam, .Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 18 ∧ verseTotal .Arabic v0_80 = 851 := ⟨rfl, rfl⟩

/-- 38:82 (Pym 23, 2026). -/
def v0_81 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Ba, .Ain, .Zay, .Ta, .Kaf],
    [.Lam, .Alif, .Ghain, .Waw, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 23 ∧ verseTotal .Arabic v0_81 = 2026 := ⟨rfl, rfl⟩

/-- 38:83 (Pym 20, 1115). -/
def v0_82 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Kaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 20 ∧ verseTotal .Arabic v0_82 = 1115 := ⟨rfl, rfl⟩

/-- 38:84 (Pym 17, 632). -/
def v0_83 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Qaf, .Waw, .Lam]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 17 ∧ verseTotal .Arabic v0_83 = 632 := ⟨rfl, rfl⟩

/-- 38:85 (Pym 31, 1297). -/
def v0_84 : VerseOf .Arabic := [
    [.Lam, .Alif, .Mim, .Lam, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Nun, .Kaf],
    [.Waw, .Mim, .Mim, .Nun],
    [.Ta, .Ba, .Ain, .Kaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 31 ∧ verseTotal .Arabic v0_84 = 1297 := ⟨rfl, rfl⟩

/-- 38:86 (Pym 36, 1582). -/
def v0_85 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Kaf, .Lam, .Fa, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 36 ∧ verseTotal .Arabic v0_85 = 1582 := ⟨rfl, rfl⟩

/-- 38:87 (Pym 18, 1275). -/
def v0_86 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 18 ∧ verseTotal .Arabic v0_86 = 1275 := ⟨rfl, rfl⟩

/-- 38:88 (Pym 17, 828). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ta, .Ain, .Lam, .Mim, .Nun],
    [.Nun, .Ba, .Alif, .Ha],
    [.Ba, .Ain, .Dal],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 17 ∧ verseTotal .Arabic v0_87 = 828 := ⟨rfl, rfl⟩
