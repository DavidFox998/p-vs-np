/-!
# The Tapestry — Quran 011, part 1 of 1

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


/-- 11:1 (Pym 55, 4530). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Ra],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Hha, .Kaf, .Mim, .Ta],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Tha, .Mim],
    [.Fa, .Sad, .Lam, .Ta],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun],
    [.Hha, .Kaf, .Ya, .Mim],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 55 ∧ verseTotal .Arabic v0_0 = 4530 := ⟨rfl, rfl⟩

/-- 11:2 (Pym 35, 2387). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun, .Ha],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Waw, .Ba, .Shin, .Ya, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 35 ∧ verseTotal .Arabic v0_1 = 2387 := ⟨rfl, rfl⟩

/-- 11:3 (Pym 98, 10065). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ta, .Waw, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ya, .Mim, .Ta, .Ain, .Kaf, .Mim],
    [.Mim, .Ta, .Alif, .Ain, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Waw, .Ya, .Waw, .Ta],
    [.Kaf, .Lam],
    [.Dhal, .Ya],
    [.Fa, .Dad, .Lam],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 98 ∧ verseTotal .Arabic v0_2 = 10065 := ⟨rfl, rfl⟩

/-- 11:4 (Pym 28, 1282). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 28 ∧ verseTotal .Arabic v0_3 = 1282 := ⟨rfl, rfl⟩

/-- 11:5 (Pym 85, 7275). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ya, .Tha, .Nun, .Waw, .Nun],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Lam, .Ya, .Seen, .Ta, .Kha, .Fa, .Waw, .Alif],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Alif],
    [.Hha, .Ya, .Nun],
    [.Ya, .Seen, .Ta, .Ghain, .Shin, .Waw, .Nun],
    [.Tha, .Ya, .Alif, .Ba, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ya, .Seen, .Ra, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Nun, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 85 ∧ verseTotal .Arabic v0_4 = 7275 := ⟨rfl, rfl⟩

/-- 11:6 (Pym 64, 4011). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Zay, .Qaf, .Ha, .Alif],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Seen, .Ta, .Qaf, .Ra, .Ha, .Alif],
    [.Waw, .Mim, .Seen, .Ta, .Waw, .Dal, .Ain, .Ha, .Alif],
    [.Kaf, .Lam],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 64 ∧ verseTotal .Arabic v0_5 = 4011 := ⟨rfl, rfl⟩

/-- 11:7 (Pym 127, 9513). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya],
    [.Seen, .Ta, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ain, .Ra, .Shin, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Lam, .Ya, .Ba, .Lam, .Waw, .Kaf, .Mim],
    [.Alif, .Ya, .Kaf, .Mim],
    [.Alif, .Hha, .Seen, .Nun],
    [.Ain, .Mim, .Lam, .Alif],
    [.Waw, .Lam, .Ya, .Nun],
    [.Qaf, .Lam, .Ta],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Ba, .Ain, .Waw, .Tha, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 127 ∧ verseTotal .Arabic v0_6 = 9513 := ⟨rfl, rfl⟩

/-- 11:8 (Pym 93, 4557). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Kha, .Ra, .Nun, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Ha],
    [.Mim, .Ain, .Dal, .Waw, .Dal, .Ha],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Mim, .Alif],
    [.Ya, .Hha, .Ba, .Seen, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ya, .Waw, .Mim],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Lam, .Ya, .Seen],
    [.Mim, .Sad, .Ra, .Waw, .Fa, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Hha, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 93 ∧ verseTotal .Arabic v0_7 = 4557 := ⟨rfl, rfl⟩

/-- 11:9 (Pym 47, 2782). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Dhal, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Tha, .Mim],
    [.Nun, .Zay, .Ain, .Nun, .Alif, .Ha, .Alif],
    [.Mim, .Nun, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Ya, .Ya, .Waw, .Seen],
    [.Kaf, .Fa, .Waw, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 47 ∧ verseTotal .Arabic v0_8 = 2782 := ⟨rfl, rfl⟩

/-- 11:10 (Pym 56, 5533). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Dhal, .Qaf, .Nun, .Alif, .Ha],
    [.Nun, .Ain, .Mim, .Alif, .Alif],
    [.Ba, .Ain, .Dal],
    [.Dad, .Ra, .Alif, .Alif],
    [.Mim, .Seen, .Ta, .Ha],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Dhal, .Ha, .Ba],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Ain, .Nun, .Ya],
    [.Alif, .Nun, .Ha],
    [.Lam, .Fa, .Ra, .Hha],
    [.Fa, .Kha, .Waw, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 56 ∧ verseTotal .Arabic v0_9 = 5533 := ⟨rfl, rfl⟩

/-- 11:11 (Pym 48, 3745). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Alif, .Jim, .Ra],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 48 ∧ verseTotal .Arabic v0_10 = 3745 := ⟨rfl, rfl⟩

/-- 11:12 (Pym 95, 5977). -/
def v0_11 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ain, .Lam, .Kaf],
    [.Ta, .Alif, .Ra, .Kaf],
    [.Ba, .Ain, .Dad],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Dad, .Alif, .Ya, .Qaf],
    [.Ba, .Ha],
    [.Sad, .Dal, .Ra, .Kaf],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Kaf, .Nun, .Zay],
    [.Alif, .Waw],
    [.Jim, .Alif, .Alif],
    [.Mim, .Ain, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 95 ∧ verseTotal .Arabic v0_11 = 5977 := ⟨rfl, rfl⟩

/-- 11:13 (Pym 75, 6282). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Ha],
    [.Qaf, .Lam],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Ain, .Shin, .Ra],
    [.Seen, .Waw, .Ra],
    [.Mim, .Tha, .Lam, .Ha],
    [.Mim, .Fa, .Ta, .Ra, .Ya, .Alif, .Ta],
    [.Waw, .Alif, .Dal, .Ain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 75 ∧ verseTotal .Arabic v0_12 = 6282 := ⟨rfl, rfl⟩

/-- 11:14 (Pym 64, 2348). -/
def v0_13 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Mim],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ba, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Fa, .Ha, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 64 ∧ verseTotal .Arabic v0_13 = 2348 := ⟨rfl, rfl⟩

/-- 11:15 (Pym 62, 2426). -/
def v0_14 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Zay, .Ya, .Nun, .Ta, .Ha, .Alif],
    [.Nun, .Waw, .Fa],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ba, .Kha, .Seen, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 62 ∧ verseTotal .Arabic v0_14 = 2426 := ⟨rfl, rfl⟩

/-- 11:16 (Pym 65, 3026). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Hha, .Ba, .Tta],
    [.Mim, .Alif],
    [.Sad, .Nun, .Ain, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ba, .Alif, .Tta, .Lam],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 65 ∧ verseTotal .Arabic v0_15 = 3026 := ⟨rfl, rfl⟩

/-- 11:17 (Pym 146, 6608). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Waw, .Ya, .Ta, .Lam, .Waw, .Ha],
    [.Shin, .Alif, .Ha, .Dal],
    [.Mim, .Nun, .Ha],
    [.Waw, .Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Mim, .Alif, .Mim, .Alif],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Fa, .Alif, .Lam, .Nun, .Alif, .Ra],
    [.Mim, .Waw, .Ain, .Dal, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf],
    [.Fa, .Ya],
    [.Mim, .Ra, .Ya, .Ha],
    [.Mim, .Nun, .Ha],
    [.Alif, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 146 ∧ verseTotal .Arabic v0_16 = 6608 := ⟨rfl, rfl⟩

/-- 11:18 (Pym 100, 8186). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Ain, .Ra, .Dad, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Alif, .Shin, .Ha, .Alif, .Dal],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 100 ∧ verseTotal .Arabic v0_17 = 8186 := ⟨rfl, rfl⟩

/-- 11:19 (Pym 50, 3691). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ba, .Ghain, .Waw, .Nun, .Ha, .Alif],
    [.Ain, .Waw, .Jim, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 50 ∧ verseTotal .Arabic v0_18 = 3691 := ⟨rfl, rfl⟩

/-- 11:20 (Pym 100, 5338). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Jim, .Zay, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Ya, .Dad, .Alif, .Ain, .Fa],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 100 ∧ verseTotal .Arabic v0_19 = 5338 := ⟨rfl, rfl⟩

/-- 11:21 (Pym 41, 3827). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 41 ∧ verseTotal .Arabic v0_20 = 3827 := ⟨rfl, rfl⟩

/-- 11:22 (Pym 27, 2290). -/
def v0_21 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Jim, .Ra, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 27 ∧ verseTotal .Arabic v0_21 = 2290 := ⟨rfl, rfl⟩

/-- 11:23 (Pym 67, 4048). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Alif, .Kha, .Ba, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 67 ∧ verseTotal .Arabic v0_22 = 4048 := ⟨rfl, rfl⟩

/-- 11:24 (Pym 61, 4578). -/
def v0_23 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Fa, .Ra, .Ya, .Qaf, .Ya, .Nun],
    [.Kaf, .Alif, .Lam, .Alif, .Ain, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Alif, .Sad, .Mim],
    [.Waw, .Alif, .Lam, .Ba, .Sad, .Ya, .Ra],
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Waw, .Ya, .Alif, .Nun],
    [.Mim, .Tha, .Lam, .Alif],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 61 ∧ verseTotal .Arabic v0_23 = 4578 := ⟨rfl, rfl⟩

/-- 11:25 (Pym 35, 1952). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Nun, .Waw, .Hha, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 35 ∧ verseTotal .Arabic v0_24 = 1952 := ⟨rfl, rfl⟩

/-- 11:26 (Pym 40, 2486). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 40 ∧ verseTotal .Arabic v0_25 = 2486 := ⟨rfl, rfl⟩

/-- 11:27 (Pym 113, 9474). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Mim, .Alif],
    [.Nun, .Ra, .Alif, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra, .Alif],
    [.Mim, .Tha, .Lam, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Ra, .Alif, .Kaf],
    [.Alif, .Ta, .Ba, .Ain, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Alif, .Ra, .Alif, .Dhal, .Lam, .Nun, .Alif],
    [.Ba, .Alif, .Dal, .Ya],
    [.Alif, .Lam, .Ra, .Alif, .Ya],
    [.Waw, .Mim, .Alif],
    [.Nun, .Ra, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam],
    [.Ba, .Lam],
    [.Nun, .Zah, .Nun, .Kaf, .Mim],
    [.Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 113 ∧ verseTotal .Arabic v0_26 = 9474 := ⟨rfl, rfl⟩

/-- 11:28 (Pym 81, 4665). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ya],
    [.Waw, .Alif, .Ta, .Alif, .Nun, .Ya],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Ha],
    [.Fa, .Ain, .Mim, .Ya, .Ta],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Nun, .Lam, .Zay, .Mim, .Kaf, .Mim, .Waw, .Ha, .Alif],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Ha, .Alif],
    [.Kaf, .Alif, .Ra, .Ha, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 81 ∧ verseTotal .Arabic v0_27 = 4665 := ⟨rfl, rfl⟩

/-- 11:29 (Pym 92, 3749). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Tta, .Alif, .Ra, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Lam, .Alif, .Qaf, .Waw],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun, .Ya],
    [.Alif, .Ra, .Alif, .Kaf, .Mim],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ta, .Jim, .Ha, .Lam, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 92 ∧ verseTotal .Arabic v0_28 = 3749 := ⟨rfl, rfl⟩

/-- 11:30 (Pym 38, 3016). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Nun],
    [.Ya, .Nun, .Sad, .Ra, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Tta, .Ra, .Dal, .Ta, .Ha, .Mim],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 38 ∧ verseTotal .Arabic v0_29 = 3016 := ⟨rfl, rfl⟩

/-- 11:31 (Pym 123, 8433). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Nun, .Dal, .Ya],
    [.Kha, .Zay, .Alif, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Lam, .Alif],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Alif, .Nun, .Ya],
    [.Mim, .Lam, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Zay, .Dal, .Ra, .Ya],
    [.Alif, .Ain, .Ya, .Nun, .Kaf, .Mim],
    [.Lam, .Nun],
    [.Ya, .Waw, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 123 ∧ verseTotal .Arabic v0_30 = 8433 := ⟨rfl, rfl⟩

/-- 11:32 (Pym 59, 4093). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Nun, .Waw, .Hha],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Dal, .Lam, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Kaf, .Tha, .Ra, .Ta],
    [.Jim, .Dal, .Alif, .Lam, .Nun, .Alif],
    [.Fa, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 59 ∧ verseTotal .Arabic v0_31 = 4093 := ⟨rfl, rfl⟩

/-- 11:33 (Pym 38, 1850). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Mim, .Ain, .Jim, .Zay, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 38 ∧ verseTotal .Arabic v0_32 = 1850 := ⟨rfl, rfl⟩

/-- 11:34 (Pym 66, 4014). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain, .Kaf, .Mim],
    [.Nun, .Sad, .Hha, .Ya],
    [.Alif, .Nun],
    [.Alif, .Ra, .Dal, .Ta],
    [.Alif, .Nun],
    [.Alif, .Nun, .Sad, .Hha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Ghain, .Waw, .Ya, .Kaf, .Mim],
    [.Ha, .Waw],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 66 ∧ verseTotal .Arabic v0_33 = 4014 := ⟨rfl, rfl⟩

/-- 11:35 (Pym 52, 3703). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya, .Ta, .Ha],
    [.Fa, .Ain, .Lam, .Ya],
    [.Alif, .Jim, .Ra, .Alif, .Mim, .Ya],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 52 ∧ verseTotal .Arabic v0_34 = 3703 := ⟨rfl, rfl⟩

/-- 11:36 (Pym 58, 2301). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Nun, .Waw, .Hha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Dal],
    [.Alif, .Mim, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ba, .Ta, .Ya, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 58 ∧ verseTotal .Arabic v0_35 = 2301 := ⟨rfl, rfl⟩

/-- 11:37 (Pym 55, 5102). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Nun, .Ain],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Ba, .Alif, .Ain, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Alif, .Tta, .Ba, .Nun, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Ghain, .Ra, .Qaf, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 55 ∧ verseTotal .Arabic v0_36 = 5102 := ⟨rfl, rfl⟩

/-- 11:38 (Pym 73, 6222). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Ya, .Sad, .Nun, .Ain],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Waw, .Kaf, .Lam, .Mim, .Alif],
    [.Mim, .Ra],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Seen, .Kha, .Ra, .Waw, .Alif],
    [.Mim, .Nun, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Ta, .Seen, .Kha, .Ra, .Waw, .Alif],
    [.Mim, .Nun, .Alif],
    [.Fa, .Alif, .Nun, .Alif],
    [.Nun, .Seen, .Kha, .Ra],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Ta, .Seen, .Kha, .Ra, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 73 ∧ verseTotal .Arabic v0_37 = 6222 := ⟨rfl, rfl⟩

/-- 11:39 (Pym 42, 3875). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Kha, .Zay, .Ya, .Ha],
    [.Waw, .Ya, .Hha, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Qaf, .Ya, .Mim]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 42 ∧ verseTotal .Arabic v0_38 = 3875 := ⟨rfl, rfl⟩

/-- 11:40 (Pym 94, 4844). -/
def v0_39 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Waw, .Fa, .Alif, .Ra],
    [.Alif, .Lam, .Ta, .Nun, .Waw, .Ra],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Hha, .Mim, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Zay, .Waw, .Jim, .Ya, .Nun],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Seen, .Ba, .Qaf],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Waw, .Mim, .Alif],
    [.Alif, .Mim, .Nun],
    [.Mim, .Ain, .Ha],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 94 ∧ verseTotal .Arabic v0_39 = 4844 := ⟨rfl, rfl⟩

/-- 11:41 (Pym 48, 3031). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Ra, .Kaf, .Ba, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Jim, .Ra, .Alif, .Ha, .Alif],
    [.Waw, .Mim, .Ra, .Seen, .Alif, .Ha, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 48 ∧ verseTotal .Arabic v0_40 = 3031 := ⟨rfl, rfl⟩

/-- 11:42 (Pym 73, 2880). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Ha, .Ya],
    [.Ta, .Jim, .Ra, .Ya],
    [.Ba, .Ha, .Mim],
    [.Fa, .Ya],
    [.Mim, .Waw, .Jim],
    [.Kaf, .Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Waw, .Nun, .Alif, .Dal, .Ya],
    [.Nun, .Waw, .Hha],
    [.Alif, .Ba, .Nun, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Mim, .Ain, .Zay, .Lam],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Ra, .Kaf, .Ba],
    [.Mim, .Ain, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Mim, .Ain],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 73 ∧ verseTotal .Arabic v0_41 = 2880 := ⟨rfl, rfl⟩

/-- 11:43 (Pym 86, 3839). -/
def v0_42 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Seen, .Alif, .Waw, .Ya],
    [.Alif, .Lam, .Ya],
    [.Jim, .Ba, .Lam],
    [.Ya, .Ain, .Sad, .Mim, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ain, .Alif, .Sad, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim],
    [.Waw, .Hha, .Alif, .Lam],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Jim],
    [.Fa, .Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ghain, .Ra, .Qaf, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 86 ∧ verseTotal .Arabic v0_42 = 3839 := ⟨rfl, rfl⟩

/-- 11:44 (Pym 84, 7268). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ra, .Dad],
    [.Alif, .Ba, .Lam, .Ain, .Ya],
    [.Mim, .Alif, .Alif, .Kaf],
    [.Waw, .Ya, .Alif],
    [.Seen, .Mim, .Alif, .Alif],
    [.Alif, .Qaf, .Lam, .Ain, .Ya],
    [.Waw, .Ghain, .Ya, .Dad],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Waw, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Alif, .Seen, .Ta, .Waw, .Ta],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Jim, .Waw, .Dal, .Ya],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Ba, .Ain, .Dal, .Alif],
    [.Lam, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 84 ∧ verseTotal .Arabic v0_43 = 7268 := ⟨rfl, rfl⟩

/-- 11:45 (Pym 56, 1987). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Ya],
    [.Nun, .Waw, .Hha],
    [.Ra, .Ba, .Ha],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun],
    [.Alif, .Ba, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Ya],
    [.Waw, .Alif, .Nun],
    [.Waw, .Ain, .Dal, .Kaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Ta],
    [.Alif, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Alif, .Kaf, .Mim, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 56 ∧ verseTotal .Arabic v0_44 = 1987 := ⟨rfl, rfl⟩

/-- 11:46 (Pym 76, 4832). -/
def v0_45 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Nun, .Waw, .Hha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Ya, .Seen],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Kaf],
    [.Alif, .Nun, .Ha],
    [.Ain, .Mim, .Lam],
    [.Ghain, .Ya, .Ra],
    [.Sad, .Alif, .Lam, .Hha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Seen, .Alif, .Lam, .Nun],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ain, .Zah, .Kaf],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 76 ∧ verseTotal .Arabic v0_45 = 4832 := ⟨rfl, rfl⟩

/-- 11:47 (Pym 63, 5269). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ain, .Waw, .Dhal],
    [.Ba, .Kaf],
    [.Alif, .Nun],
    [.Alif, .Seen, .Alif, .Lam, .Kaf],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ya],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Waw, .Alif, .Lam, .Alif],
    [.Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Waw, .Ta, .Ra, .Hha, .Mim, .Nun, .Ya],
    [.Alif, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 63 ∧ verseTotal .Arabic v0_46 = 5269 := ⟨rfl, rfl⟩

/-- 11:48 (Pym 72, 4064). -/
def v0_47 : VerseOf .Arabic := [
    [.Qaf, .Ya, .Lam],
    [.Ya, .Alif],
    [.Nun, .Waw, .Hha],
    [.Alif, .Ha, .Ba, .Tta],
    [.Ba, .Seen, .Lam, .Alif, .Mim],
    [.Mim, .Nun, .Alif],
    [.Waw, .Ba, .Ra, .Kaf, .Alif, .Ta],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Mim, .Mim],
    [.Mim, .Mim, .Nun],
    [.Mim, .Ain, .Kaf],
    [.Waw, .Alif, .Mim, .Mim],
    [.Seen, .Nun, .Mim, .Ta, .Ain, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ya, .Mim, .Seen, .Ha, .Mim],
    [.Mim, .Nun, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 72 ∧ verseTotal .Arabic v0_47 = 4064 := ⟨rfl, rfl⟩

/-- 11:49 (Pym 75, 5711). -/
def v0_48 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Nun, .Waw, .Hha, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Ta, .Ain, .Lam, .Mim, .Ha, .Alif],
    [.Alif, .Nun, .Ta],
    [.Waw, .Lam, .Alif],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 75 ∧ verseTotal .Arabic v0_48 = 5711 := ⟨rfl, rfl⟩

/-- 11:50 (Pym 63, 4045). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Ain, .Alif, .Dal],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Ha, .Waw, .Dal, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Alif, .Nun],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 63 ∧ verseTotal .Arabic v0_49 = 4045 := ⟨rfl, rfl⟩

/-- 11:51 (Pym 52, 2925). -/
def v0_50 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Tta, .Ra, .Nun, .Ya],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 52 ∧ verseTotal .Arabic v0_50 = 2925 := ⟨rfl, rfl⟩

/-- 11:52 (Pym 82, 6251). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ta, .Waw, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Dal, .Ra, .Alif, .Ra, .Alif],
    [.Waw, .Ya, .Zay, .Dal, .Kaf, .Mim],
    [.Qaf, .Waw, .Ha],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Ta, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 82 ∧ verseTotal .Arabic v0_51 = 6251 := ⟨rfl, rfl⟩

/-- 11:53 (Pym 61, 2692). -/
def v0_52 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Ha, .Waw, .Dal],
    [.Mim, .Alif],
    [.Jim, .Ya, .Ta, .Nun, .Alif],
    [.Ba, .Ba, .Ya, .Nun, .Ha],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Ta, .Alif, .Ra, .Kaf, .Ya],
    [.Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Ain, .Nun],
    [.Qaf, .Waw, .Lam, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Lam, .Kaf],
    [.Ba, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 61 ∧ verseTotal .Arabic v0_52 = 2692 := ⟨rfl, rfl⟩

/-- 11:54 (Pym 65, 4611). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ain, .Ta, .Ra, .Alif, .Kaf],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Ba, .Seen, .Waw, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Shin, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 65 ∧ verseTotal .Arabic v0_53 = 4611 := ⟨rfl, rfl⟩

/-- 11:55 (Pym 28, 2636). -/
def v0_54 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Fa, .Kaf, .Ya, .Dal, .Waw, .Nun, .Ya],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 28 ∧ verseTotal .Arabic v0_54 = 2636 := ⟨rfl, rfl⟩

/-- 11:56 (Pym 65, 4942). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Ta, .Waw, .Kaf, .Lam, .Ta],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Kha, .Dhal],
    [.Ba, .Nun, .Alif, .Sad, .Ya, .Ta, .Ha, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ain, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 65 ∧ verseTotal .Arabic v0_55 = 4942 := ⟨rfl, rfl⟩

/-- 11:57 (Pym 81, 9457). -/
def v0_56 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Ba, .Lam, .Ghain, .Ta, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta],
    [.Ba, .Ha],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ya, .Seen, .Ta, .Kha, .Lam, .Fa],
    [.Ra, .Ba, .Ya],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ghain, .Ya, .Ra, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dad, .Ra, .Waw, .Nun, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Hha, .Fa, .Ya, .Zah]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 81 ∧ verseTotal .Arabic v0_56 = 9457 := ⟨rfl, rfl⟩

/-- 11:58 (Pym 61, 4828). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Nun, .Jim, .Ya, .Nun, .Alif],
    [.Ha, .Waw, .Dal, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Ba, .Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Waw, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ghain, .Lam, .Ya, .Zah]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 61 ∧ verseTotal .Arabic v0_57 = 4828 := ⟨rfl, rfl⟩

/-- 11:59 (Pym 50, 2799). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Ta, .Lam, .Kaf],
    [.Ain, .Alif, .Dal],
    [.Jim, .Hha, .Dal, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ain, .Sad, .Waw, .Alif],
    [.Ra, .Seen, .Lam, .Ha],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra],
    [.Kaf, .Lam],
    [.Jim, .Ba, .Alif, .Ra],
    [.Ain, .Nun, .Ya, .Dal]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 50 ∧ verseTotal .Arabic v0_58 = 2799 := ⟨rfl, rfl⟩

/-- 11:60 (Pym 68, 2874). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Lam, .Ain, .Nun, .Ha],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ain, .Alif, .Dal, .Alif],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ba, .Ain, .Dal, .Alif],
    [.Lam, .Ain, .Alif, .Dal],
    [.Qaf, .Waw, .Mim],
    [.Ha, .Waw, .Dal]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 68 ∧ verseTotal .Arabic v0_59 = 2874 := ⟨rfl, rfl⟩

/-- 11:61 (Pym 111, 9225). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Tha, .Mim, .Waw, .Dal],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Ha, .Waw],
    [.Alif, .Nun, .Shin, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Seen, .Ta, .Ain, .Mim, .Ra, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Ha],
    [.Tha, .Mim],
    [.Ta, .Waw, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Qaf, .Ra, .Ya, .Ba],
    [.Mim, .Jim, .Ya, .Ba]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 111 ∧ verseTotal .Arabic v0_60 = 9225 := ⟨rfl, rfl⟩

/-- 11:62 (Pym 83, 4412). -/
def v0_61 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Sad, .Alif, .Lam, .Hha],
    [.Qaf, .Dal],
    [.Kaf, .Nun, .Ta],
    [.Fa, .Ya, .Nun, .Alif],
    [.Mim, .Ra, .Jim, .Waw, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Ta, .Nun, .Ha, .Alif, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ain, .Ba, .Dal],
    [.Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal],
    [.Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Nun, .Alif],
    [.Lam, .Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Ra, .Ya, .Ba]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 83 ∧ verseTotal .Arabic v0_61 = 4412 := ⟨rfl, rfl⟩

/-- 11:63 (Pym 85, 7256). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ya],
    [.Waw, .Alif, .Ta, .Alif, .Nun, .Ya],
    [.Mim, .Nun, .Ha],
    [.Ra, .Hha, .Mim, .Ha],
    [.Fa, .Mim, .Nun],
    [.Ya, .Nun, .Sad, .Ra, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ain, .Sad, .Ya, .Ta, .Ha],
    [.Fa, .Mim, .Alif],
    [.Ta, .Zay, .Ya, .Dal, .Waw, .Nun, .Nun, .Ya],
    [.Ghain, .Ya, .Ra],
    [.Ta, .Kha, .Seen, .Ya, .Ra]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 85 ∧ verseTotal .Arabic v0_62 = 7256 := ⟨rfl, rfl⟩

/-- 11:64 (Pym 70, 6955). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Ha, .Dhal, .Ha],
    [.Nun, .Alif, .Qaf, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Ha],
    [.Fa, .Dhal, .Ra, .Waw, .Ha, .Alif],
    [.Ta, .Alif, .Kaf, .Lam],
    [.Fa, .Ya],
    [.Alif, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Seen, .Waw, .Ha, .Alif],
    [.Ba, .Seen, .Waw, .Alif],
    [.Fa, .Ya, .Alif, .Kha, .Dhal, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Qaf, .Ra, .Ya, .Ba]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 70 ∧ verseTotal .Arabic v0_63 = 6955 := ⟨rfl, rfl⟩

/-- 11:65 (Pym 47, 5841). -/
def v0_64 : VerseOf .Arabic := [
    [.Fa, .Ain, .Qaf, .Ra, .Waw, .Ha, .Alif],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Alif, .Ra, .Kaf, .Mim],
    [.Tha, .Lam, .Alif, .Tha, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Ain, .Dal],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Kaf, .Dhal, .Waw, .Ba]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 47 ∧ verseTotal .Arabic v0_64 = 5841 := ⟨rfl, rfl⟩

/-- 11:66 (Pym 73, 4083). -/
def v0_65 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Nun, .Jim, .Ya, .Nun, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Ba, .Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Waw, .Mim, .Nun],
    [.Kha, .Zay, .Ya],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Qaf, .Waw, .Ya],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 73 ∧ verseTotal .Arabic v0_65 = 4083 := ⟨rfl, rfl⟩

/-- 11:67 (Pym 41, 4361). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Ya, .Hha, .Ha],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Jim, .Alif, .Tha, .Mim, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 41 ∧ verseTotal .Arabic v0_66 = 4361 := ⟨rfl, rfl⟩

/-- 11:68 (Pym 44, 3180). -/
def v0_67 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ghain, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Tha, .Mim, .Waw, .Dal],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ba, .Ain, .Dal, .Alif],
    [.Lam, .Tha, .Mim, .Waw, .Dal]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 44 ∧ verseTotal .Arabic v0_67 = 3180 := ⟨rfl, rfl⟩

/-- 11:69 (Pym 63, 3804). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Shin, .Ra, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Lam, .Alif, .Mim, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Seen, .Lam, .Alif, .Mim],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ba, .Tha],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Ain, .Jim, .Lam],
    [.Hha, .Nun, .Ya, .Dhal]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 63 ∧ verseTotal .Arabic v0_68 = 3804 := ⟨rfl, rfl⟩

/-- 11:70 (Pym 68, 4125). -/
def v0_69 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ya],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Sad, .Lam],
    [.Alif, .Lam, .Ya, .Ha],
    [.Nun, .Kaf, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Jim, .Seen],
    [.Mim, .Nun, .Ha, .Mim],
    [.Kha, .Ya, .Fa, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Waw, .Tta]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 68 ∧ verseTotal .Arabic v0_69 = 4125 := ⟨rfl, rfl⟩

/-- 11:71 (Pym 48, 3590). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Ra, .Alif, .Ta, .Ha],
    [.Qaf, .Alif, .Ya, .Mim, .Ha],
    [.Fa, .Dad, .Hha, .Kaf, .Ta],
    [.Fa, .Ba, .Shin, .Ra, .Nun, .Alif, .Ha, .Alif],
    [.Ba, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Mim, .Nun],
    [.Waw, .Ra, .Alif, .Alif],
    [.Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Ya, .Ain, .Qaf, .Waw, .Ba]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 48 ∧ verseTotal .Arabic v0_70 = 3590 := ⟨rfl, rfl⟩

/-- 11:72 (Pym 48, 4096). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Ta, .Ya],
    [.Alif, .Alif, .Lam, .Dal],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ain, .Jim, .Waw, .Zay],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Ba, .Ain, .Lam, .Ya],
    [.Shin, .Ya, .Kha, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Shin, .Ya, .Alif],
    [.Ain, .Jim, .Ya, .Ba]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 48 ∧ verseTotal .Arabic v0_71 = 4096 := ⟨rfl, rfl⟩

/-- 11:73 (Pym 60, 3243). -/
def v0_72 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Ain, .Jim, .Ba, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Hha, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Ra, .Kaf, .Alif, .Ta, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Nun, .Ha],
    [.Hha, .Mim, .Ya, .Dal],
    [.Mim, .Jim, .Ya, .Dal]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 60 ∧ verseTotal .Arabic v0_72 = 3243 := ⟨rfl, rfl⟩

/-- 11:74 (Pym 48, 2883). -/
def v0_73 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Dhal, .Ha, .Ba],
    [.Ain, .Nun],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Lam, .Ra, .Waw, .Ain],
    [.Waw, .Jim, .Alif, .Alif, .Ta, .Ha],
    [.Alif, .Lam, .Ba, .Shin, .Ra, .Ya],
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Waw, .Tta]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 48 ∧ verseTotal .Arabic v0_73 = 2883 := ⟨rfl, rfl⟩

/-- 11:75 (Pym 22, 543). -/
def v0_74 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Lam, .Hha, .Lam, .Ya, .Mim],
    [.Alif, .Waw, .Alif, .Ha],
    [.Mim, .Nun, .Ya, .Ba]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 22 ∧ verseTotal .Arabic v0_74 = 543 := ⟨rfl, rfl⟩

/-- 11:76 (Pym 54, 5590). -/
def v0_75 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Nun, .Ha],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Ra, .Dal, .Waw, .Dal]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 54 ∧ verseTotal .Arabic v0_75 = 5590 := ⟨rfl, rfl⟩

/-- 11:77 (Pym 48, 3983). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Lam, .Waw, .Tta, .Alif],
    [.Seen, .Ya, .Alif],
    [.Ba, .Ha, .Mim],
    [.Waw, .Dad, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Dhal, .Ra, .Ain, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Ain, .Sad, .Ya, .Ba]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 48 ∧ verseTotal .Arabic v0_76 = 3983 := ⟨rfl, rfl⟩

/-- 11:78 (Pym 109, 6474). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif, .Ha],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Ya, .Ha, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Ba, .Nun, .Alif, .Ta, .Ya],
    [.Ha, .Nun],
    [.Alif, .Tta, .Ha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Zay, .Waw, .Nun],
    [.Fa, .Ya],
    [.Dad, .Ya, .Fa, .Ya],
    [.Alif, .Lam, .Ya, .Seen],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ra, .Jim, .Lam],
    [.Ra, .Shin, .Ya, .Dal]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 109 ∧ verseTotal .Arabic v0_77 = 6474 := ⟨rfl, rfl⟩

/-- 11:79 (Pym 43, 2647). -/
def v0_78 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta],
    [.Mim, .Alif],
    [.Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Ba, .Nun, .Alif, .Ta, .Kaf],
    [.Mim, .Nun],
    [.Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Kaf],
    [.Lam, .Ta, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Nun, .Ra, .Ya, .Dal]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 43 ∧ verseTotal .Arabic v0_78 = 2647 := ⟨rfl, rfl⟩

/-- 11:80 (Pym 30, 1084). -/
def v0_79 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Ya],
    [.Ba, .Kaf, .Mim],
    [.Qaf, .Waw, .Ha],
    [.Alif, .Waw],
    [.Alif, .Waw, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ra, .Kaf, .Nun],
    [.Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 30 ∧ verseTotal .Arabic v0_79 = 1084 := ⟨rfl, rfl⟩

/-- 11:81 (Pym 118, 4898). -/
def v0_80 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Lam, .Waw, .Tta],
    [.Alif, .Nun, .Alif],
    [.Ra, .Seen, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Nun],
    [.Ya, .Sad, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Fa, .Alif, .Seen, .Ra],
    [.Ba, .Alif, .Ha, .Lam, .Kaf],
    [.Ba, .Qaf, .Tta, .Ain],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ya, .Lam, .Ta, .Fa, .Ta],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Hha, .Dal],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Kaf],
    [.Alif, .Nun, .Ha],
    [.Mim, .Sad, .Ya, .Ba, .Ha, .Alif],
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ha, .Mim],
    [.Alif, .Nun],
    [.Mim, .Waw, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Sad, .Ba, .Hha],
    [.Alif, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Sad, .Ba, .Hha],
    [.Ba, .Qaf, .Ra, .Ya, .Ba]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 118 ∧ verseTotal .Arabic v0_80 = 4898 := ⟨rfl, rfl⟩

/-- 11:82 (Pym 57, 2629). -/
def v0_81 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ain, .Alif, .Lam, .Ya, .Ha, .Alif],
    [.Seen, .Alif, .Fa, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Mim, .Tta, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Hha, .Jim, .Alif, .Ra, .Ha],
    [.Mim, .Nun],
    [.Seen, .Jim, .Ya, .Lam],
    [.Mim, .Nun, .Dad, .Waw, .Dal]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 57 ∧ verseTotal .Arabic v0_81 = 2629 := ⟨rfl, rfl⟩

/-- 11:83 (Pym 31, 1799). -/
def v0_82 : VerseOf .Arabic := [
    [.Mim, .Seen, .Waw, .Mim, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Ha, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Ba, .Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 31 ∧ verseTotal .Arabic v0_82 = 1799 := ⟨rfl, rfl⟩

/-- 11:84 (Pym 110, 7002). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Mim, .Dal, .Ya, .Nun],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Shin, .Ain, .Ya, .Ba, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Qaf, .Sad, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Kaf, .Ya, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Alif, .Kaf, .Mim],
    [.Ba, .Kha, .Ya, .Ra],
    [.Waw, .Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Mim, .Hha, .Ya, .Tta]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 110 ∧ verseTotal .Arabic v0_83 = 7002 := ⟨rfl, rfl⟩

/-- 11:85 (Pym 74, 4722). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Waw, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Kaf, .Ya, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Kha, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Shin, .Ya, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Tha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 74 ∧ verseTotal .Arabic v0_84 = 4722 := ⟨rfl, rfl⟩

/-- 11:86 (Pym 42, 3504). -/
def v0_85 : VerseOf .Arabic := [
    [.Ba, .Qaf, .Ya, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Hha, .Fa, .Ya, .Zah]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 42 ∧ verseTotal .Arabic v0_85 = 3504 := ⟨rfl, rfl⟩

/-- 11:87 (Pym 82, 4759). -/
def v0_86 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Shin, .Ain, .Ya, .Ba],
    [.Alif, .Sad, .Lam, .Alif, .Ta, .Kaf],
    [.Ta, .Alif, .Mim, .Ra, .Kaf],
    [.Alif, .Nun],
    [.Nun, .Ta, .Ra, .Kaf],
    [.Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal],
    [.Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Alif, .Waw],
    [.Alif, .Nun],
    [.Nun, .Fa, .Ain, .Lam],
    [.Fa, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Nun, .Alif],
    [.Mim, .Alif],
    [.Nun, .Shin, .Alif, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Alif, .Nun, .Ta],
    [.Alif, .Lam, .Hha, .Lam, .Ya, .Mim],
    [.Alif, .Lam, .Ra, .Shin, .Ya, .Dal]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 82 ∧ verseTotal .Arabic v0_86 = 4759 := ⟨rfl, rfl⟩

/-- 11:88 (Pym 137, 7523). -/
def v0_87 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ya],
    [.Waw, .Ra, .Zay, .Qaf, .Nun, .Ya],
    [.Mim, .Nun, .Ha],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Alif, .Kha, .Alif, .Lam, .Fa, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Nun, .Ha, .Alif, .Kaf, .Mim],
    [.Ain, .Nun, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Sad, .Lam, .Alif, .Hha],
    [.Mim, .Alif],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta],
    [.Waw, .Mim, .Alif],
    [.Ta, .Waw, .Fa, .Ya, .Qaf, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Ta],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Alif, .Nun, .Ya, .Ba]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 137 ∧ verseTotal .Arabic v0_87 = 7523 := ⟨rfl, rfl⟩

/-- 11:89 (Pym 78, 3132). -/
def v0_88 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Jim, .Ra, .Mim, .Nun, .Kaf, .Mim],
    [.Shin, .Qaf, .Alif, .Qaf, .Ya],
    [.Alif, .Nun],
    [.Ya, .Sad, .Ya, .Ba, .Kaf, .Mim],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Alif, .Waw],
    [.Qaf, .Waw, .Mim],
    [.Ha, .Waw, .Dal],
    [.Alif, .Waw],
    [.Qaf, .Waw, .Mim],
    [.Sad, .Alif, .Lam, .Hha],
    [.Waw, .Mim, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Waw, .Tta],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ba, .Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 78 ∧ verseTotal .Arabic v0_88 = 3132 := ⟨rfl, rfl⟩

/-- 11:90 (Pym 37, 3558). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ta, .Waw, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ra, .Hha, .Ya, .Mim],
    [.Waw, .Dal, .Waw, .Dal]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 37 ∧ verseTotal .Arabic v0_89 = 3558 := ⟨rfl, rfl⟩

/-- 11:91 (Pym 79, 5022). -/
def v0_90 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Shin, .Ain, .Ya, .Ba],
    [.Mim, .Alif],
    [.Nun, .Fa, .Qaf, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Nun, .Ra, .Alif, .Kaf],
    [.Fa, .Ya, .Nun, .Alif],
    [.Dad, .Ain, .Ya, .Fa, .Alif],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Ra, .Ha, .Tta, .Kaf],
    [.Lam, .Ra, .Jim, .Mim, .Nun, .Alif, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ba, .Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 79 ∧ verseTotal .Arabic v0_90 = 5022 := ⟨rfl, rfl⟩

/-- 11:92 (Pym 65, 5428). -/
def v0_91 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ra, .Ha, .Tta, .Ya],
    [.Alif, .Ain, .Zay],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ta, .Kha, .Dhal, .Ta, .Mim, .Waw, .Ha],
    [.Waw, .Ra, .Alif, .Alif, .Kaf, .Mim],
    [.Zah, .Ha, .Ra, .Ya, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Mim, .Hha, .Ya, .Tta]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 65 ∧ verseTotal .Arabic v0_91 = 5428 := ⟨rfl, rfl⟩

/-- 11:93 (Pym 82, 5946). -/
def v0_92 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Kaf, .Alif, .Nun, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Ain, .Alif, .Mim, .Lam],
    [.Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Kha, .Zay, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ha, .Waw],
    [.Kaf, .Alif, .Dhal, .Ba],
    [.Waw, .Alif, .Ra, .Ta, .Qaf, .Ba, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Ra, .Qaf, .Ya, .Ba]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 82 ∧ verseTotal .Arabic v0_92 = 5946 := ⟨rfl, rfl⟩

/-- 11:94 (Pym 86, 6988). -/
def v0_93 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Nun, .Jim, .Ya, .Nun, .Alif],
    [.Shin, .Ain, .Ya, .Ba, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Ba, .Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Waw, .Alif, .Kha, .Dhal, .Ta],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Ya, .Hha, .Ha],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Jim, .Alif, .Tha, .Mim, .Ya, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 86 ∧ verseTotal .Arabic v0_93 = 6988 := ⟨rfl, rfl⟩

/-- 11:95 (Pym 37, 2634). -/
def v0_94 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ghain, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Ain, .Dal, .Alif],
    [.Lam, .Mim, .Dal, .Ya, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Ba, .Ain, .Dal, .Ta],
    [.Tha, .Mim, .Waw, .Dal]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 37 ∧ verseTotal .Arabic v0_94 = 2634 := ⟨rfl, rfl⟩

/-- 11:96 (Pym 31, 1321). -/
def v0_95 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 31 ∧ verseTotal .Arabic v0_95 = 1321 := ⟨rfl, rfl⟩

/-- 11:97 (Pym 44, 2955). -/
def v0_96 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Ya, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Alif, .Mim, .Ra],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ba, .Ra, .Shin, .Ya, .Dal]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 44 ∧ verseTotal .Arabic v0_96 = 2955 := ⟨rfl, rfl⟩

/-- 11:98 (Pym 46, 1772). -/
def v0_97 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Dal, .Mim],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Alif, .Waw, .Ra, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Waw, .Ra, .Dal],
    [.Alif, .Lam, .Mim, .Waw, .Ra, .Waw, .Dal]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 46 ∧ verseTotal .Arabic v0_97 = 1772 := ⟨rfl, rfl⟩

/-- 11:99 (Pym 42, 2438). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Lam, .Ain, .Nun, .Ha],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ba, .Ya, .Seen],
    [.Alif, .Lam, .Ra, .Fa, .Dal],
    [.Alif, .Lam, .Mim, .Ra, .Fa, .Waw, .Dal]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 42 ∧ verseTotal .Arabic v0_98 = 2438 := ⟨rfl, rfl⟩

/-- 11:100 (Pym 36, 1976). -/
def v0_99 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Nun, .Qaf, .Sad, .Ha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun, .Ha, .Alif],
    [.Qaf, .Alif, .Ya, .Mim],
    [.Waw, .Hha, .Sad, .Ya, .Dal]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 36 ∧ verseTotal .Arabic v0_99 = 1976 := ⟨rfl, rfl⟩

/-- 11:101 (Pym 94, 8521). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ta],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Zay, .Alif, .Dal, .Waw, .Ha, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Ta, .Ta, .Ba, .Ya, .Ba]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 94 ∧ verseTotal .Arabic v0_100 = 8521 := ⟨rfl, rfl⟩

/-- 11:102 (Pym 44, 7396). -/
def v0_101 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Kha, .Dhal],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Waw, .Ha, .Ya],
    [.Zah, .Alif, .Lam, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Kha, .Dhal, .Ha],
    [.Alif, .Lam, .Ya, .Mim],
    [.Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 44 ∧ verseTotal .Arabic v0_101 = 7396 := ⟨rfl, rfl⟩

/-- 11:103 (Pym 57, 5657). -/
def v0_102 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Mim, .Nun],
    [.Kha, .Alif, .Fa],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Mim, .Jim, .Mim, .Waw, .Ain],
    [.Lam, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Mim, .Shin, .Ha, .Waw, .Dal]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 57 ∧ verseTotal .Arabic v0_102 = 5657 := ⟨rfl, rfl⟩

/-- 11:104 (Pym 20, 1128). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Nun, .Waw, .Kha, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Lam, .Alif, .Jim, .Lam],
    [.Mim, .Ain, .Dal, .Waw, .Dal]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 20 ∧ verseTotal .Arabic v0_103 = 1128 := ⟨rfl, rfl⟩

/-- 11:105 (Pym 36, 2743). -/
def v0_104 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Alif, .Ta],
    [.Lam, .Alif],
    [.Ta, .Kaf, .Lam, .Mim],
    [.Nun, .Fa, .Seen],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Shin, .Qaf, .Ya],
    [.Waw, .Seen, .Ain, .Ya, .Dal]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 36 ∧ verseTotal .Arabic v0_104 = 2743 := ⟨rfl, rfl⟩

/-- 11:106 (Pym 37, 2661). -/
def v0_105 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Shin, .Qaf, .Waw, .Alif],
    [.Fa, .Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Zay, .Fa, .Ya, .Ra],
    [.Waw, .Shin, .Ha, .Ya, .Qaf]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 37 ∧ verseTotal .Arabic v0_105 = 2661 := ⟨rfl, rfl⟩

/-- 11:107 (Pym 57, 4200). -/
def v0_106 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Dal, .Alif, .Mim, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Ain, .Alif, .Lam],
    [.Lam, .Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 57 ∧ verseTotal .Arabic v0_106 = 4200 := ⟨rfl, rfl⟩

/-- 11:108 (Pym 75, 7430). -/
def v0_107 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Seen, .Ain, .Dal, .Waw, .Alif],
    [.Fa, .Fa, .Ya],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Dal, .Alif, .Mim, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ain, .Tta, .Alif, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Jim, .Dhal, .Waw, .Dhal]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 75 ∧ verseTotal .Arabic v0_107 = 7430 := ⟨rfl, rfl⟩

/-- 11:109 (Pym 77, 3683). -/
def v0_108 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf],
    [.Fa, .Ya],
    [.Mim, .Ra, .Ya, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal],
    [.Alif, .Ba, .Alif, .Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Waw, .Fa, .Waw, .Ha, .Mim],
    [.Nun, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Nun, .Qaf, .Waw, .Sad]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 77 ∧ verseTotal .Arabic v0_108 = 3683 := ⟨rfl, rfl⟩

/-- 11:110 (Pym 72, 5436). -/
def v0_109 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Alif, .Kha, .Ta, .Lam, .Fa],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Seen, .Ba, .Qaf, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Nun, .Ha],
    [.Mim, .Ra, .Ya, .Ba]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 72 ∧ verseTotal .Arabic v0_109 = 5436 := ⟨rfl, rfl⟩

/-- 11:111 (Pym 43, 1936). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Lam, .Alif],
    [.Lam, .Mim, .Alif],
    [.Lam, .Ya, .Waw, .Fa, .Ya, .Nun, .Ha, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 43 ∧ verseTotal .Arabic v0_110 = 1936 := ⟨rfl, rfl⟩

/-- 11:112 (Pym 46, 4462). -/
def v0_111 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Qaf, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ta],
    [.Waw, .Mim, .Nun],
    [.Ta, .Alif, .Ba],
    [.Mim, .Ain, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ghain, .Waw, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 46 ∧ verseTotal .Arabic v0_111 = 4462 := ⟨rfl, rfl⟩

/-- 11:113 (Pym 66, 5304). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Ra, .Kaf, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Fa, .Ta, .Mim, .Seen, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 66 ∧ verseTotal .Arabic v0_112 = 5304 := ⟨rfl, rfl⟩

/-- 11:114 (Pym 68, 5806). -/
def v0_113 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Tta, .Ra, .Fa, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Zay, .Lam, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Alif, .Ta],
    [.Ya, .Dhal, .Ha, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Dhal, .Lam, .Kaf],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Lam, .Dhal, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 68 ∧ verseTotal .Arabic v0_113 = 5806 := ⟨rfl, rfl⟩

/-- 11:115 (Pym 29, 1870). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Ba, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ya, .Ain],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 29 ∧ verseTotal .Arabic v0_114 = 1870 := ⟨rfl, rfl⟩

/-- 11:116 (Pym 110, 6757). -/
def v0_115 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Alif, .Waw, .Lam, .Waw],
    [.Ba, .Qaf, .Ya, .Ha],
    [.Ya, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Fa, .Seen, .Alif, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Mim, .Nun],
    [.Alif, .Nun, .Jim, .Ya, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ra, .Fa, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 110 ∧ verseTotal .Arabic v0_115 = 6757 := ⟨rfl, rfl⟩

/-- 11:117 (Pym 35, 2020). -/
def v0_116 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ya, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Ba, .Zah, .Lam, .Mim],
    [.Waw, .Alif, .Ha, .Lam, .Ha, .Alif],
    [.Mim, .Sad, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 35 ∧ verseTotal .Arabic v0_116 = 2020 := ⟨rfl, rfl⟩

/-- 11:118 (Pym 42, 2262). -/
def v0_117 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Alif, .Lam, .Waw, .Nun],
    [.Mim, .Kha, .Ta, .Lam, .Fa, .Ya, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 42 ∧ verseTotal .Arabic v0_117 = 2262 := ⟨rfl, rfl⟩

/-- 11:119 (Pym 61, 4067). -/
def v0_118 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Lam, .Dhal, .Lam, .Kaf],
    [.Kha, .Lam, .Qaf, .Ha, .Mim],
    [.Waw, .Ta, .Mim, .Ta],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif, .Mim, .Lam, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 61 ∧ verseTotal .Arabic v0_118 = 4067 := ⟨rfl, rfl⟩

/-- 11:120 (Pym 69, 5193). -/
def v0_119 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam, .Alif],
    [.Nun, .Qaf, .Sad],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Mim, .Alif],
    [.Nun, .Tha, .Ba, .Ta],
    [.Ba, .Ha],
    [.Fa, .Waw, .Alif, .Dal, .Kaf],
    [.Waw, .Jim, .Alif, .Alif, .Kaf],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Mim, .Waw, .Ain, .Zah, .Ha],
    [.Waw, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 69 ∧ verseTotal .Arabic v0_119 = 5193 := ⟨rfl, rfl⟩

/-- 11:121 (Pym 41, 2227). -/
def v0_120 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Kaf, .Alif, .Nun, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Alif],
    [.Ain, .Alif, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 41 ∧ verseTotal .Arabic v0_120 = 2227 := ⟨rfl, rfl⟩

/-- 11:122 (Pym 18, 3262). -/
def v0_121 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ta, .Zah, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun, .Ta, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 18 ∧ verseTotal .Arabic v0_121 = 3262 := ⟨rfl, rfl⟩

/-- 11:123 (Pym 73, 6150). -/
def v0_122 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Ghain, .Ya, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ya, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Kaf, .Lam, .Ha],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Ha],
    [.Waw, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 73 ∧ verseTotal .Arabic v0_122 = 6150 := ⟨rfl, rfl⟩
