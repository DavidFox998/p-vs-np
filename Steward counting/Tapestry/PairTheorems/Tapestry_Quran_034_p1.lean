/-!
# The Tapestry — Quran 034, part 1 of 1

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


/-- 34:1 (Pym 86, 5569). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 86 ∧ verseTotal .Arabic v0_0 = 5569 := ⟨rfl, rfl⟩

/-- 34:2 (Pym 68, 4728). -/
def v0_1 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ya, .Lam, .Jim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Ra, .Jim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 68 ∧ verseTotal .Arabic v0_1 = 4728 := ⟨rfl, rfl⟩

/-- 34:3 (Pym 123, 11504). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Qaf, .Lam],
    [.Ba, .Lam, .Ya],
    [.Waw, .Ra, .Ba, .Ya],
    [.Lam, .Ta, .Alif, .Ta, .Ya, .Nun, .Kaf, .Mim],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Lam, .Alif],
    [.Ya, .Ain, .Zay, .Ba],
    [.Ain, .Nun, .Ha],
    [.Mim, .Tha, .Qaf, .Alif, .Lam],
    [.Dhal, .Ra, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Alif, .Sad, .Ghain, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 123 ∧ verseTotal .Arabic v0_2 = 11504 := ⟨rfl, rfl⟩

/-- 34:4 (Pym 50, 3713). -/
def v0_3 : VerseOf .Arabic := [
    [.Lam, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Ra, .Zay, .Qaf],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 50 ∧ verseTotal .Arabic v0_3 = 3713 := ⟨rfl, rfl⟩

/-- 34:5 (Pym 46, 2964). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Seen, .Ain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Mim, .Ain, .Alif, .Jim, .Zay, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ra, .Jim, .Zay],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 46 ∧ verseTotal .Arabic v0_4 = 2964 := ⟨rfl, rfl⟩

/-- 34:6 (Pym 66, 3548). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ra, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 66 ∧ verseTotal .Arabic v0_5 = 3548 := ⟨rfl, rfl⟩

/-- 34:7 (Pym 61, 4397). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ha, .Lam],
    [.Nun, .Dal, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ra, .Jim, .Lam],
    [.Ya, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Zay, .Qaf, .Ta, .Mim],
    [.Kaf, .Lam],
    [.Mim, .Mim, .Zay, .Qaf],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Fa, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Jim, .Dal, .Ya, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 61 ∧ verseTotal .Arabic v0_6 = 4397 := ⟨rfl, rfl⟩

/-- 34:8 (Pym 66, 5460). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Alif, .Mim],
    [.Ba, .Ha],
    [.Jim, .Nun, .Ha],
    [.Ba, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Dad, .Lam, .Alif, .Lam],
    [.Alif, .Lam, .Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 66 ∧ verseTotal .Arabic v0_7 = 5460 := ⟨rfl, rfl⟩

/-- 34:9 (Pym 105, 6876). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun],
    [.Nun, .Shin, .Alif],
    [.Nun, .Kha, .Seen, .Fa],
    [.Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Waw],
    [.Nun, .Seen, .Qaf, .Tta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Kaf, .Seen, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Kaf, .Lam],
    [.Ain, .Ba, .Dal],
    [.Mim, .Nun, .Ya, .Ba]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 105 ∧ verseTotal .Arabic v0_8 = 6876 := ⟨rfl, rfl⟩

/-- 34:10 (Pym 53, 2242). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Mim, .Nun, .Alif],
    [.Fa, .Dad, .Lam, .Alif],
    [.Ya, .Alif],
    [.Jim, .Ba, .Alif, .Lam],
    [.Alif, .Waw, .Ba, .Ya],
    [.Mim, .Ain, .Ha],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ra],
    [.Waw, .Alif, .Lam, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Dal]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 53 ∧ verseTotal .Arabic v0_9 = 2242 := ⟨rfl, rfl⟩

/-- 34:11 (Pym 51, 3637). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Ain, .Mim, .Lam],
    [.Seen, .Alif, .Ba, .Ghain, .Alif, .Ta],
    [.Waw, .Qaf, .Dal, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Ra, .Dal],
    [.Waw, .Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Alif, .Nun, .Ya],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 51 ∧ verseTotal .Arabic v0_10 = 3637 := ⟨rfl, rfl⟩

/-- 34:12 (Pym 107, 8602). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Lam, .Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Ghain, .Dal, .Waw, .Ha, .Alif],
    [.Shin, .Ha, .Ra],
    [.Waw, .Ra, .Waw, .Alif, .Hha, .Ha, .Alif],
    [.Shin, .Ha, .Ra],
    [.Waw, .Alif, .Seen, .Lam, .Nun, .Alif],
    [.Lam, .Ha],
    [.Ain, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Tta, .Ra],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Mim, .Nun],
    [.Ya, .Ain, .Mim, .Lam],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Ra, .Ba, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Zay, .Ghain],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Nun, .Dhal, .Qaf, .Ha],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 107 ∧ verseTotal .Arabic v0_11 = 8602 := ⟨rfl, rfl⟩

/-- 34:13 (Pym 87, 4754). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Mim, .Hha, .Alif, .Ra, .Ya, .Ba],
    [.Waw, .Ta, .Mim, .Alif, .Tha, .Ya, .Lam],
    [.Waw, .Jim, .Fa, .Alif, .Nun],
    [.Kaf, .Alif, .Lam, .Jim, .Waw, .Alif, .Ba],
    [.Waw, .Qaf, .Dal, .Waw, .Ra],
    [.Ra, .Alif, .Seen, .Ya, .Alif, .Ta],
    [.Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Shin, .Kaf, .Ra, .Alif],
    [.Waw, .Qaf, .Lam, .Ya, .Lam],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Alif, .Lam, .Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 87 ∧ verseTotal .Arabic v0_12 = 4754 := ⟨rfl, rfl⟩

/-- 34:14 (Pym 109, 9389). -/
def v0_13 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Qaf, .Dad, .Ya, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Mim, .Alif],
    [.Dal, .Lam, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Waw, .Ta, .Ha],
    [.Alif, .Lam, .Alif],
    [.Dal, .Alif, .Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ta, .Alif, .Kaf, .Lam],
    [.Mim, .Nun, .Seen, .Alif, .Ta, .Ha],
    [.Fa, .Lam, .Mim, .Alif],
    [.Kha, .Ra],
    [.Ta, .Ba, .Ya, .Nun, .Ta],
    [.Alif, .Lam, .Jim, .Nun],
    [.Alif, .Nun],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Mim, .Alif],
    [.Lam, .Ba, .Tha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 109 ∧ verseTotal .Arabic v0_13 = 9389 := ⟨rfl, rfl⟩

/-- 34:15 (Pym 74, 4576). -/
def v0_14 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Seen, .Ba, .Alif],
    [.Fa, .Ya],
    [.Mim, .Seen, .Kaf, .Nun, .Ha, .Mim],
    [.Alif, .Ya, .Ha],
    [.Jim, .Nun, .Ta, .Alif, .Nun],
    [.Ain, .Nun],
    [.Ya, .Mim, .Ya, .Nun],
    [.Waw, .Shin, .Mim, .Alif, .Lam],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ra, .Zay, .Qaf],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Shin, .Kaf, .Ra, .Waw, .Alif],
    [.Lam, .Ha],
    [.Ba, .Lam, .Dal, .Ha],
    [.Tta, .Ya, .Ba, .Ha],
    [.Waw, .Ra, .Ba],
    [.Ghain, .Fa, .Waw, .Ra]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 74 ∧ verseTotal .Arabic v0_14 = 4576 := ⟨rfl, rfl⟩

/-- 34:16 (Pym 75, 6532). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Ya, .Lam],
    [.Alif, .Lam, .Ain, .Ra, .Mim],
    [.Waw, .Ba, .Dal, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Jim, .Nun, .Ta, .Ya, .Ha, .Mim],
    [.Jim, .Nun, .Ta, .Ya, .Nun],
    [.Dhal, .Waw, .Alif, .Ta, .Ya],
    [.Alif, .Kaf, .Lam],
    [.Kha, .Mim, .Tta],
    [.Waw, .Alif, .Tha, .Lam],
    [.Waw, .Shin, .Ya, .Alif],
    [.Mim, .Nun],
    [.Seen, .Dal, .Ra],
    [.Qaf, .Lam, .Ya, .Lam]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 75 ∧ verseTotal .Arabic v0_15 = 6532 := ⟨rfl, rfl⟩

/-- 34:17 (Pym 35, 1697). -/
def v0_16 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Ha, .Lam],
    [.Nun, .Jim, .Alif, .Zay, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Kaf, .Fa, .Waw, .Ra]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 35 ∧ verseTotal .Arabic v0_16 = 1697 := ⟨rfl, rfl⟩

/-- 34:18 (Pym 82, 4330). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ba, .Alif, .Ra, .Kaf, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Qaf, .Ra, .Ya],
    [.Zah, .Alif, .Ha, .Ra, .Ha],
    [.Waw, .Qaf, .Dal, .Ra, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Seen, .Ya, .Ra],
    [.Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Ya, .Alif, .Lam, .Ya],
    [.Waw, .Alif, .Ya, .Alif, .Mim, .Alif],
    [.Alif, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 82 ∧ verseTotal .Arabic v0_17 = 4330 := ⟨rfl, rfl⟩

/-- 34:19 (Pym 87, 5743). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ba, .Alif, .Ain, .Dal],
    [.Ba, .Ya, .Nun],
    [.Alif, .Seen, .Fa, .Alif, .Ra, .Nun, .Alif],
    [.Waw, .Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Hha, .Alif, .Dal, .Ya, .Tha],
    [.Waw, .Mim, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Mim, .Mim, .Zay, .Qaf],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Kaf, .Lam],
    [.Sad, .Ba, .Alif, .Ra],
    [.Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 87 ∧ verseTotal .Arabic v0_18 = 5743 := ⟨rfl, rfl⟩

/-- 34:20 (Pym 45, 2851). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Sad, .Dal, .Qaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Zah, .Nun, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Ha],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 45 ∧ verseTotal .Arabic v0_19 = 2851 := ⟨rfl, rfl⟩

/-- 34:21 (Pym 70, 4179). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Lam, .Nun, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Mim, .Mim, .Nun],
    [.Ha, .Waw],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Waw, .Ra, .Ba, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Hha, .Fa, .Ya, .Zah]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 70 ∧ verseTotal .Arabic v0_20 = 4179 := ⟨rfl, rfl⟩

/-- 34:22 (Pym 93, 7617). -/
def v0_21 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zay, .Ain, .Mim, .Ta, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Mim, .Tha, .Qaf, .Alif, .Lam],
    [.Dhal, .Ra, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Shin, .Ra, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Zah, .Ha, .Ya, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 93 ∧ verseTotal .Arabic v0_21 = 7617 := ⟨rfl, rfl⟩

/-- 34:23 (Pym 85, 5742). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Shin, .Fa, .Alif, .Ain, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Alif, .Lam, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Dhal, .Nun],
    [.Lam, .Ha],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Zay, .Ain],
    [.Ain, .Nun],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 85 ∧ verseTotal .Arabic v0_22 = 5742 := ⟨rfl, rfl⟩

/-- 34:24 (Pym 62, 3816). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Ya, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Waw],
    [.Alif, .Ya, .Alif, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Ya],
    [.Ha, .Dal, .Ya],
    [.Alif, .Waw],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 62 ∧ verseTotal .Arabic v0_23 = 3816 := ⟨rfl, rfl⟩

/-- 34:25 (Pym 35, 1999). -/
def v0_24 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Nun],
    [.Ain, .Mim, .Alif],
    [.Alif, .Jim, .Ra, .Mim, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Seen, .Alif, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 35 ∧ verseTotal .Arabic v0_24 = 1999 := ⟨rfl, rfl⟩

/-- 34:26 (Pym 46, 2629). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Jim, .Mim, .Ain],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Tha, .Mim],
    [.Ya, .Fa, .Ta, .Hha],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Fa, .Ta, .Alif, .Hha],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 46 ∧ verseTotal .Arabic v0_25 = 2629 := ⟨rfl, rfl⟩

/-- 34:27 (Pym 48, 2690). -/
def v0_26 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Waw, .Nun, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Lam, .Hha, .Qaf, .Ta, .Mim],
    [.Ba, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Kaf, .Lam, .Alif],
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 48 ∧ verseTotal .Arabic v0_26 = 2690 := ⟨rfl, rfl⟩

/-- 34:28 (Pym 54, 3404). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Fa, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Shin, .Ya, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 54 ∧ verseTotal .Arabic v0_27 = 3404 := ⟨rfl, rfl⟩

/-- 34:29 (Pym 30, 2291). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 30 ∧ verseTotal .Arabic v0_28 = 2291 := ⟨rfl, rfl⟩

/-- 34:30 (Pym 41, 3507). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Ya, .Ain, .Alif, .Dal],
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ta, .Seen, .Ta, .Alif, .Kha, .Ra, .Waw, .Nun],
    [.Ain, .Nun, .Ha],
    [.Seen, .Alif, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Qaf, .Dal, .Mim, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 41 ∧ verseTotal .Arabic v0_29 = 3507 := ⟨rfl, rfl⟩

/-- 34:31 (Pym 143, 13492). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Nun],
    [.Nun, .Waw, .Mim, .Nun],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Lam, .Waw],
    [.Ta, .Ra, .Ya],
    [.Alif, .Dhal],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Waw, .Qaf, .Waw, .Fa, .Waw, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 143 ∧ verseTotal .Arabic v0_30 = 13492 := ⟨rfl, rfl⟩

/-- 34:32 (Pym 69, 6065). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Alif],
    [.Alif, .Nun, .Hha, .Nun],
    [.Sad, .Dal, .Dal, .Nun, .Alif, .Kaf, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ba, .Lam],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 69 ∧ verseTotal .Arabic v0_31 = 6065 := ⟨rfl, rfl⟩

/-- 34:33 (Pym 160, 11334). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Ba, .Lam],
    [.Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Dhal],
    [.Ta, .Alif, .Mim, .Ra, .Waw, .Nun, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Nun, .Jim, .Ain, .Lam],
    [.Lam, .Ha],
    [.Alif, .Nun, .Dal, .Alif, .Dal, .Alif],
    [.Waw, .Alif, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Dal, .Alif, .Mim, .Ha],
    [.Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ghain, .Lam, .Alif, .Lam],
    [.Fa, .Ya],
    [.Alif, .Ain, .Nun, .Alif, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ha, .Lam],
    [.Ya, .Jim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 160 ∧ verseTotal .Arabic v0_32 = 11334 := ⟨rfl, rfl⟩

/-- 34:34 (Pym 54, 3929). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Ta, .Ra, .Fa, .Waw, .Ha, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta, .Mim],
    [.Ba, .Ha],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 54 ∧ verseTotal .Arabic v0_33 = 3929 := ⟨rfl, rfl⟩

/-- 34:35 (Pym 39, 2130). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Hha, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Alif],
    [.Waw, .Alif, .Waw, .Lam, .Alif, .Dal, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Ain, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 39 ∧ verseTotal .Arabic v0_34 = 2130 := ⟨rfl, rfl⟩

/-- 34:36 (Pym 49, 2770). -/
def v0_35 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 49 ∧ verseTotal .Arabic v0_35 = 2770 := ⟨rfl, rfl⟩

/-- 34:37 (Pym 100, 5725). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Ta, .Ya],
    [.Ta, .Qaf, .Ra, .Ba, .Kaf, .Mim],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Zay, .Lam, .Fa, .Ya],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Dad, .Ain, .Fa],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ghain, .Ra, .Fa, .Alif, .Ta],
    [.Alif, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 100 ∧ verseTotal .Arabic v0_36 = 5725 := ⟨rfl, rfl⟩

/-- 34:38 (Pym 45, 3792). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Mim, .Ain, .Alif, .Jim, .Zay, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 45 ∧ verseTotal .Arabic v0_37 = 3792 := ⟨rfl, rfl⟩

/-- 34:39 (Pym 73, 4932). -/
def v0_38 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Ta, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ha, .Waw],
    [.Ya, .Kha, .Lam, .Fa, .Ha],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ra, .Alif, .Zay, .Qaf, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 73 ∧ verseTotal .Arabic v0_38 = 4932 := ⟨rfl, rfl⟩

/-- 34:40 (Pym 51, 1937). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Tha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Ya, .Alif, .Kaf, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 51 ∧ verseTotal .Arabic v0_39 = 1937 := ⟨rfl, rfl⟩

/-- 34:41 (Pym 58, 2363). -/
def v0_40 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Waw, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha, .Mim],
    [.Ba, .Lam],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Ba, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 58 ∧ verseTotal .Arabic v0_40 = 2363 := ⟨rfl, rfl⟩

/-- 34:42 (Pym 77, 9365). -/
def v0_41 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Nun, .Fa, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Dad, .Ra, .Alif],
    [.Waw, .Nun, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 77 ∧ verseTotal .Arabic v0_41 = 9365 := ⟨rfl, rfl⟩

/-- 34:43 (Pym 130, 8993). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Lam],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Sad, .Dal, .Kaf, .Mim],
    [.Ain, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ain, .Ba, .Dal],
    [.Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Fa, .Kaf],
    [.Mim, .Fa, .Ta, .Ra, .Ya],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Hha, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 130 ∧ verseTotal .Arabic v0_42 = 8993 := ⟨rfl, rfl⟩

/-- 34:44 (Pym 47, 3079). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kaf, .Ta, .Ba],
    [.Ya, .Dal, .Ra, .Seen, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Nun, .Dhal, .Ya, .Ra]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 47 ∧ verseTotal .Arabic v0_43 = 3079 := ⟨rfl, rfl⟩

/-- 34:45 (Pym 59, 5681). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ba, .Lam, .Ghain, .Waw, .Alif],
    [.Mim, .Ain, .Shin, .Alif, .Ra],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ra, .Seen, .Lam, .Ya],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Nun, .Kaf, .Ya, .Ra]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 59 ∧ verseTotal .Arabic v0_44 = 5681 := ⟨rfl, rfl⟩

/-- 34:46 (Pym 89, 7169). -/
def v0_45 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Ain, .Zah, .Kaf, .Mim],
    [.Ba, .Waw, .Alif, .Hha, .Dal, .Ha],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Mim, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Mim, .Tha, .Nun, .Ya],
    [.Waw, .Fa, .Ra, .Alif, .Dal, .Ya],
    [.Tha, .Mim],
    [.Ta, .Ta, .Fa, .Kaf, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ba, .Sad, .Alif, .Hha, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Jim, .Nun, .Ha],
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 89 ∧ verseTotal .Arabic v0_45 = 7169 := ⟨rfl, rfl⟩

/-- 34:47 (Pym 52, 2477). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Seen, .Alif, .Lam, .Ta, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Fa, .Ha, .Waw],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 52 ∧ verseTotal .Arabic v0_46 = 2477 := ⟨rfl, rfl⟩

/-- 34:48 (Pym 26, 2614). -/
def v0_47 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ya, .Qaf, .Dhal, .Fa],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Ain, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Waw, .Ba]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 26 ∧ verseTotal .Arabic v0_47 = 2614 := ⟨rfl, rfl⟩

/-- 34:49 (Pym 29, 561). -/
def v0_48 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ba, .Dal, .Ya],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Ya, .Dal]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 29 ∧ verseTotal .Arabic v0_48 = 561 := ⟨rfl, rfl⟩

/-- 34:50 (Pym 57, 4589). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Dad, .Lam, .Lam, .Ta],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Alif, .Dad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ya],
    [.Waw, .Alif, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Ya, .Ta],
    [.Fa, .Ba, .Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Qaf, .Ra, .Ya, .Ba]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 57 ∧ verseTotal .Arabic v0_49 = 4589 := ⟨rfl, rfl⟩

/-- 34:51 (Pym 35, 3941). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ta, .Ra, .Ya],
    [.Alif, .Dhal],
    [.Fa, .Zay, .Ain, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Fa, .Waw, .Ta],
    [.Waw, .Alif, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Qaf, .Ra, .Ya, .Ba]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 35 ∧ verseTotal .Arabic v0_50 = 3941 := ⟨rfl, rfl⟩

/-- 34:52 (Pym 36, 1460). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Waw, .Alif, .Nun, .Ya],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ta, .Nun, .Alif, .Waw, .Shin],
    [.Mim, .Nun],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 36 ∧ verseTotal .Arabic v0_51 = 1460 := ⟨rfl, rfl⟩

/-- 34:53 (Pym 38, 2930). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Ya, .Qaf, .Dhal, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Mim, .Nun],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 38 ∧ verseTotal .Arabic v0_52 = 2930 := ⟨rfl, rfl⟩

/-- 34:54 (Pym 57, 2769). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Hha, .Ya, .Lam],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Ba, .Ya, .Nun],
    [.Mim, .Alif],
    [.Ya, .Shin, .Ta, .Ha, .Waw, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Fa, .Ain, .Lam],
    [.Ba, .Alif, .Shin, .Ya, .Alif, .Ain, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Ra, .Ya, .Ba]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 57 ∧ verseTotal .Arabic v0_53 = 2769 := ⟨rfl, rfl⟩
