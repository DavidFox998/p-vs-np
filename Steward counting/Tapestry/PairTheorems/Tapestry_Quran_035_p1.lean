/-!
# The Tapestry — Quran 035, part 1 of 1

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


/-- 35:1 (Pym 119, 7500). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Fa, .Alif, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Alif, .Ain, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ra, .Seen, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Jim, .Nun, .Hha, .Ha],
    [.Mim, .Tha, .Nun, .Ya],
    [.Waw, .Tha, .Lam, .Alif, .Tha],
    [.Waw, .Ra, .Ba, .Alif, .Ain],
    [.Ya, .Zay, .Ya, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 119 ∧ verseTotal .Arabic v0_0 = 7500 := ⟨rfl, rfl⟩

/-- 35:2 (Pym 68, 2501). -/
def v0_1 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Fa, .Ta, .Hha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ha],
    [.Fa, .Lam, .Alif],
    [.Mim, .Mim, .Seen, .Kaf],
    [.Lam, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Mim, .Seen, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Mim, .Ra, .Seen, .Lam],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 68 ∧ verseTotal .Arabic v0_1 = 2501 := ⟨rfl, rfl⟩

/-- 35:3 (Pym 85, 6477). -/
def v0_2 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ha, .Lam],
    [.Mim, .Nun],
    [.Kha, .Alif, .Lam, .Qaf],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ta, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 85 ∧ verseTotal .Arabic v0_2 = 6477 := ⟨rfl, rfl⟩

/-- 35:4 (Pym 43, 3717). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Kaf],
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 43 ∧ verseTotal .Arabic v0_3 = 3717 := ⟨rfl, rfl⟩

/-- 35:5 (Pym 63, 5309). -/
def v0_4 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ghain, .Ra, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ghain, .Ra, .Nun, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ghain, .Ra, .Waw, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 63 ∧ verseTotal .Arabic v0_4 = 5309 := ⟨rfl, rfl⟩

/-- 35:6 (Pym 58, 3385). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw],
    [.Fa, .Alif, .Ta, .Kha, .Dhal, .Waw, .Ha],
    [.Ain, .Dal, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Dal, .Ain, .Waw],
    [.Hha, .Zay, .Ba, .Ha],
    [.Lam, .Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 58 ∧ verseTotal .Arabic v0_5 = 3385 := ⟨rfl, rfl⟩

/-- 35:7 (Pym 62, 5715). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Alif, .Jim, .Ra],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 62 ∧ verseTotal .Arabic v0_6 = 5715 := ⟨rfl, rfl⟩

/-- 35:8 (Pym 91, 5604). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Zay, .Ya, .Nun],
    [.Lam, .Ha],
    [.Seen, .Waw, .Alif],
    [.Ain, .Mim, .Lam, .Ha],
    [.Fa, .Ra, .Alif, .Ha],
    [.Hha, .Seen, .Nun, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dad, .Lam],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Ha, .Ba],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Seen, .Ra, .Alif, .Ta],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Sad, .Nun, .Ain, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 91 ∧ verseTotal .Arabic v0_7 = 5604 := ⟨rfl, rfl⟩

/-- 35:9 (Pym 76, 6523). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Fa, .Ta, .Tha, .Ya, .Ra],
    [.Seen, .Hha, .Alif, .Ba, .Alif],
    [.Fa, .Seen, .Qaf, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ba, .Lam, .Dal],
    [.Mim, .Ya, .Ta],
    [.Fa, .Alif, .Hha, .Ya, .Ya, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Nun, .Shin, .Waw, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 76 ∧ verseTotal .Arabic v0_8 = 6523 := ⟨rfl, rfl⟩

/-- 35:10 (Pym 108, 5338). -/
def v0_9 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Fa, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ya, .Sad, .Ain, .Dal],
    [.Alif, .Lam, .Kaf, .Lam, .Mim],
    [.Alif, .Lam, .Tta, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Ain, .Mim, .Lam],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha],
    [.Ya, .Ra, .Fa, .Ain, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Mim, .Kaf, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Waw, .Mim, .Kaf, .Ra],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Waw],
    [.Ya, .Ba, .Waw, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 108 ∧ verseTotal .Arabic v0_9 = 5338 := ⟨rfl, rfl⟩

/-- 35:11 (Pym 115, 9014). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ta, .Ra, .Alif, .Ba],
    [.Tha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ta, .Hha, .Mim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Nun, .Tha, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dad, .Ain],
    [.Alif, .Lam, .Alif],
    [.Ba, .Ain, .Lam, .Mim, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Ra],
    [.Mim, .Nun],
    [.Mim, .Ain, .Mim, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Qaf, .Sad],
    [.Mim, .Nun],
    [.Ain, .Mim, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 115 ∧ verseTotal .Arabic v0_10 = 9014 := ⟨rfl, rfl⟩

/-- 35:12 (Pym 127, 14380). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra, .Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ain, .Dhal, .Ba],
    [.Fa, .Ra, .Alif, .Ta],
    [.Seen, .Alif, .Ya, .Ghain],
    [.Shin, .Ra, .Alif, .Ba, .Ha],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Mim, .Lam, .Hha],
    [.Alif, .Jim, .Alif, .Jim],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Lam],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Lam, .Hha, .Mim, .Alif],
    [.Tta, .Ra, .Ya, .Alif],
    [.Waw, .Ta, .Seen, .Ta, .Kha, .Ra, .Jim, .Waw, .Nun],
    [.Hha, .Lam, .Ya, .Ha],
    [.Ta, .Lam, .Ba, .Seen, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Fa, .Ya, .Ha],
    [.Mim, .Waw, .Alif, .Kha, .Ra],
    [.Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 127 ∧ verseTotal .Arabic v0_11 = 14380 := ⟨rfl, rfl⟩

/-- 35:13 (Pym 115, 6623). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ya, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Seen, .Kha, .Ra],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Kaf, .Lam],
    [.Ya, .Jim, .Ra, .Ya],
    [.Lam, .Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Tta, .Mim, .Ya, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 115 ∧ verseTotal .Arabic v0_12 = 6623 := ⟨rfl, rfl⟩

/-- 35:14 (Pym 81, 4462). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Alif],
    [.Dal, .Ain, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Lam, .Waw],
    [.Seen, .Mim, .Ain, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Seen, .Ta, .Jim, .Alif, .Ba, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Shin, .Ra, .Kaf, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Ba, .Ya, .Kaf],
    [.Mim, .Tha, .Lam],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 81 ∧ verseTotal .Arabic v0_13 = 4462 := ⟨rfl, rfl⟩

/-- 35:15 (Pym 47, 2448). -/
def v0_14 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Fa, .Qaf, .Ra, .Alif, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 47 ∧ verseTotal .Arabic v0_14 = 2448 := ⟨rfl, rfl⟩

/-- 35:16 (Pym 23, 2309). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Dhal, .Ha, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Alif, .Ta],
    [.Ba, .Kha, .Lam, .Qaf],
    [.Jim, .Dal, .Ya, .Dal]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 23 ∧ verseTotal .Arabic v0_15 = 2309 := ⟨rfl, rfl⟩

/-- 35:17 (Pym 18, 1069). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 18 ∧ verseTotal .Arabic v0_16 = 1069 := ⟨rfl, rfl⟩

/-- 35:18 (Pym 138, 11533). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Zay, .Ra],
    [.Waw, .Alif, .Zay, .Ra, .Ha],
    [.Waw, .Zay, .Ra],
    [.Alif, .Kha, .Ra, .Ya],
    [.Waw, .Alif, .Nun],
    [.Ta, .Dal, .Ain],
    [.Mim, .Tha, .Qaf, .Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Hha, .Mim, .Lam, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ya, .Hha, .Mim, .Lam],
    [.Mim, .Nun, .Ha],
    [.Shin, .Ya, .Alif],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Dhal, .Alif],
    [.Qaf, .Ra, .Ba, .Ya],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Shin, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ta, .Zay, .Kaf, .Ya],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ta, .Zay, .Kaf, .Ya],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 138 ∧ verseTotal .Arabic v0_17 = 11533 := ⟨rfl, rfl⟩

/-- 35:19 (Pym 21, 1024). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 21 ∧ verseTotal .Arabic v0_18 = 1024 := ⟨rfl, rfl⟩

/-- 35:20 (Pym 18, 1763). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Nun, .Waw, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 18 ∧ verseTotal .Arabic v0_19 = 1763 := ⟨rfl, rfl⟩

/-- 35:21 (Pym 16, 1480). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Lam],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Hha, .Ra, .Waw, .Ra]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 16 ∧ verseTotal .Arabic v0_20 = 1480 := ⟨rfl, rfl⟩

/-- 35:22 (Pym 62, 3029). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Alif, .Hha, .Ya, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Alif, .Ta],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Mim, .Ain],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Mim, .Seen, .Mim, .Ain],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ba, .Waw, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 62 ∧ verseTotal .Arabic v0_21 = 3029 := ⟨rfl, rfl⟩

/-- 35:23 (Pym 12, 1494). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Alif],
    [.Nun, .Dhal, .Ya, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 12 ∧ verseTotal .Arabic v0_22 = 1494 := ⟨rfl, rfl⟩

/-- 35:24 (Pym 48, 3947). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Shin, .Ya, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif],
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Kha, .Lam, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Nun, .Dhal, .Ya, .Ra]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 48 ∧ verseTotal .Arabic v0_23 = 3947 := ⟨rfl, rfl⟩

/-- 35:25 (Pym 67, 5101). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Kaf],
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Ba, .Alif, .Lam, .Zay, .Ba, .Ra],
    [.Waw, .Ba, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Nun, .Ya, .Ra]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 67 ∧ verseTotal .Arabic v0_24 = 5101 := ⟨rfl, rfl⟩

/-- 35:26 (Pym 27, 3880). -/
def v0_25 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Kha, .Dhal, .Ta],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Nun, .Kaf, .Ya, .Ra]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 27 ∧ verseTotal .Arabic v0_25 = 3880 := ⟨rfl, rfl⟩

/-- 35:27 (Pym 94, 8244). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Tha, .Mim, .Ra, .Alif, .Ta],
    [.Mim, .Kha, .Ta, .Lam, .Fa, .Alif],
    [.Alif, .Lam, .Waw, .Alif, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Jim, .Dal, .Dal],
    [.Ba, .Ya, .Dad],
    [.Waw, .Hha, .Mim, .Ra],
    [.Mim, .Kha, .Ta, .Lam, .Fa],
    [.Alif, .Lam, .Waw, .Alif, .Nun, .Ha, .Alif],
    [.Waw, .Ghain, .Ra, .Alif, .Ba, .Ya, .Ba],
    [.Seen, .Waw, .Dal]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 94 ∧ verseTotal .Arabic v0_26 = 8244 := ⟨rfl, rfl⟩

/-- 35:28 (Pym 78, 5420). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Dal, .Waw, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Mim, .Kha, .Ta, .Lam, .Fa],
    [.Alif, .Lam, .Waw, .Alif, .Nun, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Kha, .Shin, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Ain, .Lam, .Mim, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Ghain, .Fa, .Waw, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 78 ∧ verseTotal .Arabic v0_27 = 5420 := ⟨rfl, rfl⟩

/-- 35:29 (Pym 76, 4866). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Lam, .Waw, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Seen, .Ra, .Alif],
    [.Waw, .Ain, .Lam, .Alif, .Nun, .Ya, .Ha],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Ta, .Jim, .Alif, .Ra, .Ha],
    [.Lam, .Nun],
    [.Ta, .Ba, .Waw, .Ra]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 76 ∧ verseTotal .Arabic v0_28 = 4866 := ⟨rfl, rfl⟩

/-- 35:30 (Pym 37, 3391). -/
def v0_29 : VerseOf .Arabic := [
    [.Lam, .Ya, .Waw, .Fa, .Ya, .Ha, .Mim],
    [.Alif, .Jim, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Ya, .Zay, .Ya, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 37 ∧ verseTotal .Arabic v0_29 = 3391 := ⟨rfl, rfl⟩

/-- 35:31 (Pym 65, 3320). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Lam, .Kha, .Ba, .Ya, .Ra],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 65 ∧ verseTotal .Arabic v0_30 = 3320 := ⟨rfl, rfl⟩

/-- 35:32 (Pym 99, 9520). -/
def v0_31 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Waw, .Ra, .Tha, .Nun, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Sad, .Tta, .Fa, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Zah, .Alif, .Lam, .Mim],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Qaf, .Ta, .Sad, .Dal],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Seen, .Alif, .Ba, .Qaf],
    [.Ba, .Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 99 ∧ verseTotal .Arabic v0_31 = 9520 := ⟨rfl, rfl⟩

/-- 35:33 (Pym 57, 3376). -/
def v0_32 : VerseOf .Arabic := [
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun, .Ha, .Alif],
    [.Ya, .Hha, .Lam, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Alif, .Waw, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Ha, .Ba],
    [.Waw, .Lam, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Lam, .Ba, .Alif, .Seen, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Hha, .Ra, .Ya, .Ra]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 57 ∧ verseTotal .Arabic v0_32 = 3376 := ⟨rfl, rfl⟩

/-- 35:34 (Pym 45, 4104). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Dhal, .Ha, .Ba],
    [.Ain, .Nun, .Alif],
    [.Alif, .Lam, .Hha, .Zay, .Nun],
    [.Alif, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 45 ∧ verseTotal .Arabic v0_33 = 4104 := ⟨rfl, rfl⟩

/-- 35:35 (Pym 55, 4020). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Hha, .Lam, .Nun, .Alif],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Mim, .Qaf, .Alif, .Mim, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Mim, .Seen, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Nun, .Sad, .Ba],
    [.Waw, .Lam, .Alif],
    [.Ya, .Mim, .Seen, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Ghain, .Waw, .Ba]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 55 ∧ verseTotal .Arabic v0_34 = 4020 := ⟨rfl, rfl⟩

/-- 35:36 (Pym 72, 6214). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Dad, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Ya, .Mim, .Waw, .Ta, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kha, .Fa, .Fa],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ha, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Kaf, .Lam],
    [.Kaf, .Fa, .Waw, .Ra]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 72 ∧ verseTotal .Arabic v0_35 = 6214 := ⟨rfl, rfl⟩

/-- 35:37 (Pym 108, 11732). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Ha, .Mim],
    [.Ya, .Sad, .Tta, .Ra, .Kha, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Nun, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Ain, .Mim, .Lam],
    [.Alif, .Waw, .Lam, .Mim],
    [.Nun, .Ain, .Mim, .Ra, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ta, .Dhal, .Kaf, .Ra],
    [.Waw, .Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Dhal, .Ya, .Ra],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Fa, .Mim, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 108 ∧ verseTotal .Arabic v0_36 = 11732 := ⟨rfl, rfl⟩

/-- 35:38 (Pym 44, 4487). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Alif, .Lam, .Mim],
    [.Ghain, .Ya, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 44 ∧ verseTotal .Arabic v0_37 = 4487 := ⟨rfl, rfl⟩

/-- 35:39 (Pym 100, 7176). -/
def v0_38 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Kha, .Lam, .Alif, .Ya, .Fa],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Fa, .Ain, .Lam, .Ya, .Ha],
    [.Kaf, .Fa, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Ya, .Dal],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Qaf, .Ta, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Ya, .Dal],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kha, .Seen, .Alif, .Ra, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 100 ∧ verseTotal .Arabic v0_38 = 7176 := ⟨rfl, rfl⟩

/-- 35:40 (Pym 132, 13252). -/
def v0_39 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Shin, .Ra, .Kaf, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ra, .Waw, .Nun, .Ya],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Kha, .Lam, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ra, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Alif, .Mim],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Fa, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ya, .Nun, .Ta],
    [.Mim, .Nun, .Ha],
    [.Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Ain, .Dal],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ba, .Ain, .Dad, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ghain, .Ra, .Waw, .Ra, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 132 ∧ verseTotal .Arabic v0_39 = 13252 := ⟨rfl, rfl⟩

/-- 35:41 (Pym 76, 4849). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Mim, .Seen, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun],
    [.Ta, .Zay, .Waw, .Lam, .Alif],
    [.Waw, .Lam, .Ya, .Nun],
    [.Zay, .Alif, .Lam, .Ta, .Alif],
    [.Alif, .Nun],
    [.Alif, .Mim, .Seen, .Kaf, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Lam, .Ya, .Mim, .Alif],
    [.Ghain, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 76 ∧ verseTotal .Arabic v0_40 = 4849 := ⟨rfl, rfl⟩

/-- 35:42 (Pym 83, 3580). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Seen, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ha, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Nun],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Lam, .Ya, .Kaf, .Waw, .Nun, .Nun],
    [.Alif, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Mim],
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Alif],
    [.Zay, .Alif, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Nun, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 83 ∧ verseTotal .Arabic v0_41 = 3580 := ⟨rfl, rfl⟩

/-- 35:43 (Pym 111, 8001). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Alif, .Ra, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Seen, .Ya, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Ya, .Qaf],
    [.Alif, .Lam, .Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Seen, .Ya, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Ha, .Lam, .Ha],
    [.Fa, .Ha, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Seen, .Nun, .Ta],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun],
    [.Fa, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Seen, .Nun, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ba, .Dal, .Ya, .Lam, .Alif],
    [.Waw, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Seen, .Nun, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Hha, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 111 ∧ verseTotal .Arabic v0_42 = 8001 := ⟨rfl, rfl⟩

/-- 35:44 (Pym 120, 7876). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Ain, .Jim, .Zay, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 120 ∧ verseTotal .Arabic v0_43 = 7876 := ⟨rfl, rfl⟩

/-- 35:45 (Pym 97, 6396). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ya, .Waw, .Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Zah, .Ha, .Ra, .Ha, .Alif],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ya, .Waw, .Kha, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Jim, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 97 ∧ verseTotal .Arabic v0_44 = 6396 := ⟨rfl, rfl⟩
