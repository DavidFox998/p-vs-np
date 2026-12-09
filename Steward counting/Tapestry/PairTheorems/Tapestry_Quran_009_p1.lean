/-!
# The Tapestry — Quran 009, part 1 of 1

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


/-- 9:1 (Pym 41, 2765). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Ra, .Alif, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Alif, .Ha, .Dal, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 41 ∧ verseTotal .Arabic v0_0 = 2765 := ⟨rfl, rfl⟩

/-- 9:2 (Pym 64, 4914). -/
def v0_1 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ya, .Hha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Ra, .Ba, .Ain, .Ha],
    [.Alif, .Shin, .Ha, .Ra],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Ain, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Zay, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 64 ∧ verseTotal .Arabic v0_1 = 4914 := ⟨rfl, rfl⟩

/-- 9:3 (Pym 135, 10248). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Jim],
    [.Alif, .Lam, .Alif, .Kaf, .Ba, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Ta, .Ba, .Ta, .Mim],
    [.Fa, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Fa, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Ain, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 135 ∧ verseTotal .Arabic v0_2 = 10248 := ⟨rfl, rfl⟩

/-- 9:4 (Pym 98, 6750). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Alif, .Ha, .Dal, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Tha, .Mim],
    [.Lam, .Mim],
    [.Ya, .Nun, .Qaf, .Sad, .Waw, .Kaf, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Zah, .Alif, .Ha, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Hha, .Dal, .Alif],
    [.Fa, .Alif, .Ta, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Ain, .Ha, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Mim, .Dal, .Ta, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 98 ∧ verseTotal .Arabic v0_3 = 6750 := ⟨rfl, rfl⟩

/-- 9:5 (Pym 133, 10846). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Seen, .Lam, .Kha],
    [.Alif, .Lam, .Alif, .Shin, .Ha, .Ra],
    [.Alif, .Lam, .Hha, .Ra, .Mim],
    [.Fa, .Alif, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Hha, .Ya, .Tha],
    [.Waw, .Jim, .Dal, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Waw, .Kha, .Dhal, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Hha, .Sad, .Ra, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Qaf, .Ain, .Dal, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Mim, .Ra, .Sad, .Dal],
    [.Fa, .Alif, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Fa, .Kha, .Lam, .Waw, .Alif],
    [.Seen, .Ba, .Ya, .Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 133 ∧ verseTotal .Arabic v0_4 = 10846 := ⟨rfl, rfl⟩

/-- 9:6 (Pym 74, 5485). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Jim, .Alif, .Ra, .Kaf],
    [.Fa, .Alif, .Jim, .Ra, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ya, .Seen, .Mim, .Ain],
    [.Kaf, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Alif, .Ba, .Lam, .Ghain, .Ha],
    [.Mim, .Alif, .Mim, .Nun, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 74 ∧ verseTotal .Arabic v0_5 = 5485 := ⟨rfl, rfl⟩

/-- 9:7 (Pym 105, 5822). -/
def v0_6 : VerseOf .Arabic := [
    [.Kaf, .Ya, .Fa],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Ain, .Ha, .Dal],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Nun, .Dal],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Alif, .Ha, .Dal, .Ta, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Fa, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 105 ∧ verseTotal .Arabic v0_6 = 5822 := ⟨rfl, rfl⟩

/-- 9:8 (Pym 77, 5710). -/
def v0_7 : VerseOf .Arabic := [
    [.Kaf, .Ya, .Fa],
    [.Waw, .Alif, .Nun],
    [.Ya, .Zah, .Ha, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ra, .Qaf, .Ba, .Waw, .Alif],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Waw, .Lam, .Alif],
    [.Dhal, .Mim, .Ha],
    [.Ya, .Ra, .Dad, .Waw, .Nun, .Kaf, .Mim],
    [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Waw, .Ta, .Alif, .Ba, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 77 ∧ verseTotal .Arabic v0_7 = 5710 := ⟨rfl, rfl⟩

/-- 9:9 (Pym 56, 3041). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Fa, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 56 ∧ verseTotal .Arabic v0_8 = 3041 := ⟨rfl, rfl⟩

/-- 9:10 (Pym 39, 2158). -/
def v0_9 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Ra, .Qaf, .Ba, .Waw, .Nun],
    [.Fa, .Ya],
    [.Mim, .Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif],
    [.Waw, .Lam, .Alif],
    [.Dhal, .Mim, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Ain, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 39 ∧ verseTotal .Arabic v0_9 = 2158 := ⟨rfl, rfl⟩

/-- 9:11 (Pym 68, 3395). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Fa, .Alif, .Kha, .Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Nun, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 68 ∧ verseTotal .Arabic v0_10 = 3395 := ⟨rfl, rfl⟩

/-- 9:12 (Pym 79, 3432). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Nun, .Kaf, .Tha, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Ain, .Ha, .Dal, .Ha, .Mim],
    [.Waw, .Tta, .Ain, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Ya, .Nun, .Kaf, .Mim],
    [.Fa, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Ha],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Nun, .Ta, .Ha, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 79 ∧ verseTotal .Arabic v0_11 = 3432 := ⟨rfl, rfl⟩

/-- 9:13 (Pym 93, 7264). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Nun, .Kaf, .Tha, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Ha, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Kha, .Ra, .Alif, .Jim],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Ha, .Mim],
    [.Ba, .Dal, .Alif, .Waw, .Kaf, .Mim],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Alif, .Ta, .Kha, .Shin, .Waw, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Ta, .Kha, .Shin, .Waw, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 93 ∧ verseTotal .Arabic v0_12 = 7264 := ⟨rfl, rfl⟩

/-- 9:14 (Pym 59, 3839). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Ya, .Kha, .Zay, .Ha, .Mim],
    [.Waw, .Ya, .Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Ya, .Shin, .Fa],
    [.Sad, .Dal, .Waw, .Ra],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 59 ∧ verseTotal .Arabic v0_13 = 3839 := ⟨rfl, rfl⟩

/-- 9:15 (Pym 45, 4118). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Ya, .Dhal, .Ha, .Ba],
    [.Ghain, .Ya, .Zah],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Ta, .Waw, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 45 ∧ verseTotal .Arabic v0_14 = 4118 := ⟨rfl, rfl⟩

/-- 9:16 (Pym 102, 7071). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Hha, .Seen, .Ba, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ta, .Ta, .Ra, .Kaf, .Waw, .Alif],
    [.Waw, .Lam, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Lam, .Ya, .Jim, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 102 ∧ verseTotal .Arabic v0_15 = 7071 := ⟨rfl, rfl⟩

/-- 9:17 (Pym 83, 4180). -/
def v0_16 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ain, .Mim, .Ra, .Waw, .Alif],
    [.Mim, .Seen, .Alif, .Jim, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Alif, .Ha, .Dal, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Hha, .Ba, .Tta, .Ta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 83 ∧ verseTotal .Arabic v0_16 = 4180 := ⟨rfl, rfl⟩

/-- 9:18 (Pym 99, 4691). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Ra],
    [.Mim, .Seen, .Alif, .Jim, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Alif, .Qaf, .Alif, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kha, .Shin],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ain, .Seen, .Ya],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 99 ∧ verseTotal .Arabic v0_17 = 4691 := ⟨rfl, rfl⟩

/-- 9:19 (Pym 110, 5098). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Jim, .Ain, .Lam, .Ta, .Mim],
    [.Seen, .Qaf, .Alif, .Ya, .Ha],
    [.Alif, .Lam, .Hha, .Alif, .Jim],
    [.Waw, .Ain, .Mim, .Alif, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Kaf, .Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Jim, .Alif, .Ha, .Dal],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Waw, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 110 ∧ verseTotal .Arabic v0_18 = 5098 := ⟨rfl, rfl⟩

/-- 9:20 (Pym 80, 3478). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Ain, .Zah, .Mim],
    [.Dal, .Ra, .Jim, .Ha],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Ya, .Zay, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 80 ∧ verseTotal .Arabic v0_19 = 3478 := ⟨rfl, rfl⟩

/-- 9:21 (Pym 44, 3208). -/
def v0_20 : VerseOf .Arabic := [
    [.Ya, .Ba, .Shin, .Ra, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Ha],
    [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun],
    [.Waw, .Jim, .Nun, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Nun, .Ain, .Ya, .Mim],
    [.Mim, .Qaf, .Ya, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 44 ∧ verseTotal .Arabic v0_20 = 3208 := ⟨rfl, rfl⟩

/-- 9:22 (Pym 31, 2269). -/
def v0_21 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Alif, .Jim, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 31 ∧ verseTotal .Arabic v0_21 = 2269 := ⟨rfl, rfl⟩

/-- 9:23 (Pym 97, 6983). -/
def v0_22 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Kha, .Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Seen, .Ta, .Hha, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Lam, .Ha, .Mim],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 97 ∧ verseTotal .Arabic v0_22 = 6983 := ⟨rfl, rfl⟩

/-- 9:24 (Pym 170, 10684). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Ba, .Nun, .Alif, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Kha, .Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim],
    [.Waw, .Ain, .Shin, .Ya, .Ra, .Ta, .Kaf, .Mim],
    [.Waw, .Alif, .Mim, .Waw, .Alif, .Lam],
    [.Alif, .Qaf, .Ta, .Ra, .Fa, .Ta, .Mim, .Waw, .Ha, .Alif],
    [.Waw, .Ta, .Jim, .Alif, .Ra, .Ha],
    [.Ta, .Kha, .Shin, .Waw, .Nun],
    [.Kaf, .Seen, .Alif, .Dal, .Ha, .Alif],
    [.Waw, .Mim, .Seen, .Alif, .Kaf, .Nun],
    [.Ta, .Ra, .Dad, .Waw, .Nun, .Ha, .Alif],
    [.Alif, .Hha, .Ba],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Jim, .Ha, .Alif, .Dal],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Fa, .Ta, .Ra, .Ba, .Sad, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 170 ∧ verseTotal .Arabic v0_23 = 10684 := ⟨rfl, rfl⟩

/-- 9:25 (Pym 96, 10723). -/
def v0_24 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Mim, .Waw, .Alif, .Tta, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Waw, .Ya, .Waw, .Mim],
    [.Hha, .Nun, .Ya, .Nun],
    [.Alif, .Dhal],
    [.Alif, .Ain, .Jim, .Ba, .Ta, .Kaf, .Mim],
    [.Kaf, .Tha, .Ra, .Ta, .Kaf, .Mim],
    [.Fa, .Lam, .Mim],
    [.Ta, .Ghain, .Nun],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Dad, .Alif, .Qaf, .Ta],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Mim, .Alif],
    [.Ra, .Hha, .Ba, .Ta],
    [.Tha, .Mim],
    [.Waw, .Lam, .Ya, .Ta, .Mim],
    [.Mim, .Dal, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 96 ∧ verseTotal .Arabic v0_24 = 10723 := ⟨rfl, rfl⟩

/-- 9:26 (Pym 83, 5869). -/
def v0_25 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Kaf, .Ya, .Nun, .Ta, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Jim, .Nun, .Waw, .Dal, .Alif],
    [.Lam, .Mim],
    [.Ta, .Ra, .Waw, .Ha, .Alif],
    [.Waw, .Ain, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 83 ∧ verseTotal .Arabic v0_25 = 5869 := ⟨rfl, rfl⟩

/-- 9:27 (Pym 40, 4068). -/
def v0_26 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Ta, .Waw, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 40 ∧ verseTotal .Arabic v0_26 = 4068 := ⟨rfl, rfl⟩

/-- 9:28 (Pym 113, 7972). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Waw, .Nun],
    [.Nun, .Jim, .Seen],
    [.Fa, .Lam, .Alif],
    [.Ya, .Qaf, .Ra, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Ba, .Ain, .Dal],
    [.Ain, .Alif, .Mim, .Ha, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Alif, .Nun],
    [.Kha, .Fa, .Ta, .Mim],
    [.Ain, .Ya, .Lam, .Ha],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ghain, .Nun, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 113 ∧ verseTotal .Arabic v0_27 = 7972 := ⟨rfl, rfl⟩

/-- 9:29 (Pym 123, 7782). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Ra, .Mim, .Waw, .Nun],
    [.Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Dal, .Ya, .Nun, .Waw, .Nun],
    [.Dal, .Ya, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ain, .Tta, .Waw, .Alif],
    [.Alif, .Lam, .Jim, .Zay, .Ya, .Ha],
    [.Ain, .Nun],
    [.Ya, .Dal],
    [.Waw, .Ha, .Mim],
    [.Sad, .Alif, .Ghain, .Ra, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 123 ∧ verseTotal .Arabic v0_28 = 7782 := ⟨rfl, rfl⟩

/-- 9:30 (Pym 107, 6470). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal],
    [.Ain, .Zay, .Ya, .Ra],
    [.Alif, .Ba, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Alif, .Ba, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Ya, .Dad, .Alif, .Ha, .Ya, .Waw, .Nun],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Qaf, .Alif, .Ta, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Ya, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 107 ∧ verseTotal .Arabic v0_29 = 6470 := ⟨rfl, rfl⟩

/-- 9:31 (Pym 102, 4635). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Hha, .Ba, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Ra, .Ha, .Ba, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Ra, .Ba, .Alif, .Ba, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ya, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Hha, .Dal, .Alif],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 102 ∧ verseTotal .Arabic v0_30 = 4635 := ⟨rfl, rfl⟩

/-- 9:32 (Pym 64, 2453). -/
def v0_31 : VerseOf .Arabic := [
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Tta, .Fa, .Ya, .Waw, .Alif],
    [.Nun, .Waw, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Waw, .Ya, .Alif, .Ba, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ta, .Mim],
    [.Nun, .Waw, .Ra, .Ha],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 64 ∧ verseTotal .Arabic v0_31 = 2453 := ⟨rfl, rfl⟩

/-- 9:33 (Pym 60, 3929). -/
def v0_32 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ra, .Seen, .Lam],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Ya, .Zah, .Ha, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Kaf, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 60 ∧ verseTotal .Arabic v0_32 = 3929 := ⟨rfl, rfl⟩

/-- 9:34 (Pym 139, 7903). -/
def v0_33 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Hha, .Ba, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Ra, .Ha, .Ba, .Alif, .Nun],
    [.Lam, .Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Nun, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Ha, .Ba],
    [.Waw, .Alif, .Lam, .Fa, .Dad, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun, .Ha, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ba, .Shin, .Ra, .Ha, .Mim],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 139 ∧ verseTotal .Arabic v0_33 = 7903 := ⟨rfl, rfl⟩

/-- 9:35 (Pym 84, 6055). -/
def v0_34 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Hha, .Mim, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Fa, .Ya],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Fa, .Ta, .Kaf, .Waw, .Ya],
    [.Ba, .Ha, .Alif],
    [.Jim, .Ba, .Alif, .Ha, .Ha, .Mim],
    [.Waw, .Jim, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Zah, .Ha, .Waw, .Ra, .Ha, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Zay, .Ta, .Mim],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Nun, .Zay, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 84 ∧ verseTotal .Arabic v0_34 = 6055 := ⟨rfl, rfl⟩

/-- 9:36 (Pym 160, 12101). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ain, .Dal, .Ha],
    [.Alif, .Lam, .Shin, .Ha, .Waw, .Ra],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Tha, .Nun, .Alif],
    [.Ain, .Shin, .Ra],
    [.Shin, .Ha, .Ra, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Mim],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Ra, .Ba, .Ain, .Ha],
    [.Hha, .Ra, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Ya, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Zah, .Lam, .Mim, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Kaf, .Alif, .Fa, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Kaf, .Alif, .Fa, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 160 ∧ verseTotal .Arabic v0_35 = 12101 := ⟨rfl, rfl⟩

/-- 9:37 (Pym 134, 5389). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Nun, .Seen, .Ya, .Alif],
    [.Zay, .Ya, .Alif, .Dal, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Ya, .Dad, .Lam],
    [.Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Hha, .Lam, .Waw, .Nun, .Ha],
    [.Ain, .Alif, .Mim, .Alif],
    [.Waw, .Ya, .Hha, .Ra, .Mim, .Waw, .Nun, .Ha],
    [.Ain, .Alif, .Mim, .Alif],
    [.Lam, .Ya, .Waw, .Alif, .Tta, .Ya, .Waw, .Alif],
    [.Ain, .Dal, .Ha],
    [.Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Hha, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Zay, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 134 ∧ verseTotal .Arabic v0_36 = 5389 := ⟨rfl, rfl⟩

/-- 9:38 (Pym 122, 9164). -/
def v0_37 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Tha, .Alif, .Qaf, .Lam, .Ta, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Ra, .Dad, .Ya, .Ta, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Fa, .Mim, .Alif],
    [.Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 122 ∧ verseTotal .Arabic v0_37 = 9164 := ⟨rfl, rfl⟩

/-- 9:39 (Pym 70, 7022). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Nun, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Ain, .Dhal, .Ba, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif],
    [.Waw, .Ya, .Seen, .Ta, .Ba, .Dal, .Lam],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ghain, .Ya, .Ra, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dad, .Ra, .Waw, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 70 ∧ verseTotal .Arabic v0_38 = 7022 := ⟨rfl, rfl⟩

/-- 9:40 (Pym 176, 12732). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Nun, .Sad, .Ra, .Waw, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Nun, .Sad, .Ra, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Dhal],
    [.Alif, .Kha, .Ra, .Jim, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Tha, .Alif, .Nun, .Ya],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Alif, .Dhal],
    [.Ha, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ghain, .Alif, .Ra],
    [.Alif, .Dhal],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Sad, .Alif, .Hha, .Ba, .Ha],
    [.Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain, .Nun, .Alif],
    [.Fa, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Kaf, .Ya, .Nun, .Ta, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Ya, .Dal, .Ha],
    [.Ba, .Jim, .Nun, .Waw, .Dal],
    [.Lam, .Mim],
    [.Ta, .Ra, .Waw, .Ha, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Fa, .Lam, .Ya],
    [.Waw, .Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Ya],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 176 ∧ verseTotal .Arabic v0_39 = 12732 := ⟨rfl, rfl⟩

/-- 9:41 (Pym 71, 5266). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Nun, .Fa, .Ra, .Waw, .Alif],
    [.Kha, .Fa, .Alif, .Fa, .Alif],
    [.Waw, .Tha, .Qaf, .Alif, .Lam, .Alif],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 71 ∧ verseTotal .Arabic v0_40 = 5266 := ⟨rfl, rfl⟩

/-- 9:42 (Pym 113, 7219). -/
def v0_41 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Ra, .Dad, .Alif],
    [.Qaf, .Ra, .Ya, .Ba, .Alif],
    [.Waw, .Seen, .Fa, .Ra, .Alif],
    [.Qaf, .Alif, .Sad, .Dal, .Alif],
    [.Lam, .Alif, .Ta, .Ba, .Ain, .Waw, .Kaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ba, .Ain, .Dal, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Qaf, .Ha],
    [.Waw, .Seen, .Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Waw],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Nun, .Alif],
    [.Lam, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Ya, .Ha, .Lam, .Kaf, .Waw, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 113 ∧ verseTotal .Arabic v0_41 = 7219 := ⟨rfl, rfl⟩

/-- 9:43 (Pym 52, 4945). -/
def v0_42 : VerseOf .Arabic := [
    [.Ain, .Fa, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Kaf],
    [.Lam, .Mim],
    [.Alif, .Dhal, .Nun, .Ta],
    [.Lam, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ta, .Ba, .Ya, .Nun],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Dal, .Qaf, .Waw, .Alif],
    [.Waw, .Ta, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 52 ∧ verseTotal .Arabic v0_42 = 4945 := ⟨rfl, rfl⟩

/-- 9:44 (Pym 77, 4521). -/
def v0_43 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Alif, .Dhal, .Nun, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Alif, .Nun],
    [.Ya, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 77 ∧ verseTotal .Arabic v0_43 = 4521 := ⟨rfl, rfl⟩

/-- 9:45 (Pym 70, 5649). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Alif, .Dhal, .Nun, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Alif, .Ra, .Ta, .Alif, .Ba, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ra, .Ya, .Ba, .Ha, .Mim],
    [.Ya, .Ta, .Ra, .Dal, .Dal, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 70 ∧ verseTotal .Arabic v0_44 = 5649 := ⟨rfl, rfl⟩

/-- 9:46 (Pym 71, 3727). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Ra, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Kha, .Ra, .Waw, .Jim],
    [.Lam, .Alif, .Ain, .Dal, .Waw, .Alif],
    [.Lam, .Ha],
    [.Ain, .Dal, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ba, .Ain, .Alif, .Tha, .Ha, .Mim],
    [.Fa, .Tha, .Ba, .Tta, .Ha, .Mim],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Alif, .Qaf, .Ain, .Dal, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Qaf, .Alif, .Ain, .Dal, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 71 ∧ verseTotal .Arabic v0_45 = 3727 := ⟨rfl, rfl⟩

/-- 9:47 (Pym 86, 6860). -/
def v0_46 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Kha, .Ra, .Jim, .Waw, .Alif],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Zay, .Alif, .Dal, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kha, .Ba, .Alif, .Lam, .Alif],
    [.Waw, .Lam, .Alif, .Waw, .Dad, .Ain, .Waw, .Alif],
    [.Kha, .Lam, .Alif, .Lam, .Kaf, .Mim],
    [.Ya, .Ba, .Ghain, .Waw, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Fa, .Ta, .Nun, .Ha],
    [.Waw, .Fa, .Ya, .Kaf, .Mim],
    [.Seen, .Mim, .Alif, .Ain, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 86 ∧ verseTotal .Arabic v0_46 = 6860 := ⟨rfl, rfl⟩

/-- 9:48 (Pym 64, 5118). -/
def v0_47 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Alif, .Lam, .Fa, .Ta, .Nun, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra],
    [.Hha, .Ta, .Ya],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Zah, .Ha, .Ra],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Alif, .Ra, .Ha, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 64 ∧ verseTotal .Arabic v0_47 = 5118 := ⟨rfl, rfl⟩

/-- 9:49 (Pym 63, 3670). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Ya, .Dhal, .Nun],
    [.Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Fa, .Ta, .Nun, .Ya],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Fa, .Ta, .Nun, .Ha],
    [.Seen, .Qaf, .Tta, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Lam, .Mim, .Hha, .Ya, .Tta, .Ha],
    [.Ba, .Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 63 ∧ verseTotal .Arabic v0_48 = 3670 := ⟨rfl, rfl⟩

/-- 9:50 (Pym 65, 4890). -/
def v0_49 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Sad, .Ba, .Kaf],
    [.Hha, .Seen, .Nun, .Ha],
    [.Ta, .Seen, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Kaf],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Qaf, .Dal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Ya, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ra, .Hha, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 65 ∧ verseTotal .Arabic v0_49 = 4890 := ⟨rfl, rfl⟩

/-- 9:51 (Pym 56, 2135). -/
def v0_50 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Nun],
    [.Ya, .Sad, .Ya, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Nun, .Alif],
    [.Ha, .Waw],
    [.Mim, .Waw, .Lam, .Alif, .Nun, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 56 ∧ verseTotal .Arabic v0_50 = 2135 := ⟨rfl, rfl⟩

/-- 9:52 (Pym 93, 5315). -/
def v0_51 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Ta, .Ra, .Ba, .Sad, .Waw, .Nun],
    [.Ba, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Hha, .Dal, .Ya],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya, .Ya, .Nun],
    [.Waw, .Nun, .Hha, .Nun],
    [.Nun, .Ta, .Ra, .Ba, .Sad],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Sad, .Ya, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Ha],
    [.Alif, .Waw],
    [.Ba, .Alif, .Ya, .Dal, .Ya, .Nun, .Alif],
    [.Fa, .Ta, .Ra, .Ba, .Sad, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Ta, .Ra, .Ba, .Sad, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 93 ∧ verseTotal .Arabic v0_51 = 5315 := ⟨rfl, rfl⟩

/-- 9:53 (Pym 47, 2528). -/
def v0_52 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Tta, .Waw, .Ain, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Ra, .Ha, .Alif],
    [.Lam, .Nun],
    [.Ya, .Ta, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 47 ∧ verseTotal .Arabic v0_52 = 2528 := ⟨rfl, rfl⟩

/-- 9:54 (Pym 95, 4021). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun, .Ain, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Nun, .Fa, .Qaf, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Lam, .Alif],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Seen, .Alif, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Alif, .Ra, .Ha, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 95 ∧ verseTotal .Arabic v0_53 = 4021 := ⟨rfl, rfl⟩

/-- 9:55 (Pym 81, 3503). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Ain, .Jim, .Ba, .Kaf],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Ba, .Ha, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ta, .Zay, .Ha, .Qaf],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 81 ∧ verseTotal .Arabic v0_54 = 3503 := ⟨rfl, rfl⟩

/-- 9:56 (Pym 45, 1519). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Ya, .Fa, .Ra, .Qaf, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 45 ∧ verseTotal .Arabic v0_55 = 1519 := ⟨rfl, rfl⟩

/-- 9:57 (Pym 44, 2801). -/
def v0_56 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Mim, .Lam, .Jim, .Alif],
    [.Alif, .Waw],
    [.Mim, .Ghain, .Alif, .Ra, .Alif, .Ta],
    [.Alif, .Waw],
    [.Mim, .Dal, .Kha, .Lam, .Alif],
    [.Lam, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ya, .Jim, .Mim, .Hha, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 44 ∧ verseTotal .Arabic v0_56 = 2801 := ⟨rfl, rfl⟩

/-- 9:58 (Pym 62, 4176). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Lam, .Mim, .Zay, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Fa, .Alif, .Nun],
    [.Alif, .Ain, .Tta, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ra, .Dad, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ain, .Tta, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Seen, .Kha, .Tta, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 62 ∧ verseTotal .Arabic v0_57 = 4176 := ⟨rfl, rfl⟩

/-- 9:59 (Pym 82, 5670). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ra, .Dad, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Hha, .Seen, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ya, .Waw, .Ta, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Alif, .Ghain, .Ba, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 82 ∧ verseTotal .Arabic v0_58 = 5670 := ⟨rfl, rfl⟩

/-- 9:60 (Pym 118, 5888). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Lam, .Lam, .Fa, .Qaf, .Ra, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Ain, .Alif, .Mim, .Lam, .Ya, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Lam, .Fa, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Ra, .Qaf, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Ghain, .Alif, .Ra, .Mim, .Ya, .Nun],
    [.Waw, .Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Fa, .Ra, .Ya, .Dad, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 118 ∧ verseTotal .Arabic v0_59 = 5888 := ⟨rfl, rfl⟩

/-- 9:61 (Pym 114, 9277). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Dhal, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ha, .Waw],
    [.Alif, .Dhal, .Nun],
    [.Qaf, .Lam],
    [.Alif, .Dhal, .Nun],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Waw, .Mim, .Nun],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Dhal, .Waw, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 114 ∧ verseTotal .Arabic v0_60 = 9277 := ⟨rfl, rfl⟩

/-- 9:62 (Pym 55, 3333). -/
def v0_61 : VerseOf .Arabic := [
    [.Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Ya, .Ra, .Dad, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Ya, .Ra, .Dad, .Waw, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 55 ∧ verseTotal .Arabic v0_61 = 3333 := ⟨rfl, rfl⟩

/-- 9:63 (Pym 64, 4470). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ya, .Hha, .Alif, .Dal, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Lam, .Ha],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Kha, .Zay, .Ya],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 64 ∧ verseTotal .Arabic v0_62 = 4470 := ⟨rfl, rfl⟩

/-- 9:64 (Pym 73, 6048). -/
def v0_63 : VerseOf .Arabic := [
    [.Ya, .Hha, .Dhal, .Ra],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Waw, .Ra, .Ha],
    [.Ta, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Ra, .Jim],
    [.Mim, .Alif],
    [.Ta, .Hha, .Dhal, .Ra, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 73 ∧ verseTotal .Arabic v0_63 = 6048 := ⟨rfl, rfl⟩

/-- 9:65 (Pym 64, 5012). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Nun, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Kha, .Waw, .Dad],
    [.Waw, .Nun, .Lam, .Ain, .Ba],
    [.Qaf, .Lam],
    [.Alif, .Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 64 ∧ verseTotal .Arabic v0_64 = 5012 := ⟨rfl, rfl⟩

/-- 9:66 (Pym 67, 4962). -/
def v0_65 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Ain, .Ta, .Dhal, .Ra, .Waw, .Alif],
    [.Qaf, .Dal],
    [.Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Nun, .Ain, .Fa],
    [.Ain, .Nun],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Nun, .Ain, .Dhal, .Ba],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 67 ∧ verseTotal .Arabic v0_65 = 4962 := ⟨rfl, rfl⟩

/-- 9:67 (Pym 105, 6528). -/
def v0_66 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Alif, .Ta],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dad],
    [.Ya, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Ya, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Ya, .Qaf, .Ba, .Dad, .Waw, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Nun, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Nun, .Seen, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 105 ∧ verseTotal .Arabic v0_66 = 6528 := ⟨rfl, rfl⟩

/-- 9:68 (Pym 79, 4136). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ha, .Ya],
    [.Hha, .Seen, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Qaf, .Ya, .Mim]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 79 ∧ verseTotal .Arabic v0_67 = 4136 := ⟨rfl, rfl⟩

/-- 9:69 (Pym 168, 16378). -/
def v0_68 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Alif],
    [.Waw, .Alif, .Waw, .Lam, .Alif, .Dal, .Alif],
    [.Fa, .Alif, .Seen, .Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Ba, .Kha, .Lam, .Alif, .Qaf, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Mim, .Ta, .Ain, .Ta, .Mim],
    [.Ba, .Kha, .Lam, .Alif, .Qaf, .Kaf, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Mim, .Ta, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Ba, .Kha, .Lam, .Alif, .Qaf, .Ha, .Mim],
    [.Waw, .Kha, .Dad, .Ta, .Mim],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Alif, .Dad, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Hha, .Ba, .Tta, .Ta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 168 ∧ verseTotal .Arabic v0_68 = 16378 := ⟨rfl, rfl⟩

/-- 9:70 (Pym 125, 8538). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Alif, .Ta, .Ha, .Mim],
    [.Nun, .Ba, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Ain, .Alif, .Dal],
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Waw, .Qaf, .Waw, .Mim],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Mim, .Dal, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Ta, .Fa, .Kaf, .Alif, .Ta],
    [.Alif, .Ta, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Zah, .Lam, .Mim, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 125 ∧ verseTotal .Arabic v0_69 = 8538 := ⟨rfl, rfl⟩

/-- 9:71 (Pym 132, 6205). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Ba, .Ain, .Dad],
    [.Ya, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Ya, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Ya, .Qaf, .Ya, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Ya, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Ya, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Seen, .Ya, .Ra, .Hha, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 132 ∧ verseTotal .Arabic v0_70 = 6205 := ⟨rfl, rfl⟩

/-- 9:72 (Pym 107, 8246). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Mim, .Seen, .Alif, .Kaf, .Nun],
    [.Tta, .Ya, .Ba, .Ha],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 107 ∧ verseTotal .Arabic v0_71 = 8246 := ⟨rfl, rfl⟩

/-- 9:73 (Pym 62, 3572). -/
def v0_72 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Jim, .Alif, .Ha, .Dal],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Ghain, .Lam, .Zah],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 62 ∧ verseTotal .Arabic v0_72 = 3572 := ⟨rfl, rfl⟩

/-- 9:74 (Pym 190, 11299). -/
def v0_73 : VerseOf .Arabic := [
    [.Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Waw, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Seen, .Lam, .Alif, .Mim, .Ha, .Mim],
    [.Waw, .Ha, .Mim, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Nun, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Qaf, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ghain, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Ya, .Ta, .Waw, .Ba, .Waw, .Alif],
    [.Ya, .Kaf],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 190 ∧ verseTotal .Arabic v0_73 = 11299 := ⟨rfl, rfl⟩

/-- 9:75 (Pym 52, 2771). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Alif, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Nun],
    [.Alif, .Ta, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Lam, .Nun, .Sad, .Dal, .Qaf, .Nun],
    [.Waw, .Lam, .Nun, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 52 ∧ verseTotal .Arabic v0_74 = 2771 := ⟨rfl, rfl⟩

/-- 9:76 (Pym 37, 3915). -/
def v0_75 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Ba, .Kha, .Lam, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 37 ∧ verseTotal .Arabic v0_75 = 3915 := ⟨rfl, rfl⟩

/-- 9:77 (Pym 67, 2975). -/
def v0_76 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ain, .Qaf, .Ba, .Ha, .Mim],
    [.Nun, .Fa, .Alif, .Qaf, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ya, .Lam, .Qaf, .Waw, .Nun, .Ha],
    [.Ba, .Mim, .Alif],
    [.Alif, .Kha, .Lam, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Waw, .Ain, .Dal, .Waw, .Ha],
    [.Waw, .Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 67 ∧ verseTotal .Arabic v0_76 = 2975 := ⟨rfl, rfl⟩

/-- 9:78 (Pym 47, 2224). -/
def v0_77 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Seen, .Ra, .Ha, .Mim],
    [.Waw, .Nun, .Jim, .Waw, .Alif, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Waw, .Ba]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 47 ∧ verseTotal .Arabic v0_77 = 2224 := ⟨rfl, rfl⟩

/-- 9:79 (Pym 93, 6310). -/
def v0_78 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Lam, .Mim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Tta, .Waw, .Ain, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Jim, .Ha, .Dal, .Ha, .Mim],
    [.Fa, .Ya, .Seen, .Kha, .Ra, .Waw, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Seen, .Kha, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 93 ∧ verseTotal .Arabic v0_78 = 6310 := ⟨rfl, rfl⟩

/-- 9:80 (Pym 103, 10534). -/
def v0_79 : VerseOf .Arabic := [
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Alif, .Waw],
    [.Lam, .Alif],
    [.Ta, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ta, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Seen, .Ba, .Ain, .Ya, .Nun],
    [.Mim, .Ra, .Ha],
    [.Fa, .Lam, .Nun],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 103 ∧ verseTotal .Arabic v0_79 = 10534 := ⟨rfl, rfl⟩

/-- 9:81 (Pym 118, 6002). -/
def v0_80 : VerseOf .Arabic := [
    [.Fa, .Ra, .Hha],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Fa, .Waw, .Nun],
    [.Ba, .Mim, .Qaf, .Ain, .Dal, .Ha, .Mim],
    [.Kha, .Lam, .Alif, .Fa],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Ra, .Ha, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Nun, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ra],
    [.Qaf, .Lam],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Shin, .Dal],
    [.Hha, .Ra, .Alif],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 118 ∧ verseTotal .Arabic v0_80 = 6002 := ⟨rfl, rfl⟩

/-- 9:82 (Pym 43, 2213). -/
def v0_81 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ya, .Dad, .Hha, .Kaf, .Waw, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Waw, .Lam, .Ya, .Ba, .Kaf, .Waw, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Jim, .Zay, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 43 ∧ verseTotal .Arabic v0_81 = 2213 := ⟨rfl, rfl⟩

/-- 9:83 (Pym 112, 9041). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ra, .Jim, .Ain, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Alif, .Dhal, .Nun, .Waw, .Kaf],
    [.Lam, .Lam, .Kha, .Ra, .Waw, .Jim],
    [.Fa, .Qaf, .Lam],
    [.Lam, .Nun],
    [.Ta, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Ain, .Ya],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Lam, .Nun],
    [.Ta, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Mim, .Ain, .Ya],
    [.Ain, .Dal, .Waw, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ra, .Dad, .Ya, .Ta, .Mim],
    [.Ba, .Alif, .Lam, .Qaf, .Ain, .Waw, .Dal],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Fa, .Alif, .Qaf, .Ain, .Dal, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Fa, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 112 ∧ verseTotal .Arabic v0_82 = 9041 := ⟨rfl, rfl⟩

/-- 9:84 (Pym 71, 3838). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Sad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Alif, .Ta],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Ba, .Ra, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Mim, .Alif, .Ta, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 71 ∧ verseTotal .Arabic v0_83 = 3838 := ⟨rfl, rfl⟩

/-- 9:85 (Pym 74, 3364). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Jim, .Ba, .Kaf],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Ba, .Ha, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ta, .Zay, .Ha, .Qaf],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 74 ∧ verseTotal .Arabic v0_84 = 3364 := ⟨rfl, rfl⟩

/-- 9:86 (Pym 82, 5198). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Seen, .Waw, .Ra, .Ha],
    [.Alif, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Mim, .Ain],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Seen, .Ta, .Alif, .Dhal, .Nun, .Kaf],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Tta, .Waw, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Dhal, .Ra, .Nun, .Alif],
    [.Nun, .Kaf, .Nun],
    [.Mim, .Ain],
    [.Alif, .Lam, .Qaf, .Alif, .Ain, .Dal, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 82 ∧ verseTotal .Arabic v0_85 = 5198 := ⟨rfl, rfl⟩

/-- 9:87 (Pym 46, 2798). -/
def v0_86 : VerseOf .Arabic := [
    [.Ra, .Dad, .Waw, .Alif],
    [.Ba, .Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Kha, .Waw, .Alif, .Lam, .Fa],
    [.Waw, .Tta, .Ba, .Ain],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 46 ∧ verseTotal .Arabic v0_86 = 2798 := ⟨rfl, rfl⟩

/-- 9:88 (Pym 76, 3577). -/
def v0_87 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 76 ∧ verseTotal .Arabic v0_87 = 3577 := ⟨rfl, rfl⟩

/-- 9:89 (Pym 56, 5191). -/
def v0_88 : VerseOf .Arabic := [
    [.Alif, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 56 ∧ verseTotal .Arabic v0_88 = 5191 := ⟨rfl, rfl⟩

/-- 9:90 (Pym 80, 6706). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Alif, .Lam, .Mim, .Ain, .Dhal, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Lam, .Ya, .Waw, .Dhal, .Nun],
    [.Lam, .Ha, .Mim],
    [.Waw, .Qaf, .Ain, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Seen, .Ya, .Sad, .Ya, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 80 ∧ verseTotal .Arabic v0_89 = 6706 := ⟨rfl, rfl⟩

/-- 9:91 (Pym 103, 7448). -/
def v0_90 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dad, .Ain, .Fa, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Ra, .Dad, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Hha, .Ra, .Jim],
    [.Alif, .Dhal, .Alif],
    [.Nun, .Sad, .Hha, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun],
    [.Mim, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 103 ∧ verseTotal .Arabic v0_90 = 7448 := ⟨rfl, rfl⟩

/-- 9:92 (Pym 90, 6134). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Waw, .Kaf],
    [.Lam, .Ta, .Hha, .Mim, .Lam, .Ha, .Mim],
    [.Qaf, .Lam, .Ta],
    [.Lam, .Alif],
    [.Alif, .Jim, .Dal],
    [.Mim, .Alif],
    [.Alif, .Hha, .Mim, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Ain, .Ya, .Nun, .Ha, .Mim],
    [.Ta, .Fa, .Ya, .Dad],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dal, .Mim, .Ain],
    [.Hha, .Zay, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 90 ∧ verseTotal .Arabic v0_91 = 6134 := ⟨rfl, rfl⟩

/-- 9:93 (Pym 86, 6356). -/
def v0_92 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Ta, .Alif, .Dhal, .Nun, .Waw, .Nun, .Kaf],
    [.Waw, .Ha, .Mim],
    [.Alif, .Ghain, .Nun, .Ya, .Alif, .Alif],
    [.Ra, .Dad, .Waw, .Alif],
    [.Ba, .Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Kha, .Waw, .Alif, .Lam, .Fa],
    [.Waw, .Tta, .Ba, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 86 ∧ verseTotal .Arabic v0_92 = 6356 := ⟨rfl, rfl⟩

/-- 9:94 (Pym 132, 11517). -/
def v0_93 : VerseOf .Arabic := [
    [.Ya, .Ain, .Ta, .Dhal, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Ra, .Jim, .Ain, .Ta, .Mim],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Ta, .Ain, .Ta, .Dhal, .Ra, .Waw, .Alif],
    [.Lam, .Nun],
    [.Nun, .Waw, .Mim, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Qaf, .Dal],
    [.Nun, .Ba, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Kha, .Ba, .Alif, .Ra, .Kaf, .Mim],
    [.Waw, .Seen, .Ya, .Ra, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Lam, .Kaf, .Mim],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ta, .Ra, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 132 ∧ verseTotal .Arabic v0_93 = 11517 := ⟨rfl, rfl⟩

/-- 9:95 (Pym 88, 5645). -/
def v0_94 : VerseOf .Arabic := [
    [.Seen, .Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Qaf, .Lam, .Ba, .Ta, .Mim],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Ta, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ra, .Jim, .Seen],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Jim, .Zay, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 88 ∧ verseTotal .Arabic v0_94 = 5645 := ⟨rfl, rfl⟩

/-- 9:96 (Pym 59, 5456). -/
def v0_95 : VerseOf .Arabic := [
    [.Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Ta, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Nun],
    [.Ta, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ra, .Dad, .Ya],
    [.Ain, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 59 ∧ verseTotal .Arabic v0_95 = 5456 := ⟨rfl, rfl⟩

/-- 9:97 (Pym 69, 2480). -/
def v0_96 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Alif, .Shin, .Dal],
    [.Kaf, .Fa, .Ra, .Alif],
    [.Waw, .Nun, .Fa, .Alif, .Qaf, .Alif],
    [.Waw, .Alif, .Jim, .Dal, .Ra],
    [.Alif, .Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Hha, .Dal, .Waw, .Dal],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 69 ∧ verseTotal .Arabic v0_96 = 2480 := ⟨rfl, rfl⟩

/-- 9:98 (Pym 71, 5660). -/
def v0_97 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Mim, .Alif],
    [.Ya, .Nun, .Fa, .Qaf],
    [.Mim, .Ghain, .Ra, .Mim, .Alif],
    [.Waw, .Ya, .Ta, .Ra, .Ba, .Sad],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Dal, .Waw, .Alif, .Ya, .Ra],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Dal, .Alif, .Ya, .Ra, .Ha],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 71 ∧ verseTotal .Arabic v0_97 = 5660 := ⟨rfl, rfl⟩

/-- 9:99 (Pym 113, 9030). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Ya, .Ta, .Kha, .Dhal],
    [.Mim, .Alif],
    [.Ya, .Nun, .Fa, .Qaf],
    [.Qaf, .Ra, .Ba, .Alif, .Ta],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Sad, .Lam, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Alif],
    [.Qaf, .Ra, .Ba, .Ha],
    [.Lam, .Ha, .Mim],
    [.Seen, .Ya, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 113 ∧ verseTotal .Arabic v0_98 = 9030 := ⟨rfl, rfl⟩

/-- 9:100 (Pym 128, 10060). -/
def v0_99 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Alif, .Ba, .Qaf, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ha, .Alif, .Jim, .Ra, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Sad, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Ha, .Mim],
    [.Ba, .Alif, .Hha, .Seen, .Alif, .Nun],
    [.Ra, .Dad, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Waw, .Alif, .Ain, .Dal],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 128 ∧ verseTotal .Arabic v0_99 = 10060 := ⟨rfl, rfl⟩

/-- 9:101 (Pym 99, 7087). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Mim, .Mim, .Nun],
    [.Hha, .Waw, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Waw, .Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Mim, .Ra, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Fa, .Alif, .Qaf],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Nun, .Hha, .Nun],
    [.Nun, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Seen, .Nun, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Ta, .Ya, .Nun],
    [.Tha, .Mim],
    [.Ya, .Ra, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 99 ∧ verseTotal .Arabic v0_100 = 7087 := ⟨rfl, rfl⟩

/-- 9:102 (Pym 74, 6722). -/
def v0_101 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ra, .Waw, .Nun],
    [.Alif, .Ain, .Ta, .Ra, .Fa, .Waw, .Alif],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Kha, .Lam, .Tta, .Waw, .Alif],
    [.Ain, .Mim, .Lam, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Waw, .Alif, .Kha, .Ra],
    [.Seen, .Ya, .Ya, .Alif],
    [.Ain, .Seen, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 74 ∧ verseTotal .Arabic v0_101 = 6722 := ⟨rfl, rfl⟩

/-- 9:103 (Pym 65, 4347). -/
def v0_102 : VerseOf .Arabic := [
    [.Kha, .Dhal],
    [.Mim, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Sad, .Dal, .Qaf, .Ha],
    [.Ta, .Tta, .Ha, .Ra, .Ha, .Mim],
    [.Waw, .Ta, .Zay, .Kaf, .Ya, .Ha, .Mim],
    [.Ba, .Ha, .Alif],
    [.Waw, .Sad, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Sad, .Lam, .Alif, .Ta, .Kaf],
    [.Seen, .Kaf, .Nun],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 65 ∧ verseTotal .Arabic v0_102 = 4347 := ⟨rfl, rfl⟩

/-- 9:104 (Pym 67, 3950). -/
def v0_103 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Ya, .Qaf, .Ba, .Lam],
    [.Alif, .Lam, .Ta, .Waw, .Ba, .Ha],
    [.Ain, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ya, .Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ta, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 67 ∧ verseTotal .Arabic v0_103 = 3950 := ⟨rfl, rfl⟩

/-- 9:105 (Pym 85, 5110). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Fa, .Seen, .Ya, .Ra, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Lam, .Kaf, .Mim],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Seen, .Ta, .Ra, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 85 ∧ verseTotal .Arabic v0_104 = 5110 := ⟨rfl, rfl⟩

/-- 9:106 (Pym 54, 3289). -/
def v0_105 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ra, .Waw, .Nun],
    [.Mim, .Ra, .Jim, .Waw, .Nun],
    [.Lam, .Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Alif],
    [.Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Mim, .Alif],
    [.Ya, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 54 ∧ verseTotal .Arabic v0_105 = 3289 := ⟨rfl, rfl⟩

/-- 9:107 (Pym 117, 8445). -/
def v0_106 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Seen, .Jim, .Dal, .Alif],
    [.Dad, .Ra, .Alif, .Ra, .Alif],
    [.Waw, .Kaf, .Fa, .Ra, .Alif],
    [.Waw, .Ta, .Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Ra, .Sad, .Alif, .Dal, .Alif],
    [.Lam, .Mim, .Nun],
    [.Hha, .Alif, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Ya, .Hha, .Lam, .Fa, .Nun],
    [.Alif, .Nun],
    [.Alif, .Ra, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Shin, .Ha, .Dal],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 117 ∧ verseTotal .Arabic v0_106 = 8445 := ⟨rfl, rfl⟩

/-- 9:108 (Pym 86, 4097). -/
def v0_107 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Qaf, .Mim],
    [.Fa, .Ya, .Ha],
    [.Alif, .Ba, .Dal, .Alif],
    [.Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Seen, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Mim, .Nun],
    [.Alif, .Waw, .Lam],
    [.Ya, .Waw, .Mim],
    [.Alif, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Fa, .Ya, .Ha],
    [.Fa, .Ya, .Ha],
    [.Ra, .Jim, .Alif, .Lam],
    [.Ya, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ta, .Tta, .Ha, .Ra, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Tta, .Ha, .Ra, .Ya, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 86 ∧ verseTotal .Arabic v0_107 = 4097 := ⟨rfl, rfl⟩

/-- 9:109 (Pym 101, 6569). -/
def v0_108 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Alif, .Seen, .Seen],
    [.Ba, .Nun, .Ya, .Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ta, .Qaf, .Waw, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim],
    [.Mim, .Nun],
    [.Alif, .Seen, .Seen],
    [.Ba, .Nun, .Ya, .Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Shin, .Fa, .Alif],
    [.Jim, .Ra, .Fa],
    [.Ha, .Alif, .Ra],
    [.Fa, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Ba, .Ha],
    [.Fa, .Ya],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 101 ∧ verseTotal .Arabic v0_108 = 6569 := ⟨rfl, rfl⟩

/-- 9:110 (Pym 61, 2672). -/
def v0_109 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Zay, .Alif, .Lam],
    [.Ba, .Nun, .Ya, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Nun, .Waw, .Alif],
    [.Ra, .Ya, .Ba, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Tta, .Ain],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 61 ∧ verseTotal .Arabic v0_109 = 2672 := ⟨rfl, rfl⟩

/-- 9:111 (Pym 174, 10459). -/
def v0_110 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Shin, .Ta, .Ra, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Waw, .Ya, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Waw, .Ain, .Dal, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Hha, .Qaf, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Mim, .Nun],
    [.Alif, .Waw, .Fa, .Ya],
    [.Ba, .Ain, .Ha, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Ba, .Shin, .Ra, .Waw, .Alif],
    [.Ba, .Ba, .Ya, .Ain, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Alif, .Ya, .Ain, .Ta, .Mim],
    [.Ba, .Ha],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 174 ∧ verseTotal .Arabic v0_110 = 10459 := ⟨rfl, rfl⟩

/-- 9:112 (Pym 109, 4805). -/
def v0_111 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ta, .Alif, .Ya, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Ba, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Alif, .Mim, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ya, .Hha, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Alif, .Kaf, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Jim, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Alif, .Lam, .Hha, .Alif, .Fa, .Zah, .Waw, .Nun],
    [.Lam, .Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 109 ∧ verseTotal .Arabic v0_111 = 4805 := ⟨rfl, rfl⟩

/-- 9:113 (Pym 84, 5130). -/
def v0_112 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Nun, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Qaf, .Ra, .Ba, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 84 ∧ verseTotal .Arabic v0_112 = 5130 := ⟨rfl, rfl⟩

/-- 9:114 (Pym 88, 4535). -/
def v0_113 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Alif, .Ra],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ain, .Nun],
    [.Mim, .Waw, .Ain, .Dal, .Ha],
    [.Waw, .Ain, .Dal, .Ha, .Alif],
    [.Alif, .Ya, .Alif, .Ha],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ain, .Dal, .Waw],
    [.Lam, .Lam, .Ha],
    [.Ta, .Ba, .Ra, .Alif],
    [.Mim, .Nun, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Lam, .Alif, .Waw, .Alif, .Ha],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 88 ∧ verseTotal .Arabic v0_113 = 4535 := ⟨rfl, rfl⟩

/-- 9:115 (Pym 61, 3835). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Dad, .Lam],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Ha, .Dal, .Alif, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Ta, .Qaf, .Waw, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 61 ∧ verseTotal .Arabic v0_114 = 3835 := ⟨rfl, rfl⟩

/-- 9:116 (Pym 61, 3199). -/
def v0_115 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 61 ∧ verseTotal .Arabic v0_115 = 3199 := ⟨rfl, rfl⟩

/-- 9:117 (Pym 109, 7066). -/
def v0_116 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Ha, .Alif, .Jim, .Ra, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Sad, .Alif, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Ha],
    [.Fa, .Ya],
    [.Seen, .Alif, .Ain, .Ha],
    [.Alif, .Lam, .Ain, .Seen, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Dal],
    [.Ya, .Zay, .Ya, .Ghain],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ta, .Alif, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Ba, .Ha, .Mim],
    [.Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 109 ∧ verseTotal .Arabic v0_116 = 7066 := ⟨rfl, rfl⟩

/-- 9:118 (Pym 127, 12413). -/
def v0_117 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Tha, .Lam, .Alif, .Tha, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Lam, .Fa, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Dad, .Alif, .Qaf, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Mim, .Alif],
    [.Ra, .Hha, .Ba, .Ta],
    [.Waw, .Dad, .Alif, .Qaf, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Zah, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Mim, .Lam, .Jim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Tha, .Mim],
    [.Ta, .Alif, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Ya, .Ta, .Waw, .Ba, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ta, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 127 ∧ verseTotal .Arabic v0_117 = 12413 := ⟨rfl, rfl⟩

/-- 9:119 (Pym 41, 1976). -/
def v0_118 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 41 ∧ verseTotal .Arabic v0_118 = 1976 := ⟨rfl, rfl⟩

/-- 9:120 (Pym 199, 12774). -/
def v0_119 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Alif, .Ha, .Lam],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Waw, .Mim, .Nun],
    [.Hha, .Waw, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Lam, .Fa, .Waw, .Alif],
    [.Ain, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ra, .Ghain, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Zah, .Mim, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ba],
    [.Waw, .Lam, .Alif],
    [.Mim, .Kha, .Mim, .Sad, .Ha],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Tta, .Ya, .Waw, .Nun],
    [.Mim, .Waw, .Tta, .Ya, .Alif],
    [.Ya, .Ghain, .Ya, .Zah],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Alif, .Lam, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ain, .Dal, .Waw],
    [.Nun, .Ya, .Lam, .Alif],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Lam, .Ha, .Mim],
    [.Ba, .Ha],
    [.Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ya, .Ain],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 199 ∧ verseTotal .Arabic v0_119 = 12774 := ⟨rfl, rfl⟩

/-- 9:121 (Pym 77, 3595). -/
def v0_120 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Nun, .Fa, .Qaf, .Ha],
    [.Sad, .Ghain, .Ya, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Qaf, .Tta, .Ain, .Waw, .Nun],
    [.Waw, .Alif, .Dal, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Lam, .Ha, .Mim],
    [.Lam, .Ya, .Jim, .Zay, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Seen, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 77 ∧ verseTotal .Arabic v0_120 = 3595 := ⟨rfl, rfl⟩

/-- 9:122 (Pym 102, 6294). -/
def v0_121 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Lam, .Ya, .Nun, .Fa, .Ra, .Waw, .Alif],
    [.Kaf, .Alif, .Fa, .Ha],
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Nun, .Fa, .Ra],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Fa, .Ra, .Qaf, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Lam, .Ya, .Ta, .Fa, .Qaf, .Ha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Lam, .Ya, .Nun, .Dhal, .Ra, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Ra, .Jim, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Hha, .Dhal, .Ra, .Waw, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 102 ∧ verseTotal .Arabic v0_121 = 6294 := ⟨rfl, rfl⟩

/-- 9:123 (Pym 78, 5981). -/
def v0_122 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Waw, .Lam, .Ya, .Jim, .Dal, .Waw, .Alif],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Ghain, .Lam, .Zah, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 78 ∧ verseTotal .Arabic v0_122 = 5981 := ⟨rfl, rfl⟩

/-- 9:124 (Pym 82, 5990). -/
def v0_123 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Seen, .Waw, .Ra, .Ha],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Ya, .Kaf, .Mim],
    [.Zay, .Alif, .Dal, .Ta, .Ha],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Alif],
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Zay, .Alif, .Dal, .Ta, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ba, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 82 ∧ verseTotal .Arabic v0_123 = 5990 := ⟨rfl, rfl⟩

/-- 9:125 (Pym 54, 4164). -/
def v0_124 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Fa, .Zay, .Alif, .Dal, .Ta, .Ha, .Mim],
    [.Ra, .Jim, .Seen, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Jim, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Alif, .Ta, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 54 ∧ verseTotal .Arabic v0_124 = 4164 := ⟨rfl, rfl⟩

/-- 9:126 (Pym 56, 4312). -/
def v0_125 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Alif],
    [.Ya, .Ra, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ya, .Fa, .Ta, .Nun, .Waw, .Nun],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Ain, .Alif, .Mim],
    [.Mim, .Ra, .Ha],
    [.Alif, .Waw],
    [.Mim, .Ra, .Ta, .Ya, .Nun],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ta, .Waw, .Ba, .Waw, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 56 ∧ verseTotal .Arabic v0_125 = 4312 := ⟨rfl, rfl⟩

/-- 9:127 (Pym 79, 7010). -/
def v0_126 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Seen, .Waw, .Ra, .Ha],
    [.Nun, .Zah, .Ra],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Ha, .Lam],
    [.Ya, .Ra, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal],
    [.Tha, .Mim],
    [.Alif, .Nun, .Sad, .Ra, .Fa, .Waw, .Alif],
    [.Sad, .Ra, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 79 ∧ verseTotal .Arabic v0_126 = 7010 := ⟨rfl, rfl⟩

/-- 9:128 (Pym 60, 2898). -/
def v0_127 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Ain, .Zay, .Ya, .Zay],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Alif],
    [.Ain, .Nun, .Ta, .Mim],
    [.Hha, .Ra, .Ya, .Sad],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 60 ∧ verseTotal .Arabic v0_127 = 2898 := ⟨rfl, rfl⟩

/-- 9:129 (Pym 54, 3882). -/
def v0_128 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Qaf, .Lam],
    [.Hha, .Seen, .Ba, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Ta],
    [.Waw, .Ha, .Waw],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 54 ∧ verseTotal .Arabic v0_128 = 3882 := ⟨rfl, rfl⟩
