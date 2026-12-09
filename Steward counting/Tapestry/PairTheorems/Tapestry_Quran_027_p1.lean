/-!
# The Tapestry — Quran 027, part 1 of 1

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


/-- 27:1 (Pym 43, 2630). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Tta, .Seen],
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 43 ∧ verseTotal .Arabic v0_0 = 2630 := ⟨rfl, rfl⟩

/-- 27:2 (Pym 16, 793). -/
def v0_1 : VerseOf .Arabic := [
    [.Ha, .Dal, .Ya],
    [.Waw, .Ba, .Shin, .Ra, .Ya],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 16 ∧ verseTotal .Arabic v0_1 = 793 := ⟨rfl, rfl⟩

/-- 27:3 (Pym 47, 2863). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Ya, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Ya, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 47 ∧ verseTotal .Arabic v0_2 = 2863 := ⟨rfl, rfl⟩

/-- 27:4 (Pym 45, 2510). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Zay, .Ya, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Ya, .Ain, .Mim, .Ha, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 45 ∧ verseTotal .Arabic v0_3 = 2510 := ⟨rfl, rfl⟩

/-- 27:5 (Pym 43, 3775). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 43 ∧ verseTotal .Arabic v0_4 = 3775 := ⟨rfl, rfl⟩

/-- 27:6 (Pym 28, 1431). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Kaf],
    [.Lam, .Ta, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun],
    [.Hha, .Kaf, .Ya, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 28 ∧ verseTotal .Arabic v0_5 = 1431 := ⟨rfl, rfl⟩

/-- 27:7 (Pym 65, 4999). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Seen, .Ta],
    [.Nun, .Alif, .Ra, .Alif],
    [.Seen, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ba, .Kha, .Ba, .Ra],
    [.Alif, .Waw],
    [.Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Shin, .Ha, .Alif, .Ba],
    [.Qaf, .Ba, .Seen],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Sad, .Tta, .Lam, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 65 ∧ verseTotal .Arabic v0_6 = 4999 := ⟨rfl, rfl⟩

/-- 27:8 (Pym 56, 1746). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Alif],
    [.Nun, .Waw, .Dal, .Ya],
    [.Alif, .Nun],
    [.Ba, .Waw, .Ra, .Kaf],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Mim, .Nun],
    [.Hha, .Waw, .Lam, .Ha, .Alif],
    [.Waw, .Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 56 ∧ verseTotal .Arabic v0_7 = 1746 := ⟨rfl, rfl⟩

/-- 27:9 (Pym 28, 535). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Ha],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 28 ∧ verseTotal .Arabic v0_8 = 535 := ⟨rfl, rfl⟩

/-- 27:10 (Pym 74, 4652). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf],
    [.Ain, .Sad, .Alif, .Kaf],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ha, .Alif],
    [.Ta, .Ha, .Ta, .Zay],
    [.Kaf, .Alif, .Nun, .Ha, .Alif],
    [.Jim, .Alif, .Nun],
    [.Waw, .Lam, .Ya],
    [.Mim, .Dal, .Ba, .Ra, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ain, .Qaf, .Ba],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Alif, .Nun, .Ya],
    [.Lam, .Alif],
    [.Ya, .Kha, .Alif, .Fa],
    [.Lam, .Dal, .Ya],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 74 ∧ verseTotal .Arabic v0_9 = 4652 := ⟨rfl, rfl⟩

/-- 27:11 (Pym 35, 3615). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Zah, .Lam, .Mim],
    [.Tha, .Mim],
    [.Ba, .Dal, .Lam],
    [.Hha, .Seen, .Nun, .Alif],
    [.Ba, .Ain, .Dal],
    [.Seen, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 35 ∧ verseTotal .Arabic v0_10 = 3615 := ⟨rfl, rfl⟩

/-- 27:12 (Pym 72, 6442). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dal, .Kha, .Lam],
    [.Ya, .Dal, .Kaf],
    [.Fa, .Ya],
    [.Jim, .Ya, .Ba, .Kaf],
    [.Ta, .Kha, .Ra, .Jim],
    [.Ba, .Ya, .Dad, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Seen, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ta, .Seen, .Ain],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 72 ∧ verseTotal .Arabic v0_11 = 6442 := ⟨rfl, rfl⟩

/-- 27:13 (Pym 36, 2615). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Mim, .Ba, .Sad, .Ra, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 36 ∧ verseTotal .Arabic v0_12 = 2615 := ⟨rfl, rfl⟩

/-- 27:14 (Pym 58, 4254). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Jim, .Hha, .Dal, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Ya, .Qaf, .Nun, .Ta, .Ha, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Zah, .Lam, .Mim, .Alif],
    [.Waw, .Ain, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 58 ∧ verseTotal .Arabic v0_13 = 4254 := ⟨rfl, rfl⟩

/-- 27:15 (Pym 69, 4188). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Waw, .Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Ain, .Lam, .Mim, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Alif],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Dad, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 69 ∧ verseTotal .Arabic v0_14 = 4188 := ⟨rfl, rfl⟩

/-- 27:16 (Pym 77, 4668). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ra, .Tha],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Mim, .Nun, .Alif],
    [.Mim, .Nun, .Tta, .Qaf],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Waw, .Alif, .Waw, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 77 ∧ verseTotal .Arabic v0_15 = 4668 := ⟨rfl, rfl⟩

/-- 27:17 (Pym 43, 1655). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Hha, .Shin, .Ra],
    [.Lam, .Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Jim, .Nun, .Waw, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ra],
    [.Fa, .Ha, .Mim],
    [.Ya, .Waw, .Zay, .Ain, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 43 ∧ verseTotal .Arabic v0_16 = 1655 := ⟨rfl, rfl⟩

/-- 27:18 (Pym 85, 4699). -/
def v0_17 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ta, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Waw, .Alif, .Dal],
    [.Alif, .Lam, .Nun, .Mim, .Lam],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Nun, .Mim, .Lam, .Ha],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Mim, .Lam],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Mim, .Seen, .Alif, .Kaf, .Nun, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ya, .Hha, .Tta, .Mim, .Nun, .Kaf, .Mim],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 85 ∧ verseTotal .Arabic v0_17 = 4699 := ⟨rfl, rfl⟩

/-- 27:19 (Pym 106, 8070). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Ta, .Ba, .Seen, .Mim],
    [.Dad, .Alif, .Hha, .Kaf, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Lam, .Ha, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Waw, .Zay, .Ain, .Nun, .Ya],
    [.Alif, .Nun],
    [.Alif, .Shin, .Kaf, .Ra],
    [.Nun, .Ain, .Mim, .Ta, .Kaf],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Nun, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya],
    [.Waw, .Ain, .Lam, .Ya],
    [.Waw, .Alif, .Lam, .Dal, .Ya],
    [.Waw, .Alif, .Nun],
    [.Alif, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Ta, .Ra, .Dad, .Alif, .Ha],
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Nun, .Ya],
    [.Ba, .Ra, .Hha, .Mim, .Ta, .Kaf],
    [.Fa, .Ya],
    [.Ain, .Ba, .Alif, .Dal, .Kaf],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 106 ∧ verseTotal .Arabic v0_18 = 8070 := ⟨rfl, rfl⟩

/-- 27:20 (Pym 44, 2729). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Ta, .Fa, .Qaf, .Dal],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Mim, .Alif],
    [.Lam, .Ya],
    [.Lam, .Alif],
    [.Alif, .Ra, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ha, .Dal],
    [.Alif, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Ya, .Ba, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 44 ∧ verseTotal .Arabic v0_19 = 2729 := ⟨rfl, rfl⟩

/-- 27:21 (Pym 45, 3526). -/
def v0_20 : VerseOf .Arabic := [
    [.Lam, .Alif, .Ain, .Dhal, .Ba, .Nun, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Alif, .Waw],
    [.Lam, .Alif, .Dhal, .Ba, .Hha, .Nun, .Ha],
    [.Alif, .Waw],
    [.Lam, .Ya, .Alif, .Ta, .Ya, .Nun, .Ya],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 45 ∧ verseTotal .Arabic v0_20 = 3526 := ⟨rfl, rfl⟩

/-- 27:22 (Pym 47, 3919). -/
def v0_21 : VerseOf .Arabic := [
    [.Fa, .Mim, .Kaf, .Tha],
    [.Ghain, .Ya, .Ra],
    [.Ba, .Ain, .Ya, .Dal],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Hha, .Tta, .Ta],
    [.Ba, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Hha, .Tta],
    [.Ba, .Ha],
    [.Waw, .Jim, .Ya, .Ta, .Kaf],
    [.Mim, .Nun],
    [.Seen, .Ba, .Alif],
    [.Ba, .Nun, .Ba, .Alif],
    [.Ya, .Qaf, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 47 ∧ verseTotal .Arabic v0_21 = 3919 := ⟨rfl, rfl⟩

/-- 27:23 (Pym 42, 4162). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Waw, .Jim, .Dal, .Ta],
    [.Alif, .Mim, .Ra, .Alif, .Ha],
    [.Ta, .Mim, .Lam, .Kaf, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Ta, .Ya, .Ta],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Lam, .Ha, .Alif],
    [.Ain, .Ra, .Shin],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 42 ∧ verseTotal .Arabic v0_22 = 4162 := ⟨rfl, rfl⟩

/-- 27:24 (Pym 77, 3225). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Jim, .Dal, .Ta, .Ha, .Alif],
    [.Waw, .Qaf, .Waw, .Mim, .Ha, .Alif],
    [.Ya, .Seen, .Jim, .Dal, .Waw, .Nun],
    [.Lam, .Lam, .Shin, .Mim, .Seen],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Zay, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Sad, .Dal, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 77 ∧ verseTotal .Arabic v0_23 = 3225 := ⟨rfl, rfl⟩

/-- 27:25 (Pym 62, 6022). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ya, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Kha, .Ba, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Kha, .Fa, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ain, .Lam, .Nun, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 62 ∧ verseTotal .Arabic v0_24 = 6022 := ⟨rfl, rfl⟩

/-- 27:26 (Pym 27, 2030). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 27 ∧ verseTotal .Arabic v0_25 = 2030 := ⟨rfl, rfl⟩

/-- 27:27 (Pym 28, 3401). -/
def v0_26 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Seen, .Nun, .Nun, .Zah, .Ra],
    [.Alif, .Sad, .Dal, .Qaf, .Ta],
    [.Alif, .Mim],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 28 ∧ verseTotal .Arabic v0_26 = 3401 := ⟨rfl, rfl⟩

/-- 27:28 (Pym 47, 5604). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Ha, .Ba],
    [.Ba, .Kaf, .Ta, .Alif, .Ba, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Alif, .Lam, .Qaf, .Ha],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ta, .Waw, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 47 ∧ verseTotal .Arabic v0_27 = 5604 := ⟨rfl, rfl⟩

/-- 27:29 (Pym 33, 1597). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Nun, .Ya],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 33 ∧ verseTotal .Arabic v0_28 = 1597 := ⟨rfl, rfl⟩

/-- 27:30 (Pym 34, 1185). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Alif, .Nun, .Ha],
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 34 ∧ verseTotal .Arabic v0_29 = 1185 := ⟨rfl, rfl⟩

/-- 27:31 (Pym 23, 1352). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Waw, .Alif, .Ta, .Waw, .Nun, .Ya],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 23 ∧ verseTotal .Arabic v0_30 = 1352 := ⟨rfl, rfl⟩

/-- 27:32 (Pym 50, 3670). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Fa, .Ta, .Waw, .Nun, .Ya],
    [.Fa, .Ya],
    [.Alif, .Mim, .Ra, .Ya],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Qaf, .Alif, .Tta, .Ain, .Ha],
    [.Alif, .Mim, .Ra, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ta, .Shin, .Ha, .Dal, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 50 ∧ verseTotal .Arabic v0_31 = 3670 := ⟨rfl, rfl⟩

/-- 27:33 (Pym 53, 3853). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Hha, .Nun],
    [.Alif, .Waw, .Lam, .Waw],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Waw],
    [.Ba, .Alif, .Seen],
    [.Shin, .Dal, .Ya, .Dal],
    [.Waw, .Alif, .Lam, .Alif, .Mim, .Ra],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Ya],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ta, .Alif, .Mim, .Ra, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 53 ∧ verseTotal .Arabic v0_32 = 3853 := ⟨rfl, rfl⟩

/-- 27:34 (Pym 61, 4523). -/
def v0_33 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Waw, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Fa, .Seen, .Dal, .Waw, .Ha, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Alif, .Ain, .Zay, .Ha],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Alif, .Dhal, .Lam, .Ha],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 61 ∧ verseTotal .Arabic v0_33 = 4523 := ⟨rfl, rfl⟩

/-- 27:35 (Pym 39, 2492). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ya],
    [.Mim, .Ra, .Seen, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Ha, .Dal, .Ya, .Ha],
    [.Fa, .Nun, .Alif, .Zah, .Ra, .Ha],
    [.Ba, .Mim],
    [.Ya, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 39 ∧ verseTotal .Arabic v0_34 = 2492 := ⟨rfl, rfl⟩

/-- 27:36 (Pym 69, 4852). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ta, .Mim, .Dal, .Waw, .Nun, .Nun],
    [.Ba, .Mim, .Alif, .Lam],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Nun, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Mim, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Ha, .Dal, .Ya, .Ta, .Kaf, .Mim],
    [.Ta, .Fa, .Ra, .Hha, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 69 ∧ verseTotal .Arabic v0_35 = 4852 := ⟨rfl, rfl⟩

/-- 27:37 (Pym 60, 4551). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Lam, .Nun, .Alif, .Ta, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Jim, .Nun, .Waw, .Dal],
    [.Lam, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Lam, .Ha, .Mim],
    [.Ba, .Ha, .Alif],
    [.Waw, .Lam, .Nun, .Kha, .Ra, .Jim, .Nun, .Ha, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Dhal, .Lam, .Ha],
    [.Waw, .Ha, .Mim],
    [.Sad, .Alif, .Ghain, .Ra, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 60 ∧ verseTotal .Arabic v0_36 = 4551 := ⟨rfl, rfl⟩

/-- 27:38 (Pym 47, 2281). -/
def v0_37 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Ya, .Kaf, .Mim],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Ya],
    [.Ba, .Ain, .Ra, .Shin, .Ha, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Waw, .Nun, .Ya],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 47 ∧ verseTotal .Arabic v0_37 = 2281 := ⟨rfl, rfl⟩

/-- 27:39 (Pym 55, 3004). -/
def v0_38 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ain, .Fa, .Ra, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ta, .Ya, .Kaf],
    [.Ba, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Mim, .Nun],
    [.Mim, .Qaf, .Alif, .Mim, .Kaf],
    [.Waw, .Alif, .Nun, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Lam, .Qaf, .Waw, .Ya],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 55 ∧ verseTotal .Arabic v0_38 = 3004 := ⟨rfl, rfl⟩

/-- 27:40 (Pym 136, 11292). -/
def v0_39 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ain, .Nun, .Dal, .Ha],
    [.Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ta, .Ya, .Kaf],
    [.Ba, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Ra, .Ta, .Dal],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Tta, .Ra, .Fa, .Kaf],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ha],
    [.Mim, .Seen, .Ta, .Qaf, .Ra, .Alif],
    [.Ain, .Nun, .Dal, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam],
    [.Ra, .Ba, .Ya],
    [.Lam, .Ya, .Ba, .Lam, .Waw, .Nun, .Ya],
    [.Alif, .Alif, .Shin, .Kaf, .Ra],
    [.Alif, .Mim],
    [.Alif, .Kaf, .Fa, .Ra],
    [.Waw, .Mim, .Nun],
    [.Shin, .Kaf, .Ra],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Shin, .Kaf, .Ra],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Fa, .Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ghain, .Nun, .Ya],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 136 ∧ verseTotal .Arabic v0_39 = 11292 := ⟨rfl, rfl⟩

/-- 27:41 (Pym 47, 4944). -/
def v0_40 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Nun, .Kaf, .Ra, .Waw, .Alif],
    [.Lam, .Ha, .Alif],
    [.Ain, .Ra, .Shin, .Ha, .Alif],
    [.Nun, .Nun, .Zah, .Ra],
    [.Alif, .Ta, .Ha, .Ta, .Dal, .Ya],
    [.Alif, .Mim],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 47 ∧ verseTotal .Arabic v0_40 = 4944 := ⟨rfl, rfl⟩

/-- 27:42 (Pym 59, 3811). -/
def v0_41 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta],
    [.Qaf, .Ya, .Lam],
    [.Alif, .Ha, .Kaf, .Dhal, .Alif],
    [.Ain, .Ra, .Shin, .Kaf],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Kaf, .Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Waw, .Alif, .Waw, .Ta, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 59 ∧ verseTotal .Arabic v0_41 = 3811 := ⟨rfl, rfl⟩

/-- 27:43 (Pym 43, 2435). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Sad, .Dal, .Ha, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Ta, .Ain, .Ba, .Dal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha, .Alif],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 43 ∧ verseTotal .Arabic v0_42 = 2435 := ⟨rfl, rfl⟩

/-- 27:44 (Pym 110, 8600). -/
def v0_43 : VerseOf .Arabic := [
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Alif],
    [.Alif, .Dal, .Kha, .Lam, .Ya],
    [.Alif, .Lam, .Sad, .Ra, .Hha],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ta, .Ha],
    [.Hha, .Seen, .Ba, .Ta, .Ha],
    [.Lam, .Jim, .Ha],
    [.Waw, .Kaf, .Shin, .Fa, .Ta],
    [.Ain, .Nun],
    [.Seen, .Alif, .Qaf, .Ya, .Ha, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ha],
    [.Sad, .Ra, .Hha],
    [.Mim, .Mim, .Ra, .Dal],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Alif, .Ra, .Ya, .Ra],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Zah, .Lam, .Mim, .Ta],
    [.Nun, .Fa, .Seen, .Ya],
    [.Waw, .Alif, .Seen, .Lam, .Mim, .Ta],
    [.Mim, .Ain],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 110 ∧ verseTotal .Arabic v0_43 = 8600 := ⟨rfl, rfl⟩

/-- 27:45 (Pym 58, 4515). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Tha, .Mim, .Waw, .Dal],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Fa, .Ra, .Ya, .Qaf, .Alif, .Nun],
    [.Ya, .Kha, .Ta, .Sad, .Mim, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 58 ∧ verseTotal .Arabic v0_44 = 4515 := ⟨rfl, rfl⟩

/-- 27:46 (Pym 61, 5004). -/
def v0_45 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Mim],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Lam, .Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 61 ∧ verseTotal .Arabic v0_45 = 5004 := ⟨rfl, rfl⟩

/-- 27:47 (Pym 51, 2915). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Tta, .Ya, .Ra, .Nun, .Alif],
    [.Ba, .Kaf],
    [.Waw, .Ba, .Mim, .Nun],
    [.Mim, .Ain, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Tta, .Alif, .Ya, .Ra, .Kaf, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Ta, .Fa, .Ta, .Nun, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 51 ∧ verseTotal .Arabic v0_46 = 2915 := ⟨rfl, rfl⟩

/-- 27:48 (Pym 42, 2619). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Ta, .Seen, .Ain, .Ha],
    [.Ra, .Ha, .Tta],
    [.Ya, .Fa, .Seen, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ya, .Sad, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 42 ∧ verseTotal .Arabic v0_47 = 2619 := ⟨rfl, rfl⟩

/-- 27:49 (Pym 68, 3171). -/
def v0_48 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ta, .Qaf, .Alif, .Seen, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Nun, .Ba, .Ya, .Ta, .Nun, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Tha, .Mim],
    [.Lam, .Nun, .Qaf, .Waw, .Lam, .Nun],
    [.Lam, .Waw, .Lam, .Ya, .Ha],
    [.Mim, .Alif],
    [.Shin, .Ha, .Dal, .Nun, .Alif],
    [.Mim, .Ha, .Lam, .Kaf],
    [.Alif, .Ha, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Sad, .Alif, .Dal, .Qaf, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 68 ∧ verseTotal .Arabic v0_48 = 3171 := ⟨rfl, rfl⟩

/-- 27:50 (Pym 31, 1830). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Mim, .Kaf, .Ra, .Waw, .Alif],
    [.Mim, .Kaf, .Ra, .Alif],
    [.Waw, .Mim, .Kaf, .Ra, .Nun, .Alif],
    [.Mim, .Kaf, .Ra, .Alif],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 31 ∧ verseTotal .Arabic v0_49 = 1830 := ⟨rfl, rfl⟩

/-- 27:51 (Pym 43, 2658). -/
def v0_50 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Mim, .Kaf, .Ra, .Ha, .Mim],
    [.Alif, .Nun, .Alif],
    [.Dal, .Mim, .Ra, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 43 ∧ verseTotal .Arabic v0_50 = 2658 := ⟨rfl, rfl⟩

/-- 27:52 (Pym 44, 3954). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Ta, .Lam, .Kaf],
    [.Ba, .Ya, .Waw, .Ta, .Ha, .Mim],
    [.Kha, .Alif, .Waw, .Ya, .Ha],
    [.Ba, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 44 ∧ verseTotal .Arabic v0_51 = 3954 := ⟨rfl, rfl⟩

/-- 27:53 (Pym 28, 1660). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 28 ∧ verseTotal .Arabic v0_52 = 1660 := ⟨rfl, rfl⟩

/-- 27:54 (Pym 39, 3593). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Tta, .Alif],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 39 ∧ verseTotal .Arabic v0_53 = 3593 := ⟨rfl, rfl⟩

/-- 27:55 (Pym 47, 3045). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Ya, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Shin, .Ha, .Waw, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Ta, .Jim, .Ha, .Lam, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 47 ∧ verseTotal .Arabic v0_54 = 3045 := ⟨rfl, rfl⟩

/-- 27:56 (Pym 58, 3211). -/
def v0_55 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Jim, .Waw, .Alif, .Ba],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Alif, .Lam],
    [.Lam, .Waw, .Tta],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Alif, .Seen],
    [.Ya, .Ta, .Tta, .Ha, .Ra, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 58 ∧ verseTotal .Arabic v0_55 = 3211 := ⟨rfl, rfl⟩

/-- 27:57 (Pym 39, 2671). -/
def v0_56 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ha],
    [.Qaf, .Dal, .Ra, .Nun, .Alif, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 39 ∧ verseTotal .Arabic v0_56 = 2671 := ⟨rfl, rfl⟩

/-- 27:58 (Pym 31, 2184). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Tta, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Tta, .Ra, .Alif],
    [.Fa, .Seen, .Alif, .Alif],
    [.Mim, .Tta, .Ra],
    [.Alif, .Lam, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 31 ∧ verseTotal .Arabic v0_57 = 2184 := ⟨rfl, rfl⟩

/-- 27:59 (Pym 49, 3092). -/
def v0_58 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Waw, .Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Sad, .Tta, .Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 49 ∧ verseTotal .Arabic v0_58 = 3092 := ⟨rfl, rfl⟩

/-- 27:60 (Pym 104, 6904). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Ba, .Ha],
    [.Hha, .Dal, .Alif, .Ya, .Qaf],
    [.Dhal, .Alif, .Ta],
    [.Ba, .Ha, .Jim, .Ha],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Nun, .Ba, .Ta, .Waw, .Alif],
    [.Shin, .Jim, .Ra, .Ha, .Alif],
    [.Alif, .Alif, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Dal, .Lam, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 104 ∧ verseTotal .Arabic v0_59 = 6904 := ⟨rfl, rfl⟩

/-- 27:61 (Pym 89, 4924). -/
def v0_60 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Ra, .Alif, .Ra, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Kha, .Lam, .Alif, .Lam, .Ha, .Alif],
    [.Alif, .Nun, .Ha, .Alif, .Ra, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Ha, .Alif],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Waw, .Jim, .Ain, .Lam],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Ba, .Hha, .Ra, .Ya, .Nun],
    [.Hha, .Alif, .Jim, .Zay, .Alif],
    [.Alif, .Alif, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 89 ∧ verseTotal .Arabic v0_60 = 4924 := ⟨rfl, rfl⟩

/-- 27:62 (Pym 70, 6216). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Ya, .Jim, .Ya, .Ba],
    [.Alif, .Lam, .Mim, .Dad, .Tta, .Ra],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Ain, .Alif, .Ha],
    [.Waw, .Ya, .Kaf, .Shin, .Fa],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Ya, .Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Kha, .Lam, .Fa, .Alif, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Alif, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 70 ∧ verseTotal .Arabic v0_61 = 6216 := ⟨rfl, rfl⟩

/-- 27:63 (Pym 82, 5496). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Ya, .Ha, .Dal, .Ya, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Ba, .Shin, .Ra, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Alif, .Alif, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ain, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 82 ∧ verseTotal .Arabic v0_62 = 5496 := ⟨rfl, rfl⟩

/-- 27:64 (Pym 78, 5132). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Ya, .Ba, .Dal, .Alif],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Alif, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Ha, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Ra, .Ha, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 78 ∧ verseTotal .Arabic v0_63 = 5132 := ⟨rfl, rfl⟩

/-- 27:65 (Pym 57, 4592). -/
def v0_64 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun],
    [.Alif, .Ya, .Alif, .Nun],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 57 ∧ verseTotal .Arabic v0_64 = 4592 := ⟨rfl, rfl⟩

/-- 27:66 (Pym 44, 2292). -/
def v0_65 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Dal, .Alif, .Ra, .Kaf],
    [.Ain, .Lam, .Mim, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ain, .Mim, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 44 ∧ verseTotal .Arabic v0_65 = 2292 := ⟨rfl, rfl⟩

/-- 27:67 (Pym 44, 3671). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Alif, .Dhal, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Alif, .Ya, .Nun, .Alif],
    [.Lam, .Mim, .Kha, .Ra, .Jim, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 44 ∧ verseTotal .Arabic v0_66 = 3671 := ⟨rfl, rfl⟩

/-- 27:68 (Pym 47, 2566). -/
def v0_67 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Waw, .Ain, .Dal, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Nun, .Hha, .Nun],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 47 ∧ verseTotal .Arabic v0_67 = 2566 := ⟨rfl, rfl⟩

/-- 27:69 (Pym 40, 3500). -/
def v0_68 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 40 ∧ verseTotal .Arabic v0_68 = 3500 := ⟨rfl, rfl⟩

/-- 27:70 (Pym 32, 2571). -/
def v0_69 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Fa, .Ya],
    [.Dad, .Ya, .Qaf],
    [.Mim, .Mim, .Alif],
    [.Ya, .Mim, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 32 ∧ verseTotal .Arabic v0_69 = 2571 := ⟨rfl, rfl⟩

/-- 27:71 (Pym 30, 2291). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 30 ∧ verseTotal .Arabic v0_70 = 2291 := ⟨rfl, rfl⟩

/-- 27:72 (Pym 32, 3413). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Ra, .Dal, .Fa],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 32 ∧ verseTotal .Arabic v0_71 = 3413 := ⟨rfl, rfl⟩

/-- 27:73 (Pym 38, 3666). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Dhal, .Waw],
    [.Fa, .Dad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 38 ∧ verseTotal .Arabic v0_72 = 3666 := ⟨rfl, rfl⟩

/-- 27:74 (Pym 31, 1578). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Nun, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 31 ∧ verseTotal .Arabic v0_73 = 1578 := ⟨rfl, rfl⟩

/-- 27:75 (Pym 37, 3063). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Alif, .Ya, .Ba, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 37 ∧ verseTotal .Arabic v0_74 = 3063 := ⟨rfl, rfl⟩

/-- 27:76 (Pym 47, 4601). -/
def v0_75 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ya, .Qaf, .Sad],
    [.Ain, .Lam, .Ya],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 47 ∧ verseTotal .Arabic v0_75 = 4601 := ⟨rfl, rfl⟩

/-- 27:77 (Pym 21, 626). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 21 ∧ verseTotal .Arabic v0_76 = 626 := ⟨rfl, rfl⟩

/-- 27:78 (Pym 34, 1698). -/
def v0_77 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 34 ∧ verseTotal .Arabic v0_77 = 1698 := ⟨rfl, rfl⟩

/-- 27:79 (Pym 28, 1165). -/
def v0_78 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 28 ∧ verseTotal .Arabic v0_78 = 1165 := ⟨rfl, rfl⟩

/-- 27:80 (Pym 45, 3085). -/
def v0_79 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf],
    [.Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Sad, .Mim],
    [.Alif, .Lam, .Dal, .Ain, .Alif, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Waw, .Lam, .Waw, .Alif],
    [.Mim, .Dal, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 45 ∧ verseTotal .Arabic v0_79 = 3085 := ⟨rfl, rfl⟩

/-- 27:81 (Pym 56, 3762). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Ha, .Alif, .Dal, .Ya],
    [.Alif, .Lam, .Ain, .Mim, .Ya],
    [.Ain, .Nun],
    [.Dad, .Lam, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Ha, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 56 ∧ verseTotal .Arabic v0_80 = 3762 := ⟨rfl, rfl⟩

/-- 27:82 (Pym 70, 4794). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Waw, .Qaf, .Ain],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Dal, .Alif, .Ba, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ta, .Kaf, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 70 ∧ verseTotal .Arabic v0_81 = 4794 := ⟨rfl, rfl⟩

/-- 27:83 (Pym 42, 2497). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Nun, .Hha, .Shin, .Ra],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Fa, .Waw, .Jim, .Alif],
    [.Mim, .Mim, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Ha, .Mim],
    [.Ya, .Waw, .Zay, .Ain, .Waw, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 42 ∧ verseTotal .Arabic v0_82 = 2497 := ⟨rfl, rfl⟩

/-- 27:84 (Pym 57, 5358). -/
def v0_83 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Kaf, .Dhal, .Ba, .Ta, .Mim],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ya],
    [.Waw, .Lam, .Mim],
    [.Ta, .Hha, .Ya, .Tta, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Ain, .Lam, .Mim, .Alif],
    [.Alif, .Mim, .Alif, .Dhal, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 57 ∧ verseTotal .Arabic v0_83 = 5358 := ⟨rfl, rfl⟩

/-- 27:85 (Pym 33, 1905). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Waw, .Qaf, .Ain],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Tta, .Qaf, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 33 ∧ verseTotal .Arabic v0_84 = 1905 := ⟨rfl, rfl⟩

/-- 27:86 (Pym 64, 3164). -/
def v0_85 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Lam, .Ya, .Seen, .Kaf, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Ba, .Sad, .Ra, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 64 ∧ verseTotal .Arabic v0_85 = 3164 := ⟨rfl, rfl⟩

/-- 27:87 (Pym 66, 5216). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Fa, .Fa, .Zay, .Ain],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Lam],
    [.Alif, .Ta, .Waw, .Ha],
    [.Dal, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 66 ∧ verseTotal .Arabic v0_86 = 5216 := ⟨rfl, rfl⟩

/-- 27:88 (Pym 71, 5691). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ta, .Hha, .Seen, .Ba, .Ha, .Alif],
    [.Jim, .Alif, .Mim, .Dal, .Ha],
    [.Waw, .Ha, .Ya],
    [.Ta, .Mim, .Ra],
    [.Mim, .Ra],
    [.Alif, .Lam, .Seen, .Hha, .Alif, .Ba],
    [.Sad, .Nun, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ta, .Qaf, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Alif, .Nun, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 71 ∧ verseTotal .Arabic v0_87 = 5691 := ⟨rfl, rfl⟩

/-- 27:89 (Pym 40, 2483). -/
def v0_88 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Fa, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Zay, .Ain],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 40 ∧ verseTotal .Arabic v0_88 = 2483 := ⟨rfl, rfl⟩

/-- 27:90 (Pym 52, 2838). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Fa, .Kaf, .Ba, .Ta],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Lam],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 52 ∧ verseTotal .Arabic v0_89 = 2838 := ⟨rfl, rfl⟩

/-- 27:91 (Pym 63, 4368). -/
def v0_90 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal],
    [.Ra, .Ba],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Ba, .Lam, .Dal, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Hha, .Ra, .Mim, .Ha, .Alif],
    [.Waw, .Lam, .Ha],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 63 ∧ verseTotal .Arabic v0_90 = 4368 := ⟨rfl, rfl⟩

/-- 27:92 (Pym 61, 4743). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Ta, .Lam, .Waw],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Ya],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Ya],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Dad, .Lam],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 61 ∧ verseTotal .Arabic v0_91 = 4743 := ⟨rfl, rfl⟩

/-- 27:93 (Pym 51, 4022). -/
def v0_92 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Seen, .Ya, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Fa, .Ta, .Ain, .Ra, .Fa, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 51 ∧ verseTotal .Arabic v0_92 = 4022 := ⟨rfl, rfl⟩
