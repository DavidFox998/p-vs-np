/-!
# The Tapestry — Quran 019, part 1 of 1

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


/-- 19:1 (Pym 24, 981). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Kaf, .Ha, .Ya, .Ain, .Sad]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 24 ∧ verseTotal .Arabic v0_0 = 981 := ⟨rfl, rfl⟩

/-- 19:2 (Pym 19, 2109). -/
def v0_1 : VerseOf .Arabic := [
    [.Dhal, .Kaf, .Ra],
    [.Ra, .Hha, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Ain, .Ba, .Dal, .Ha],
    [.Zay, .Kaf, .Ra, .Ya, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 19 ∧ verseTotal .Arabic v0_1 = 2109 := ⟨rfl, rfl⟩

/-- 19:3 (Pym 17, 1720). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya],
    [.Ra, .Ba, .Ha],
    [.Nun, .Dal, .Alif, .Alif],
    [.Kha, .Fa, .Ya, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 17 ∧ verseTotal .Arabic v0_2 = 1720 := ⟨rfl, rfl⟩

/-- 19:4 (Pym 52, 3875). -/
def v0_3 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Waw, .Ha, .Nun],
    [.Alif, .Lam, .Ain, .Zah, .Mim],
    [.Mim, .Nun, .Ya],
    [.Waw, .Alif, .Shin, .Ta, .Ain, .Lam],
    [.Alif, .Lam, .Ra, .Alif, .Seen],
    [.Shin, .Ya, .Ba, .Alif],
    [.Waw, .Lam, .Mim],
    [.Alif, .Kaf, .Nun],
    [.Ba, .Dal, .Ain, .Alif, .Ya, .Kaf],
    [.Ra, .Ba],
    [.Shin, .Qaf, .Ya, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 52 ∧ verseTotal .Arabic v0_3 = 3875 := ⟨rfl, rfl⟩

/-- 19:5 (Pym 52, 3451). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ya],
    [.Kha, .Fa, .Ta],
    [.Alif, .Lam, .Mim, .Waw, .Alif, .Lam, .Ya],
    [.Mim, .Nun],
    [.Waw, .Ra, .Alif, .Ya, .Ya],
    [.Waw, .Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ya],
    [.Ain, .Alif, .Qaf, .Ra, .Alif],
    [.Fa, .Ha, .Ba],
    [.Lam, .Ya],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Kaf],
    [.Waw, .Lam, .Ya, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 52 ∧ verseTotal .Arabic v0_4 = 3451 := ⟨rfl, rfl⟩

/-- 19:6 (Pym 30, 3123). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Ra, .Tha, .Nun, .Ya],
    [.Waw, .Ya, .Ra, .Tha],
    [.Mim, .Nun],
    [.Alif, .Lam],
    [.Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Waw, .Alif, .Jim, .Ain, .Lam, .Ha],
    [.Ra, .Ba],
    [.Ra, .Dad, .Ya, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 30 ∧ verseTotal .Arabic v0_5 = 3123 := ⟨rfl, rfl⟩

/-- 19:7 (Pym 45, 2681). -/
def v0_6 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Zay, .Kaf, .Ra, .Ya, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Ba, .Shin, .Ra, .Kaf],
    [.Ba, .Ghain, .Lam, .Alif, .Mim],
    [.Alif, .Seen, .Mim, .Ha],
    [.Ya, .Hha, .Ya, .Ya],
    [.Lam, .Mim],
    [.Nun, .Jim, .Ain, .Lam],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Seen, .Mim, .Ya, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 45 ∧ verseTotal .Arabic v0_6 = 2681 := ⟨rfl, rfl⟩

/-- 19:8 (Pym 52, 5458). -/
def v0_7 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ya],
    [.Ghain, .Lam, .Alif, .Mim],
    [.Waw, .Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ya],
    [.Ain, .Alif, .Qaf, .Ra, .Alif],
    [.Waw, .Qaf, .Dal],
    [.Ba, .Lam, .Ghain, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ba, .Ra],
    [.Ain, .Ta, .Ya, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 52 ∧ verseTotal .Arabic v0_7 = 5458 := ⟨rfl, rfl⟩

/-- 19:9 (Pym 43, 3739). -/
def v0_8 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Ha, .Ya, .Nun],
    [.Waw, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Ta, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Mim],
    [.Ta, .Kaf],
    [.Shin, .Ya, .Ya, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 43 ∧ verseTotal .Arabic v0_8 = 3739 := ⟨rfl, rfl⟩

/-- 19:10 (Pym 45, 2898). -/
def v0_9 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Jim, .Ain, .Lam],
    [.Lam, .Ya],
    [.Alif, .Ya, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ya, .Ta, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kaf, .Lam, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Tha, .Lam, .Alif, .Tha],
    [.Lam, .Ya, .Alif, .Lam],
    [.Seen, .Waw, .Ya, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 45 ∧ verseTotal .Arabic v0_9 = 2898 := ⟨rfl, rfl⟩

/-- 19:11 (Pym 46, 2449). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Kha, .Ra, .Jim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Ra, .Alif, .Ba],
    [.Fa, .Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Seen, .Ba, .Hha, .Waw, .Alif],
    [.Ba, .Kaf, .Ra, .Ha],
    [.Waw, .Ain, .Shin, .Ya, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 46 ∧ verseTotal .Arabic v0_10 = 2449 := ⟨rfl, rfl⟩

/-- 19:12 (Pym 34, 2591). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ya, .Hha, .Ya, .Ya],
    [.Kha, .Dhal],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Sad, .Ba, .Ya, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 34 ∧ verseTotal .Arabic v0_11 = 2591 := ⟨rfl, rfl⟩

/-- 19:13 (Pym 25, 918). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Hha, .Nun, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Alif],
    [.Waw, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ta, .Qaf, .Ya, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 25 ∧ verseTotal .Arabic v0_12 = 918 := ⟨rfl, rfl⟩

/-- 19:14 (Pym 26, 801). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Ba, .Ra, .Alif],
    [.Ba, .Waw, .Alif, .Lam, .Dal, .Ya, .Ha],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Jim, .Ba, .Alif, .Ra, .Alif],
    [.Ain, .Sad, .Ya, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 26 ∧ verseTotal .Arabic v0_13 = 801 := ⟨rfl, rfl⟩

/-- 19:15 (Pym 34, 1529). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ya, .Waw, .Mim],
    [.Waw, .Lam, .Dal],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Mim, .Waw, .Ta],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha],
    [.Hha, .Ya, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 34 ∧ verseTotal .Arabic v0_14 = 1529 := ⟨rfl, rfl⟩

/-- 19:16 (Pym 42, 4870). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Ta, .Ba, .Dhal, .Ta],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Shin, .Ra, .Qaf, .Ya, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 42 ∧ verseTotal .Arabic v0_15 = 4870 := ⟨rfl, rfl⟩

/-- 19:17 (Pym 51, 4791). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Kha, .Dhal, .Ta],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha, .Mim],
    [.Hha, .Jim, .Alif, .Ba, .Alif],
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Alif],
    [.Ra, .Waw, .Hha, .Nun, .Alif],
    [.Fa, .Ta, .Mim, .Tha, .Lam],
    [.Lam, .Ha, .Alif],
    [.Ba, .Shin, .Ra, .Alif],
    [.Seen, .Waw, .Ya, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 51 ∧ verseTotal .Arabic v0_16 = 4791 := ⟨rfl, rfl⟩

/-- 19:18 (Pym 30, 2842). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ain, .Waw, .Dhal],
    [.Ba, .Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Mim, .Nun, .Kaf],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Ta, .Qaf, .Ya, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 30 ∧ verseTotal .Arabic v0_17 = 2842 := ⟨rfl, rfl⟩

/-- 19:19 (Pym 32, 1991). -/
def v0_18 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ra, .Seen, .Waw, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif, .Ha, .Ba],
    [.Lam, .Kaf],
    [.Ghain, .Lam, .Alif, .Mim, .Alif],
    [.Zay, .Kaf, .Ya, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 32 ∧ verseTotal .Arabic v0_18 = 1991 := ⟨rfl, rfl⟩

/-- 19:20 (Pym 38, 3707). -/
def v0_19 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Nun, .Ya],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ya],
    [.Ghain, .Lam, .Alif, .Mim],
    [.Waw, .Lam, .Mim],
    [.Ya, .Mim, .Seen, .Seen, .Nun, .Ya],
    [.Ba, .Shin, .Ra],
    [.Waw, .Lam, .Mim],
    [.Alif, .Kaf],
    [.Ba, .Ghain, .Ya, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 38 ∧ verseTotal .Arabic v0_19 = 3707 := ⟨rfl, rfl⟩

/-- 19:21 (Pym 57, 3441). -/
def v0_20 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Ha, .Ya, .Nun],
    [.Waw, .Lam, .Nun, .Jim, .Ain, .Lam, .Ha],
    [.Alif, .Ya, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Mim, .Ra, .Alif],
    [.Mim, .Qaf, .Dad, .Ya, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 57 ∧ verseTotal .Arabic v0_20 = 3441 := ⟨rfl, rfl⟩

/-- 19:22 (Pym 24, 2516). -/
def v0_21 : VerseOf .Arabic := [
    [.Fa, .Hha, .Mim, .Lam, .Ta, .Ha],
    [.Fa, .Alif, .Nun, .Ta, .Ba, .Dhal, .Ta],
    [.Ba, .Ha],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Qaf, .Sad, .Ya, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 24 ∧ verseTotal .Arabic v0_21 = 2516 := ⟨rfl, rfl⟩

/-- 19:23 (Pym 57, 6172). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Alif, .Jim, .Alif, .Alif, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Kha, .Alif, .Dad],
    [.Alif, .Lam, .Ya],
    [.Jim, .Dhal, .Ain],
    [.Alif, .Lam, .Nun, .Kha, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Mim, .Ta],
    [.Qaf, .Ba, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Kaf, .Nun, .Ta],
    [.Nun, .Seen, .Ya, .Alif],
    [.Mim, .Nun, .Seen, .Ya, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 57 ∧ verseTotal .Arabic v0_22 = 6172 := ⟨rfl, rfl⟩

/-- 19:24 (Pym 38, 3081). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Nun, .Alif, .Dal, .Alif, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun, .Ya],
    [.Qaf, .Dal],
    [.Jim, .Ain, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Ta, .Hha, .Ta, .Kaf],
    [.Seen, .Ra, .Ya, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 38 ∧ verseTotal .Arabic v0_23 = 3081 := ⟨rfl, rfl⟩

/-- 19:25 (Pym 35, 2556). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Ha, .Zay, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Ba, .Jim, .Dhal, .Ain],
    [.Alif, .Lam, .Nun, .Kha, .Lam, .Ha],
    [.Ta, .Seen, .Alif, .Qaf, .Tta],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Ra, .Tta, .Ba, .Alif],
    [.Jim, .Nun, .Ya, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 35 ∧ verseTotal .Arabic v0_24 = 2556 := ⟨rfl, rfl⟩

/-- 19:26 (Pym 76, 5117). -/
def v0_25 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Lam, .Ya],
    [.Waw, .Alif, .Shin, .Ra, .Ba, .Ya],
    [.Waw, .Qaf, .Ra, .Ya],
    [.Ain, .Ya, .Nun, .Alif],
    [.Fa, .Alif, .Mim, .Alif],
    [.Ta, .Ra, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ba, .Shin, .Ra],
    [.Alif, .Hha, .Dal, .Alif],
    [.Fa, .Qaf, .Waw, .Lam, .Ya],
    [.Alif, .Nun, .Ya],
    [.Nun, .Dhal, .Ra, .Ta],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Sad, .Waw, .Mim, .Alif],
    [.Fa, .Lam, .Nun],
    [.Alif, .Kaf, .Lam, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Nun, .Seen, .Ya, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 76 ∧ verseTotal .Arabic v0_25 = 5117 := ⟨rfl, rfl⟩

/-- 19:27 (Pym 41, 3121). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Ta],
    [.Ba, .Ha],
    [.Qaf, .Waw, .Mim, .Ha, .Alif],
    [.Ta, .Hha, .Mim, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Ra, .Ya, .Mim],
    [.Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Ta],
    [.Shin, .Ya, .Ya, .Alif],
    [.Fa, .Ra, .Ya, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 41 ∧ verseTotal .Arabic v0_26 = 3121 := ⟨rfl, rfl⟩

/-- 19:28 (Pym 40, 3316). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Kha, .Ta],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Ba, .Waw, .Kaf],
    [.Alif, .Mim, .Ra, .Alif],
    [.Seen, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Mim, .Kaf],
    [.Ba, .Ghain, .Ya, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 40 ∧ verseTotal .Arabic v0_27 = 3316 := ⟨rfl, rfl⟩

/-- 19:29 (Pym 38, 1850). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Alif, .Shin, .Alif, .Ra, .Ta],
    [.Alif, .Lam, .Ya, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Nun, .Kaf, .Lam, .Mim],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Ha, .Dal],
    [.Sad, .Ba, .Ya, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 38 ∧ verseTotal .Arabic v0_28 = 1850 := ⟨rfl, rfl⟩

/-- 19:30 (Pym 34, 1482). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ta, .Alif, .Nun, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Nun, .Ba, .Ya, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 34 ∧ verseTotal .Arabic v0_29 = 1482 := ⟨rfl, rfl⟩

/-- 19:31 (Pym 49, 1902). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Mim, .Ba, .Alif, .Ra, .Kaf, .Alif],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Waw, .Alif, .Waw, .Sad, .Alif, .Nun, .Ya],
    [.Ba, .Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Mim, .Alif],
    [.Dal, .Mim, .Ta],
    [.Hha, .Ya, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 49 ∧ verseTotal .Arabic v0_30 = 1902 := ⟨rfl, rfl⟩

/-- 19:32 (Pym 29, 1529). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Ba, .Ra, .Alif],
    [.Ba, .Waw, .Alif, .Lam, .Dal, .Ta, .Ya],
    [.Waw, .Lam, .Mim],
    [.Ya, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Jim, .Ba, .Alif, .Ra, .Alif],
    [.Shin, .Qaf, .Ya, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 29 ∧ verseTotal .Arabic v0_31 = 1529 := ⟨rfl, rfl⟩

/-- 19:33 (Pym 36, 1937). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Waw, .Lam, .Dal, .Ta],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Mim, .Waw, .Ta],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Ba, .Ain, .Tha],
    [.Hha, .Ya, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 36 ∧ verseTotal .Arabic v0_32 = 1937 := ⟨rfl, rfl⟩

/-- 19:34 (Pym 34, 3060). -/
def v0_33 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Ya, .Ha],
    [.Ya, .Mim, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 34 ∧ verseTotal .Arabic v0_33 = 3060 := ⟨rfl, rfl⟩

/-- 19:35 (Pym 53, 4637). -/
def v0_34 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Mim, .Nun],
    [.Waw, .Lam, .Dal],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Mim, .Ra, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Ha],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 53 ∧ verseTotal .Arabic v0_34 = 4637 := ⟨rfl, rfl⟩

/-- 19:36 (Pym 35, 2427). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Ha],
    [.Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 35 ∧ verseTotal .Arabic v0_35 = 2427 := ⟨rfl, rfl⟩

/-- 19:37 (Pym 47, 4206). -/
def v0_36 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Ta, .Lam, .Fa],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Mim, .Shin, .Ha, .Dal],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 47 ∧ verseTotal .Arabic v0_36 = 4206 := ⟨rfl, rfl⟩

/-- 19:38 (Pym 48, 3389). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Seen, .Mim, .Ain],
    [.Ba, .Ha, .Mim],
    [.Waw, .Alif, .Ba, .Sad, .Ra],
    [.Ya, .Waw, .Mim],
    [.Ya, .Alif, .Ta, .Waw, .Nun, .Nun, .Alif],
    [.Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 48 ∧ verseTotal .Arabic v0_37 = 3389 := ⟨rfl, rfl⟩

/-- 19:39 (Pym 46, 4745). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Dhal, .Ra, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Ra, .Ha],
    [.Alif, .Dhal],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ghain, .Fa, .Lam, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 46 ∧ verseTotal .Arabic v0_38 = 4745 := ⟨rfl, rfl⟩

/-- 19:40 (Pym 34, 2591). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Nun, .Ra, .Tha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Ya, .Nun, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 34 ∧ verseTotal .Arabic v0_39 = 2591 := ⟨rfl, rfl⟩

/-- 19:41 (Pym 35, 2125). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Sad, .Dal, .Ya, .Qaf, .Alif],
    [.Nun, .Ba, .Ya, .Alif]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 35 ∧ verseTotal .Arabic v0_40 = 2125 := ⟨rfl, rfl⟩

/-- 19:42 (Pym 50, 3999). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Lam, .Mim],
    [.Ta, .Ain, .Ba, .Dal],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ba, .Sad, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Kaf],
    [.Shin, .Ya, .Ya, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 50 ∧ verseTotal .Arabic v0_41 = 3999 := ⟨rfl, rfl⟩

/-- 19:43 (Pym 50, 2468). -/
def v0_42 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Alif, .Nun, .Ya],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Alif, .Ta, .Kaf],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Nun, .Ya],
    [.Alif, .Ha, .Dal, .Kaf],
    [.Sad, .Ra, .Alif, .Tta, .Alif],
    [.Seen, .Waw, .Ya, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 50 ∧ verseTotal .Arabic v0_42 = 2468 := ⟨rfl, rfl⟩

/-- 19:44 (Pym 40, 2374). -/
def v0_43 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ain, .Sad, .Ya, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 40 ∧ verseTotal .Arabic v0_43 = 2374 := ⟨rfl, rfl⟩

/-- 19:45 (Pym 46, 3563). -/
def v0_44 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Mim, .Seen, .Kaf],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Fa, .Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Waw, .Lam, .Ya, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 46 ∧ verseTotal .Arabic v0_44 = 3563 := ⟨rfl, rfl⟩

/-- 19:46 (Pym 54, 4337). -/
def v0_45 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ra, .Alif, .Ghain, .Ba],
    [.Alif, .Nun, .Ta],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ha, .Ta, .Ya],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ta, .Nun, .Ta, .Ha],
    [.Lam, .Alif, .Ra, .Jim, .Mim, .Nun, .Kaf],
    [.Waw, .Alif, .Ha, .Jim, .Ra, .Nun, .Ya],
    [.Mim, .Lam, .Ya, .Alif]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 54 ∧ verseTotal .Arabic v0_45 = 4337 := ⟨rfl, rfl⟩

/-- 19:47 (Pym 35, 2693). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Seen, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ya],
    [.Hha, .Fa, .Ya, .Alif]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 35 ∧ verseTotal .Arabic v0_46 = 2693 := ⟨rfl, rfl⟩

/-- 19:48 (Pym 55, 2616). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Ta, .Zay, .Lam, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Dal, .Ain, .Waw],
    [.Ra, .Ba, .Ya],
    [.Ain, .Seen, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Ba, .Dal, .Ain, .Alif, .Alif],
    [.Ra, .Ba, .Ya],
    [.Shin, .Qaf, .Ya, .Alif]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 55 ∧ verseTotal .Arabic v0_47 = 2616 := ⟨rfl, rfl⟩

/-- 19:49 (Pym 60, 1846). -/
def v0_48 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Ain, .Ta, .Zay, .Lam, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Nun, .Ba, .Ya, .Alif]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 60 ∧ verseTotal .Arabic v0_48 = 1846 := ⟨rfl, rfl⟩

/-- 19:50 (Pym 37, 1615). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Nun, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Lam, .Seen, .Alif, .Nun],
    [.Sad, .Dal, .Qaf],
    [.Ain, .Lam, .Ya, .Alif]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 37 ∧ verseTotal .Arabic v0_49 = 1615 := ⟨rfl, rfl⟩

/-- 19:51 (Pym 41, 2912). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Kha, .Lam, .Sad, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Nun, .Ba, .Ya, .Alif]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 41 ∧ verseTotal .Arabic v0_50 = 2912 := ⟨rfl, rfl⟩

/-- 19:52 (Pym 36, 1079). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Ya, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Jim, .Alif, .Nun, .Ba],
    [.Alif, .Lam, .Tta, .Waw, .Ra],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Nun],
    [.Waw, .Qaf, .Ra, .Ba, .Nun, .Alif, .Ha],
    [.Nun, .Jim, .Ya, .Alif]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 36 ∧ verseTotal .Arabic v0_51 = 1079 := ⟨rfl, rfl⟩

/-- 19:53 (Pym 29, 1826). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Nun, .Alif],
    [.Alif, .Kha, .Alif, .Ha],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Nun, .Ba, .Ya, .Alif]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 29 ∧ verseTotal .Arabic v0_52 = 1826 := ⟨rfl, rfl⟩

/-- 19:54 (Pym 48, 2553). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Sad, .Alif, .Dal, .Qaf],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Nun, .Ba, .Ya, .Alif]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 48 ∧ verseTotal .Arabic v0_53 = 2553 := ⟨rfl, rfl⟩

/-- 19:55 (Pym 41, 2057). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ya, .Alif, .Mim, .Ra],
    [.Alif, .Ha, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha],
    [.Mim, .Ra, .Dad, .Ya, .Alif]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 41 ∧ verseTotal .Arabic v0_54 = 2057 := ⟨rfl, rfl⟩

/-- 19:56 (Pym 33, 2141). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Dal, .Ra, .Ya, .Seen],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Sad, .Dal, .Ya, .Qaf, .Alif],
    [.Nun, .Ba, .Ya, .Alif]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 33 ∧ verseTotal .Arabic v0_55 = 2141 := ⟨rfl, rfl⟩

/-- 19:57 (Pym 16, 635). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Ra, .Fa, .Ain, .Nun, .Alif, .Ha],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Alif]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 16 ∧ verseTotal .Arabic v0_56 = 635 := ⟨rfl, rfl⟩

/-- 19:58 (Pym 129, 8591). -/
def v0_57 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Alif, .Dal, .Mim],
    [.Waw, .Mim, .Mim, .Nun],
    [.Hha, .Mim, .Lam, .Nun, .Alif],
    [.Mim, .Ain],
    [.Nun, .Waw, .Hha],
    [.Waw, .Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Waw, .Mim, .Mim, .Nun],
    [.Ha, .Dal, .Ya, .Nun, .Alif],
    [.Waw, .Alif, .Jim, .Ta, .Ba, .Ya, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Kha, .Ra, .Waw, .Alif],
    [.Seen, .Jim, .Dal, .Alif],
    [.Waw, .Ba, .Kaf, .Ya, .Alif]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 129 ∧ verseTotal .Arabic v0_57 = 8591 := ⟨rfl, rfl⟩

/-- 19:59 (Pym 52, 5409). -/
def v0_58 : VerseOf .Arabic := [
    [.Fa, .Kha, .Lam, .Fa],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Kha, .Lam, .Fa],
    [.Alif, .Dad, .Alif, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Shin, .Ha, .Waw, .Alif, .Ta],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Lam, .Qaf, .Waw, .Nun],
    [.Ghain, .Ya, .Alif]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 52 ∧ verseTotal .Arabic v0_58 = 5409 := ⟨rfl, rfl⟩

/-- 19:60 (Pym 51, 3228). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ta, .Alif, .Ba],
    [.Waw, .Alif, .Mim, .Nun],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun],
    [.Shin, .Ya, .Ya, .Alif]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 51 ∧ verseTotal .Arabic v0_59 = 3228 := ⟨rfl, rfl⟩

/-- 19:61 (Pym 46, 3219). -/
def v0_60 : VerseOf .Arabic := [
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Alif, .Lam, .Ta, .Ya],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Waw, .Ain, .Dal, .Ha],
    [.Mim, .Alif, .Ta, .Ya, .Alif]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 46 ∧ verseTotal .Arabic v0_60 = 3219 := ⟨rfl, rfl⟩

/-- 19:62 (Pym 46, 2707). -/
def v0_61 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Ghain, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Lam, .Alif, .Mim, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Kaf, .Ra, .Ha],
    [.Waw, .Ain, .Shin, .Ya, .Alif]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 46 ∧ verseTotal .Arabic v0_61 = 2707 := ⟨rfl, rfl⟩

/-- 19:63 (Pym 33, 2626). -/
def v0_62 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Nun, .Waw, .Ra, .Tha],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ta, .Qaf, .Ya, .Alif]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 33 ∧ verseTotal .Arabic v0_62 = 2626 := ⟨rfl, rfl⟩

/-- 19:64 (Pym 61, 3423). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Nun, .Ta, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Mim, .Ra],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Nun, .Seen, .Ya, .Alif]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 61 ∧ verseTotal .Arabic v0_63 = 3423 := ⟨rfl, rfl⟩

/-- 19:65 (Pym 56, 3637). -/
def v0_64 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Ha],
    [.Waw, .Alif, .Sad, .Tta, .Ba, .Ra],
    [.Lam, .Ain, .Ba, .Alif, .Dal, .Ta, .Ha],
    [.Ha, .Lam],
    [.Ta, .Ain, .Lam, .Mim],
    [.Lam, .Ha],
    [.Seen, .Mim, .Ya, .Alif]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 56 ∧ verseTotal .Arabic v0_64 = 3637 := ⟨rfl, rfl⟩

/-- 19:66 (Pym 31, 2528). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Mim, .Ta],
    [.Lam, .Seen, .Waw, .Fa],
    [.Alif, .Kha, .Ra, .Jim],
    [.Hha, .Ya, .Alif]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 31 ∧ verseTotal .Arabic v0_65 = 2528 := ⟨rfl, rfl⟩

/-- 19:67 (Pym 38, 2648). -/
def v0_66 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Alif],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Nun, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf],
    [.Shin, .Ya, .Ya, .Alif]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 38 ∧ verseTotal .Arabic v0_66 = 2648 := ⟨rfl, rfl⟩

/-- 19:68 (Pym 43, 3787). -/
def v0_67 : VerseOf .Arabic := [
    [.Fa, .Waw, .Ra, .Ba, .Kaf],
    [.Lam, .Nun, .Hha, .Shin, .Ra, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Tha, .Mim],
    [.Lam, .Nun, .Hha, .Dad, .Ra, .Nun, .Ha, .Mim],
    [.Hha, .Waw, .Lam],
    [.Jim, .Ha, .Nun, .Mim],
    [.Jim, .Tha, .Ya, .Alif]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 43 ∧ verseTotal .Arabic v0_67 = 3787 := ⟨rfl, rfl⟩

/-- 19:69 (Pym 36, 2603). -/
def v0_68 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Lam, .Nun, .Nun, .Zay, .Ain, .Nun],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Ain, .Ha],
    [.Alif, .Ya, .Ha, .Mim],
    [.Alif, .Shin, .Dal],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ain, .Ta, .Ya, .Alif]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 36 ∧ verseTotal .Arabic v0_68 = 2603 := ⟨rfl, rfl⟩

/-- 19:70 (Pym 29, 1843). -/
def v0_69 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Lam, .Nun, .Hha, .Nun],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya],
    [.Ba, .Ha, .Alif],
    [.Sad, .Lam, .Ya, .Alif]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 29 ∧ verseTotal .Arabic v0_69 = 1843 := ⟨rfl, rfl⟩

/-- 19:71 (Pym 34, 2259). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Waw, .Alif, .Ra, .Dal, .Ha, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Hha, .Ta, .Mim, .Alif],
    [.Mim, .Qaf, .Dad, .Ya, .Alif]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 34 ∧ verseTotal .Arabic v0_70 = 2259 := ⟨rfl, rfl⟩

/-- 19:72 (Pym 36, 4580). -/
def v0_71 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Nun, .Nun, .Jim, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Jim, .Tha, .Ya, .Alif]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 36 ∧ verseTotal .Arabic v0_71 = 4580 := ⟨rfl, rfl⟩

/-- 19:73 (Pym 74, 6450). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ya],
    [.Alif, .Lam, .Fa, .Ra, .Ya, .Qaf, .Ya, .Nun],
    [.Kha, .Ya, .Ra],
    [.Mim, .Qaf, .Alif, .Mim, .Alif],
    [.Waw, .Alif, .Hha, .Seen, .Nun],
    [.Nun, .Dal, .Ya, .Alif]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 74 ∧ verseTotal .Arabic v0_72 = 6450 := ⟨rfl, rfl⟩

/-- 19:74 (Pym 35, 2184). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Nun],
    [.Ha, .Mim],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Tha, .Alif, .Tha, .Alif],
    [.Waw, .Ra, .Ya, .Ya, .Alif]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 35 ∧ verseTotal .Arabic v0_73 = 2184 := ⟨rfl, rfl⟩

/-- 19:75 (Pym 98, 6505). -/
def v0_74 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Mim, .Dal, .Dal],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Mim, .Dal, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Alif, .Mim, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Fa, .Seen, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ha, .Waw],
    [.Shin, .Ra],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Dad, .Ain, .Fa],
    [.Jim, .Nun, .Dal, .Alif]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 98 ∧ verseTotal .Arabic v0_74 = 6505 := ⟨rfl, rfl⟩

/-- 19:76 (Pym 62, 5169). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Ya, .Zay, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Alif, .Lam, .Ba, .Alif, .Qaf, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Kha, .Ya, .Ra],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Tha, .Waw, .Alif, .Ba, .Alif],
    [.Waw, .Kha, .Ya, .Ra],
    [.Mim, .Ra, .Dal, .Alif]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 62 ∧ verseTotal .Arabic v0_75 = 5169 := ⟨rfl, rfl⟩

/-- 19:77 (Pym 39, 2951). -/
def v0_76 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Waw, .Ta, .Ya, .Nun],
    [.Mim, .Alif, .Lam, .Alif],
    [.Waw, .Waw, .Lam, .Dal, .Alif]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 39 ∧ verseTotal .Arabic v0_76 = 2951 := ⟨rfl, rfl⟩

/-- 19:78 (Pym 28, 3428). -/
def v0_77 : VerseOf .Arabic := [
    [.Alif, .Tta, .Lam, .Ain],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Alif, .Mim],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ain, .Ha, .Dal, .Alif]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 28 ∧ verseTotal .Arabic v0_77 = 3428 := ⟨rfl, rfl⟩

/-- 19:79 (Pym 31, 1844). -/
def v0_78 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Seen, .Nun, .Kaf, .Ta, .Ba],
    [.Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Waw, .Nun, .Mim, .Dal],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Dal, .Alif]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 31 ∧ verseTotal .Arabic v0_78 = 1844 := ⟨rfl, rfl⟩

/-- 19:80 (Pym 22, 1711). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Nun, .Ra, .Tha, .Ha],
    [.Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Waw, .Ya, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Fa, .Ra, .Dal, .Alif]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 22 ∧ verseTotal .Arabic v0_79 = 1711 := ⟨rfl, rfl⟩

/-- 19:81 (Pym 33, 2247). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Lam, .Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ain, .Zay, .Alif]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 33 ∧ verseTotal .Arabic v0_80 = 2247 := ⟨rfl, rfl⟩

/-- 19:82 (Pym 33, 2109). -/
def v0_81 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Seen, .Ya, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ta, .Ha, .Mim],
    [.Waw, .Ya, .Kaf, .Waw, .Nun, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Dad, .Dal, .Alif]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 33 ∧ verseTotal .Arabic v0_81 = 2109 := ⟨rfl, rfl⟩

/-- 19:83 (Pym 41, 2445). -/
def v0_82 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ta, .Waw, .Zay, .Ha, .Mim],
    [.Alif, .Zay, .Alif]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 41 ∧ verseTotal .Arabic v0_82 = 2445 := ⟨rfl, rfl⟩

/-- 19:84 (Pym 25, 1135). -/
def v0_83 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Ain, .Jim, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Nun, .Ain, .Dal],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dal, .Alif]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 25 ∧ verseTotal .Arabic v0_83 = 1135 := ⟨rfl, rfl⟩

/-- 19:85 (Pym 27, 1706). -/
def v0_84 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Nun, .Hha, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Fa, .Dal, .Alif]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 27 ∧ verseTotal .Arabic v0_84 = 1706 := ⟨rfl, rfl⟩

/-- 19:86 (Pym 24, 946). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Nun, .Seen, .Waw, .Qaf],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Alif, .Lam, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ra, .Dal, .Alif]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 24 ∧ verseTotal .Arabic v0_85 = 946 := ⟨rfl, rfl⟩

/-- 19:87 (Pym 37, 3030). -/
def v0_86 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Shin, .Fa, .Alif, .Ain, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ain, .Ha, .Dal, .Alif]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 37 ∧ verseTotal .Arabic v0_86 = 3030 := ⟨rfl, rfl⟩

/-- 19:88 (Pym 20, 2215). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Lam, .Dal, .Alif]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 20 ∧ verseTotal .Arabic v0_87 = 2215 := ⟨rfl, rfl⟩

/-- 19:89 (Pym 14, 914). -/
def v0_88 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Ta, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Dal, .Alif]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 14 ∧ verseTotal .Arabic v0_88 = 914 := ⟨rfl, rfl⟩

/-- 19:90 (Pym 44, 4979). -/
def v0_89 : VerseOf .Arabic := [
    [.Ta, .Kaf, .Alif, .Dal],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Ya, .Ta, .Fa, .Tta, .Ra, .Nun],
    [.Mim, .Nun, .Ha],
    [.Waw, .Ta, .Nun, .Shin, .Qaf],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ta, .Kha, .Ra],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ha, .Dal, .Alif]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 44 ∧ verseTotal .Arabic v0_89 = 4979 := ⟨rfl, rfl⟩

/-- 19:91 (Pym 16, 531). -/
def v0_90 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Dal, .Ain, .Waw, .Alif],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Lam, .Dal, .Alif]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 16 ∧ verseTotal .Arabic v0_90 = 531 := ⟨rfl, rfl⟩

/-- 19:92 (Pym 24, 3279). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Nun, .Ba, .Ghain, .Ya],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Waw, .Lam, .Dal, .Alif]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 24 ∧ verseTotal .Arabic v0_91 = 3279 := ⟨rfl, rfl⟩

/-- 19:93 (Pym 38, 2707). -/
def v0_92 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ta, .Ya],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ain, .Ba, .Dal, .Alif]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 38 ∧ verseTotal .Arabic v0_92 = 2707 := ⟨rfl, rfl⟩

/-- 19:94 (Pym 17, 479). -/
def v0_93 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Hha, .Sad, .Alif, .Ha, .Mim],
    [.Waw, .Ain, .Dal, .Ha, .Mim],
    [.Ain, .Dal, .Alif]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 17 ∧ verseTotal .Arabic v0_93 = 479 := ⟨rfl, rfl⟩

/-- 19:95 (Pym 23, 1045). -/
def v0_94 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam, .Ha, .Mim],
    [.Alif, .Ta, .Ya, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Ra, .Dal, .Alif]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 23 ∧ verseTotal .Arabic v0_94 = 1045 := ⟨rfl, rfl⟩

/-- 19:96 (Pym 43, 2242). -/
def v0_95 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Seen, .Ya, .Jim, .Ain, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Dal, .Alif]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 43 ∧ verseTotal .Arabic v0_95 = 2242 := ⟨rfl, rfl⟩

/-- 19:97 (Pym 45, 3776). -/
def v0_96 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Seen, .Ra, .Nun, .Alif, .Ha],
    [.Ba, .Lam, .Seen, .Alif, .Nun, .Kaf],
    [.Lam, .Ta, .Ba, .Shin, .Ra],
    [.Ba, .Ha],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Waw, .Ta, .Nun, .Dhal, .Ra],
    [.Ba, .Ha],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Lam, .Dal, .Alif]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 45 ∧ verseTotal .Arabic v0_96 = 3776 := ⟨rfl, rfl⟩

/-- 19:98 (Pym 46, 2411). -/
def v0_97 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Nun],
    [.Ha, .Lam],
    [.Ta, .Hha, .Seen],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal],
    [.Alif, .Waw],
    [.Ta, .Seen, .Mim, .Ain],
    [.Lam, .Ha, .Mim],
    [.Ra, .Kaf, .Zay, .Alif]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 46 ∧ verseTotal .Arabic v0_97 = 2411 := ⟨rfl, rfl⟩
