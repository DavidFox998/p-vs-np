/-!
# The Tapestry — Quran 025, part 1 of 1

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


/-- 25:1 (Pym 63, 4228). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Zay, .Lam],
    [.Alif, .Lam, .Fa, .Ra, .Qaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ba, .Dal, .Ha],
    [.Lam, .Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Nun, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 63 ∧ verseTotal .Arabic v0_0 = 4228 := ⟨rfl, rfl⟩

/-- 25:2 (Pym 73, 7403). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Waw, .Lam, .Dal, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha],
    [.Shin, .Ra, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Kha, .Lam, .Qaf],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Fa, .Qaf, .Dal, .Ra, .Ha],
    [.Ta, .Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 73 ∧ verseTotal .Arabic v0_1 = 7403 := ⟨rfl, rfl⟩

/-- 25:3 (Pym 92, 6898). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Qaf, .Waw, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Kha, .Lam, .Qaf, .Waw, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Dad, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Fa, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Mim, .Waw, .Ta, .Alif],
    [.Waw, .Lam, .Alif],
    [.Hha, .Ya, .Alif, .Ha],
    [.Waw, .Lam, .Alif],
    [.Nun, .Shin, .Waw, .Ra, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 92 ∧ verseTotal .Arabic v0_2 = 6898 := ⟨rfl, rfl⟩

/-- 25:4 (Pym 66, 5450). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Fa, .Kaf],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Ain, .Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Kha, .Ra, .Waw, .Nun],
    [.Fa, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Waw, .Alif],
    [.Zah, .Lam, .Mim, .Alif],
    [.Waw, .Zay, .Waw, .Ra, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 66 ∧ verseTotal .Arabic v0_3 = 5450 := ⟨rfl, rfl⟩

/-- 25:5 (Pym 47, 2437). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun],
    [.Alif, .Kaf, .Ta, .Ta, .Ba, .Ha, .Alif],
    [.Fa, .Ha, .Ya],
    [.Ta, .Mim, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ba, .Kaf, .Ra, .Ha],
    [.Waw, .Alif, .Sad, .Ya, .Lam, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 47 ∧ verseTotal .Arabic v0_4 = 2437 := ⟨rfl, rfl⟩

/-- 25:6 (Pym 51, 4745). -/
def v0_5 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Zay, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Seen, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 51 ∧ verseTotal .Arabic v0_5 = 4745 := ⟨rfl, rfl⟩

/-- 25:7 (Pym 70, 3648). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ya, .Alif, .Kaf, .Lam],
    [.Alif, .Lam, .Tta, .Ain, .Alif, .Mim],
    [.Waw, .Ya, .Mim, .Shin, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Seen, .Waw, .Alif, .Qaf],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Fa, .Ya, .Kaf, .Waw, .Nun],
    [.Mim, .Ain, .Ha],
    [.Nun, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 70 ∧ verseTotal .Arabic v0_6 = 3648 := ⟨rfl, rfl⟩

/-- 25:8 (Pym 65, 3768). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Kaf, .Nun, .Zay],
    [.Alif, .Waw],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Ha],
    [.Jim, .Nun, .Ha],
    [.Ya, .Alif, .Kaf, .Lam],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Lam, .Alif],
    [.Mim, .Seen, .Hha, .Waw, .Ra, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 65 ∧ verseTotal .Arabic v0_7 = 3768 := ⟨rfl, rfl⟩

/-- 25:9 (Pym 42, 4669). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Dad, .Ra, .Ba, .Waw, .Alif],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Fa, .Dad, .Lam, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 42 ∧ verseTotal .Arabic v0_8 = 4669 := ⟨rfl, rfl⟩

/-- 25:10 (Pym 62, 6346). -/
def v0_9 : VerseOf .Arabic := [
    [.Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Lam, .Kaf],
    [.Qaf, .Sad, .Waw, .Ra, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 62 ∧ verseTotal .Arabic v0_9 = 6346 := ⟨rfl, rfl⟩

/-- 25:11 (Pym 39, 2814). -/
def v0_10 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Mim, .Nun],
    [.Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 39 ∧ verseTotal .Arabic v0_10 = 2814 := ⟨rfl, rfl⟩

/-- 25:12 (Pym 37, 4463). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Ya, .Dal],
    [.Seen, .Mim, .Ain, .Waw, .Alif],
    [.Lam, .Ha, .Alif],
    [.Ta, .Ghain, .Ya, .Zah, .Alif],
    [.Waw, .Zay, .Fa, .Ya, .Ra, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 37 ∧ verseTotal .Arabic v0_11 = 4463 := ⟨rfl, rfl⟩

/-- 25:13 (Pym 42, 3311). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Dad, .Ya, .Qaf, .Alif],
    [.Mim, .Qaf, .Ra, .Nun, .Ya, .Nun],
    [.Dal, .Ain, .Waw, .Alif],
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Tha, .Ba, .Waw, .Ra, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 42 ∧ verseTotal .Arabic v0_12 = 3311 := ⟨rfl, rfl⟩

/-- 25:14 (Pym 38, 2856). -/
def v0_13 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Tha, .Ba, .Waw, .Ra, .Alif],
    [.Waw, .Alif, .Hha, .Dal, .Alif],
    [.Waw, .Alif, .Dal, .Ain, .Waw, .Alif],
    [.Tha, .Ba, .Waw, .Ra, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 38 ∧ verseTotal .Arabic v0_13 = 2856 := ⟨rfl, rfl⟩

/-- 25:15 (Pym 50, 4508). -/
def v0_14 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Dhal, .Lam, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim],
    [.Jim, .Nun, .Ha],
    [.Alif, .Lam, .Kha, .Lam, .Dal],
    [.Alif, .Lam, .Ta, .Ya],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Waw, .Nun],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Lam, .Ha, .Mim],
    [.Jim, .Zay, .Alif, .Alif],
    [.Waw, .Mim, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 50 ∧ verseTotal .Arabic v0_14 = 4508 := ⟨rfl, rfl⟩

/-- 25:16 (Pym 40, 1906). -/
def v0_15 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif, .Waw, .Nun],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Ain, .Dal, .Alif],
    [.Mim, .Seen, .Ya, .Waw, .Lam, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 40 ∧ verseTotal .Arabic v0_15 = 1906 := ⟨rfl, rfl⟩

/-- 25:17 (Pym 68, 4235). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Dad, .Lam, .Lam, .Ta, .Mim],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Mim],
    [.Ha, .Mim],
    [.Dad, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 68 ∧ verseTotal .Arabic v0_16 = 4235 := ⟨rfl, rfl⟩

/-- 25:18 (Pym 87, 6697). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Nun, .Ba, .Ghain, .Ya],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ta, .Kha, .Dhal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Mim, .Ta, .Ain, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Ba, .Alif, .Alif, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Nun, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ba, .Waw, .Ra, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 87 ∧ verseTotal .Arabic v0_17 = 6697 := ⟨rfl, rfl⟩

/-- 25:19 (Pym 65, 6570). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Waw, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Fa, .Mim, .Alif],
    [.Ta, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Sad, .Ra, .Fa, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ra, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Zah, .Lam, .Mim],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Nun, .Dhal, .Qaf, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 65 ∧ verseTotal .Arabic v0_18 = 6570 := ⟨rfl, rfl⟩

/-- 25:20 (Pym 96, 6059). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Tta, .Ain, .Alif, .Mim],
    [.Waw, .Ya, .Mim, .Shin, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Seen, .Waw, .Alif, .Qaf],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Fa, .Ta, .Nun, .Ha],
    [.Alif, .Ta, .Sad, .Ba, .Ra, .Waw, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 96 ∧ verseTotal .Arabic v0_19 = 6059 := ⟨rfl, rfl⟩

/-- 25:21 (Pym 85, 4727). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Lam, .Qaf, .Alif, .Alif, .Nun, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Waw],
    [.Nun, .Ra, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Qaf, .Dal],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Ain, .Ta, .Waw, .Alif],
    [.Ain, .Ta, .Waw, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 85 ∧ verseTotal .Arabic v0_20 = 4727 := ⟨rfl, rfl⟩

/-- 25:22 (Pym 51, 2849). -/
def v0_21 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Lam, .Alif],
    [.Ba, .Shin, .Ra, .Ya],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Hha, .Jim, .Ra, .Alif],
    [.Mim, .Hha, .Jim, .Waw, .Ra, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 51 ∧ verseTotal .Arabic v0_21 = 2849 := ⟨rfl, rfl⟩

/-- 25:23 (Pym 38, 1705). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal, .Mim, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Ha, .Ba, .Alif, .Alif],
    [.Mim, .Nun, .Tha, .Waw, .Ra, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 38 ∧ verseTotal .Arabic v0_22 = 1705 := ⟨rfl, rfl⟩

/-- 25:24 (Pym 34, 2874). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Kha, .Ya, .Ra],
    [.Mim, .Seen, .Ta, .Qaf, .Ra, .Alif],
    [.Waw, .Alif, .Hha, .Seen, .Nun],
    [.Mim, .Qaf, .Ya, .Lam, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 34 ∧ verseTotal .Arabic v0_23 = 2874 := ⟨rfl, rfl⟩

/-- 25:25 (Pym 39, 2937). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ta, .Shin, .Qaf, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Ghain, .Mim, .Alif, .Mim],
    [.Waw, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ta, .Nun, .Zay, .Ya, .Lam, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 39 ∧ verseTotal .Arabic v0_24 = 2937 := ⟨rfl, rfl⟩

/-- 25:26 (Pym 44, 2361). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ya, .Waw, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 44 ∧ verseTotal .Arabic v0_25 = 2361 := ⟨rfl, rfl⟩

/-- 25:27 (Pym 49, 5381). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Ain, .Dad],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ya, .Dal, .Ya, .Ha],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Alif, .Ta, .Kha, .Dhal, .Ta],
    [.Mim, .Ain],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 49 ∧ verseTotal .Arabic v0_26 = 5381 := ⟨rfl, rfl⟩

/-- 25:28 (Pym 28, 3571). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Ta, .Ya],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Lam, .Mim],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Fa, .Lam, .Alif, .Nun, .Alif],
    [.Kha, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 28 ∧ verseTotal .Arabic v0_27 = 3571 := ⟨rfl, rfl⟩

/-- 25:29 (Pym 48, 4975). -/
def v0_28 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Dad, .Lam, .Nun, .Ya],
    [.Ain, .Nun],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Nun, .Ya],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Kha, .Dhal, .Waw, .Lam, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 48 ∧ verseTotal .Arabic v0_28 = 4975 := ⟨rfl, rfl⟩

/-- 25:30 (Pym 41, 3935). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ya, .Alif],
    [.Ra, .Ba],
    [.Alif, .Nun],
    [.Qaf, .Waw, .Mim, .Ya],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Ha, .Jim, .Waw, .Ra, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 41 ∧ verseTotal .Arabic v0_29 = 3935 := ⟨rfl, rfl⟩

/-- 25:31 (Pym 49, 2335). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Kaf, .Lam],
    [.Nun, .Ba, .Ya],
    [.Ain, .Dal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Ra, .Ba, .Kaf],
    [.Ha, .Alif, .Dal, .Ya, .Alif],
    [.Waw, .Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 49 ∧ verseTotal .Arabic v0_30 = 2335 := ⟨rfl, rfl⟩

/-- 25:32 (Pym 69, 5591). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Jim, .Mim, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Lam, .Nun, .Tha, .Ba, .Ta],
    [.Ba, .Ha],
    [.Fa, .Waw, .Alif, .Dal, .Kaf],
    [.Waw, .Ra, .Ta, .Lam, .Nun, .Alif, .Ha],
    [.Ta, .Ra, .Ta, .Ya, .Lam, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 69 ∧ verseTotal .Arabic v0_31 = 5591 := ⟨rfl, rfl⟩

/-- 25:33 (Pym 37, 2229). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Waw, .Nun, .Kaf],
    [.Ba, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Alif],
    [.Jim, .Ya, .Nun, .Alif, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Hha, .Seen, .Nun],
    [.Ta, .Fa, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 37 ∧ verseTotal .Arabic v0_32 = 2229 := ⟨rfl, rfl⟩

/-- 25:34 (Pym 48, 3298). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Hha, .Shin, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Shin, .Ra],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Dad, .Lam],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 48 ∧ verseTotal .Arabic v0_33 = 3298 := ⟨rfl, rfl⟩

/-- 25:35 (Pym 42, 2540). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Ain, .Ha],
    [.Alif, .Kha, .Alif, .Ha],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Waw, .Zay, .Ya, .Ra, .Alif]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 42 ∧ verseTotal .Arabic v0_34 = 2540 := ⟨rfl, rfl⟩

/-- 25:36 (Pym 49, 4248). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Dhal, .Ha, .Ba, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Dal, .Mim, .Ra, .Nun, .Alif, .Ha, .Mim],
    [.Ta, .Dal, .Mim, .Ya, .Ra, .Alif]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 49 ∧ verseTotal .Arabic v0_35 = 4248 := ⟨rfl, rfl⟩

/-- 25:37 (Pym 69, 5605). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Lam, .Mim, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Ya, .Ha],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 69 ∧ verseTotal .Arabic v0_36 = 5605 := ⟨rfl, rfl⟩

/-- 25:38 (Pym 37, 2943). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Ain, .Alif, .Dal, .Alif],
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Seen],
    [.Waw, .Qaf, .Ra, .Waw, .Nun, .Alif],
    [.Ba, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 37 ∧ verseTotal .Arabic v0_37 = 2943 := ⟨rfl, rfl⟩

/-- 25:39 (Pym 33, 3471). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam, .Alif],
    [.Dad, .Ra, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Ta, .Ba, .Ra, .Nun, .Alif],
    [.Ta, .Ta, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 33 ∧ verseTotal .Arabic v0_38 = 3471 := ⟨rfl, rfl⟩

/-- 25:40 (Pym 69, 3925). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Mim, .Tta, .Ra, .Ta],
    [.Mim, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ya, .Ra, .Waw, .Nun, .Ha, .Alif],
    [.Ba, .Lam],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Nun, .Shin, .Waw, .Ra, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 69 ∧ verseTotal .Arabic v0_39 = 3925 := ⟨rfl, rfl⟩

/-- 25:41 (Pym 44, 5206). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Waw, .Kaf],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Nun, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ha, .Zay, .Waw, .Alif],
    [.Alif, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ain, .Tha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Seen, .Waw, .Lam, .Alif]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 44 ∧ verseTotal .Arabic v0_40 = 5206 := ⟨rfl, rfl⟩

/-- 25:42 (Pym 68, 4701). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Kaf, .Alif, .Dal],
    [.Lam, .Ya, .Dad, .Lam, .Nun, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Sad, .Ba, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Hha, .Ya, .Nun],
    [.Ya, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Dad, .Lam],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 68 ∧ verseTotal .Arabic v0_41 = 4701 := ⟨rfl, rfl⟩

/-- 25:43 (Pym 37, 3651). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Ra, .Alif, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ha, .Ha],
    [.Ha, .Waw, .Alif, .Ha],
    [.Alif, .Fa, .Alif, .Nun, .Ta],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 37 ∧ verseTotal .Arabic v0_42 = 3651 := ⟨rfl, rfl⟩

/-- 25:44 (Pym 55, 3189). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ta, .Hha, .Seen, .Ba],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Waw],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Alif, .Dad, .Lam],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 55 ∧ verseTotal .Arabic v0_43 = 3189 := ⟨rfl, rfl⟩

/-- 25:45 (Pym 57, 3978). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Kaf, .Ya, .Fa],
    [.Mim, .Dal],
    [.Alif, .Lam, .Zah, .Lam],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Lam, .Jim, .Ain, .Lam, .Ha],
    [.Seen, .Alif, .Kaf, .Nun, .Alif],
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Ain, .Lam, .Ya, .Ha],
    [.Dal, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 57 ∧ verseTotal .Arabic v0_44 = 3978 := ⟨rfl, rfl⟩

/-- 25:46 (Pym 22, 2774). -/
def v0_45 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Qaf, .Ba, .Dad, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Qaf, .Ba, .Dad, .Alif],
    [.Ya, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 22 ∧ verseTotal .Arabic v0_45 = 2774 := ⟨rfl, rfl⟩

/-- 25:47 (Pym 49, 2696). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Lam, .Ba, .Alif, .Seen, .Alif],
    [.Waw, .Alif, .Lam, .Nun, .Waw, .Mim],
    [.Seen, .Ba, .Alif, .Ta, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Nun, .Shin, .Waw, .Ra, .Alif]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 49 ∧ verseTotal .Arabic v0_46 = 2696 := ⟨rfl, rfl⟩

/-- 25:48 (Pym 55, 3172). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Ba, .Shin, .Ra, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Tta, .Ha, .Waw, .Ra, .Alif]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 55 ∧ verseTotal .Arabic v0_47 = 3172 := ⟨rfl, rfl⟩

/-- 25:49 (Pym 46, 2722). -/
def v0_48 : VerseOf .Arabic := [
    [.Lam, .Nun, .Hha, .Ya, .Ya],
    [.Ba, .Ha],
    [.Ba, .Lam, .Dal, .Ha],
    [.Mim, .Ya, .Ta, .Alif],
    [.Waw, .Nun, .Seen, .Qaf, .Ya, .Ha],
    [.Mim, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Nun, .Ain, .Alif, .Mim, .Alif],
    [.Waw, .Alif, .Nun, .Alif, .Seen, .Ya],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 46 ∧ verseTotal .Arabic v0_48 = 2722 := ⟨rfl, rfl⟩

/-- 25:50 (Pym 43, 2935). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Sad, .Ra, .Fa, .Nun, .Alif, .Ha],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Ba, .Ya],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 43 ∧ verseTotal .Arabic v0_49 = 2935 := ⟨rfl, rfl⟩

/-- 25:51 (Pym 26, 2472). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Ya, .Nun, .Alif],
    [.Lam, .Ba, .Ain, .Tha, .Nun, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Nun, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 26 ∧ verseTotal .Arabic v0_50 = 2472 := ⟨rfl, rfl⟩

/-- 25:52 (Pym 33, 1300). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Tta, .Ain],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Ha, .Mim],
    [.Ba, .Ha],
    [.Jim, .Ha, .Alif, .Dal, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 33 ∧ verseTotal .Arabic v0_51 = 1300 := ⟨rfl, rfl⟩

/-- 25:53 (Pym 64, 5762). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Mim, .Ra, .Jim],
    [.Alif, .Lam, .Ba, .Hha, .Ra, .Ya, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ain, .Dhal, .Ba],
    [.Fa, .Ra, .Alif, .Ta],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Mim, .Lam, .Hha],
    [.Alif, .Jim, .Alif, .Jim],
    [.Waw, .Jim, .Ain, .Lam],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Ba, .Ra, .Zay, .Kha, .Alif],
    [.Waw, .Hha, .Jim, .Ra, .Alif],
    [.Mim, .Hha, .Jim, .Waw, .Ra, .Alif]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 64 ∧ verseTotal .Arabic v0_52 = 5762 := ⟨rfl, rfl⟩

/-- 25:54 (Pym 47, 3371). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Ba, .Shin, .Ra, .Alif],
    [.Fa, .Jim, .Ain, .Lam, .Ha],
    [.Nun, .Seen, .Ba, .Alif],
    [.Waw, .Sad, .Ha, .Ra, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 47 ∧ verseTotal .Arabic v0_53 = 3371 := ⟨rfl, rfl⟩

/-- 25:55 (Pym 55, 3625). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Dad, .Ra, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha],
    [.Zah, .Ha, .Ya, .Ra, .Alif]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 55 ∧ verseTotal .Arabic v0_54 = 3625 := ⟨rfl, rfl⟩

/-- 25:56 (Pym 24, 1951). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ba, .Shin, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 24 ∧ verseTotal .Arabic v0_55 = 1951 := ⟨rfl, rfl⟩

/-- 25:57 (Pym 44, 3268). -/
def v0_56 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 44 ∧ verseTotal .Arabic v0_56 = 3268 := ⟨rfl, rfl⟩

/-- 25:58 (Pym 52, 3762). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Alif],
    [.Ya, .Mim, .Waw, .Ta],
    [.Waw, .Seen, .Ba, .Hha],
    [.Ba, .Hha, .Mim, .Dal, .Ha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Ha],
    [.Ba, .Dhal, .Nun, .Waw, .Ba],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 52 ∧ verseTotal .Arabic v0_57 = 3762 := ⟨rfl, rfl⟩

/-- 25:59 (Pym 72, 6859). -/
def v0_58 : VerseOf .Arabic := [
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
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Fa, .Alif, .Seen, .Alif, .Lam],
    [.Ba, .Ha],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 72 ∧ verseTotal .Arabic v0_58 = 6859 := ⟨rfl, rfl⟩

/-- 25:60 (Pym 61, 3151). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Nun, .Seen, .Jim, .Dal],
    [.Lam, .Mim, .Alif],
    [.Ta, .Alif, .Mim, .Ra, .Nun, .Alif],
    [.Waw, .Zay, .Alif, .Dal, .Ha, .Mim],
    [.Nun, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 61 ∧ verseTotal .Arabic v0_59 = 3151 := ⟨rfl, rfl⟩

/-- 25:61 (Pym 48, 3020). -/
def v0_60 : VerseOf .Arabic := [
    [.Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Ra, .Waw, .Jim, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Ra, .Alif, .Jim, .Alif],
    [.Waw, .Qaf, .Mim, .Ra, .Alif],
    [.Mim, .Nun, .Ya, .Ra, .Alif]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 48 ∧ verseTotal .Arabic v0_60 = 3020 := ⟨rfl, rfl⟩

/-- 25:62 (Pym 50, 4017). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Lam, .Fa, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Ra, .Alif, .Dal],
    [.Alif, .Nun],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Alif, .Waw],
    [.Alif, .Ra, .Alif, .Dal],
    [.Shin, .Kaf, .Waw, .Ra, .Alif]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 50 ∧ verseTotal .Arabic v0_61 = 4017 := ⟨rfl, rfl⟩

/-- 25:63 (Pym 61, 4574). -/
def v0_62 : VerseOf .Arabic := [
    [.Waw, .Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Mim, .Shin, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ha, .Waw, .Nun, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Kha, .Alif, .Tta, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Waw, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Lam, .Alif, .Mim, .Alif]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 61 ∧ verseTotal .Arabic v0_62 = 4574 := ⟨rfl, rfl⟩

/-- 25:64 (Pym 27, 1778). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ba, .Ya, .Ta, .Waw, .Nun],
    [.Lam, .Ra, .Ba, .Ha, .Mim],
    [.Seen, .Jim, .Dal, .Alif],
    [.Waw, .Qaf, .Ya, .Alif, .Mim, .Alif]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 27 ∧ verseTotal .Arabic v0_63 = 1778 := ⟨rfl, rfl⟩

/-- 25:65 (Pym 47, 4758). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Sad, .Ra, .Fa],
    [.Ain, .Nun, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ha, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ghain, .Ra, .Alif, .Mim, .Alif]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 47 ∧ verseTotal .Arabic v0_64 = 4758 := ⟨rfl, rfl⟩

/-- 25:66 (Pym 20, 1508). -/
def v0_65 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Alif],
    [.Seen, .Alif, .Alif, .Ta],
    [.Mim, .Seen, .Ta, .Qaf, .Ra, .Alif],
    [.Waw, .Mim, .Qaf, .Alif, .Mim, .Alif]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 20 ∧ verseTotal .Arabic v0_65 = 1508 := ⟨rfl, rfl⟩

/-- 25:67 (Pym 47, 3994). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Lam, .Mim],
    [.Ya, .Seen, .Ra, .Fa, .Waw, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Qaf, .Ta, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ba, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Qaf, .Waw, .Alif, .Mim, .Alif]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 47 ∧ verseTotal .Arabic v0_66 = 3994 := ⟨rfl, rfl⟩

/-- 25:68 (Pym 85, 5643). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Fa, .Seen],
    [.Alif, .Lam, .Ta, .Ya],
    [.Hha, .Ra, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Nun, .Waw, .Nun],
    [.Waw, .Mim, .Nun],
    [.Ya, .Fa, .Ain, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Lam, .Qaf],
    [.Alif, .Tha, .Alif, .Mim, .Alif]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 85 ∧ verseTotal .Arabic v0_67 = 5643 := ⟨rfl, rfl⟩

/-- 25:69 (Pym 36, 2885). -/
def v0_68 : VerseOf .Arabic := [
    [.Ya, .Dad, .Alif, .Ain, .Fa],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Ya, .Kha, .Lam, .Dal],
    [.Fa, .Ya, .Ha],
    [.Mim, .Ha, .Alif, .Nun, .Alif]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 36 ∧ verseTotal .Arabic v0_68 = 2885 := ⟨rfl, rfl⟩

/-- 25:70 (Pym 69, 4032). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ta, .Alif, .Ba],
    [.Waw, .Alif, .Mim, .Nun],
    [.Waw, .Ain, .Mim, .Lam],
    [.Ain, .Mim, .Lam, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Ba, .Dal, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Hha, .Seen, .Nun, .Alif, .Ta],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 69 ∧ verseTotal .Arabic v0_69 = 4032 := ⟨rfl, rfl⟩

/-- 25:71 (Pym 35, 1880). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ta, .Alif, .Ba],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ya, .Ta, .Waw, .Ba],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ta, .Alif, .Ba, .Alif]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 35 ∧ verseTotal .Arabic v0_70 = 1880 := ⟨rfl, rfl⟩

/-- 25:72 (Pym 42, 3980). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ha, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Zay, .Waw, .Ra],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ghain, .Waw],
    [.Mim, .Ra, .Waw, .Alif],
    [.Kaf, .Ra, .Alif, .Mim, .Alif]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 42 ∧ verseTotal .Arabic v0_71 = 3980 := ⟨rfl, rfl⟩

/-- 25:73 (Pym 45, 4399). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Mim],
    [.Ya, .Kha, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Sad, .Mim, .Alif],
    [.Waw, .Ain, .Mim, .Ya, .Alif, .Nun, .Alif]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 45 ∧ verseTotal .Arabic v0_72 = 4399 := ⟨rfl, rfl⟩

/-- 25:74 (Pym 64, 4207). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ha, .Ba],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Nun, .Alif],
    [.Waw, .Dhal, .Ra, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Qaf, .Ra, .Ha],
    [.Alif, .Ain, .Ya, .Nun],
    [.Waw, .Alif, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Alif, .Mim, .Alif, .Mim, .Alif]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 64 ∧ verseTotal .Arabic v0_73 = 4207 := ⟨rfl, rfl⟩

/-- 25:75 (Pym 44, 2660). -/
def v0_74 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Jim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Ghain, .Ra, .Fa, .Ha],
    [.Ba, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ya, .Lam, .Qaf, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ta, .Hha, .Ya, .Ha],
    [.Waw, .Seen, .Lam, .Alif, .Mim, .Alif]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 44 ∧ verseTotal .Arabic v0_74 = 2660 := ⟨rfl, rfl⟩

/-- 25:76 (Pym 26, 2298). -/
def v0_75 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Hha, .Seen, .Nun, .Ta],
    [.Mim, .Seen, .Ta, .Qaf, .Ra, .Alif],
    [.Waw, .Mim, .Qaf, .Alif, .Mim, .Alif]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 26 ∧ verseTotal .Arabic v0_75 = 2298 := ⟨rfl, rfl⟩

/-- 25:77 (Pym 45, 2473). -/
def v0_76 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Ya, .Ain, .Ba, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Ra, .Ba, .Ya],
    [.Lam, .Waw, .Lam, .Alif],
    [.Dal, .Ain, .Alif, .Waw, .Kaf, .Mim],
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Ta, .Mim],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Zay, .Alif, .Mim, .Alif]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 45 ∧ verseTotal .Arabic v0_76 = 2473 := ⟨rfl, rfl⟩
