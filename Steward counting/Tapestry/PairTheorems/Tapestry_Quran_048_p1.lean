/-!
# The Tapestry — Quran 048, part 1 of 1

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


/-- 48:1 (Pym 38, 2019). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Nun, .Alif],
    [.Fa, .Ta, .Hha, .Nun, .Alif],
    [.Lam, .Kaf],
    [.Fa, .Ta, .Hha, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 38 ∧ verseTotal .Arabic v0_0 = 2019 := ⟨rfl, rfl⟩

/-- 48:2 (Pym 61, 6289). -/
def v0_1 : VerseOf .Arabic := [
    [.Lam, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ta, .Qaf, .Dal, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Nun, .Ba, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Ta, .Alif, .Kha, .Ra],
    [.Waw, .Ya, .Ta, .Mim],
    [.Nun, .Ain, .Mim, .Ta, .Ha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Waw, .Ya, .Ha, .Dal, .Ya, .Kaf],
    [.Sad, .Ra, .Alif, .Tta, .Alif],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 61 ∧ verseTotal .Arabic v0_1 = 6289 := ⟨rfl, rfl⟩

/-- 48:3 (Pym 19, 878). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Ya, .Nun, .Sad, .Ra, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Sad, .Ra, .Alif],
    [.Ain, .Zay, .Ya, .Zay, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 19 ∧ verseTotal .Arabic v0_2 = 878 := ⟨rfl, rfl⟩

/-- 48:4 (Pym 94, 3978). -/
def v0_3 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Seen, .Kaf, .Ya, .Nun, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Lam, .Ya, .Zay, .Dal, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Alif],
    [.Mim, .Ain],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Lam, .Ha],
    [.Jim, .Nun, .Waw, .Dal],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 94 ∧ verseTotal .Arabic v0_3 = 3978 := ⟨rfl, rfl⟩

/-- 48:5 (Pym 93, 7664). -/
def v0_4 : VerseOf .Arabic := [
    [.Lam, .Ya, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ya, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Waw, .Zay, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 93 ∧ verseTotal .Arabic v0_4 = 7664 := ⟨rfl, rfl⟩

/-- 48:6 (Pym 116, 9438). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ain, .Dhal, .Ba],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Alif, .Ta],
    [.Alif, .Lam, .Zah, .Alif, .Nun, .Ya, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Zah, .Nun],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Dal, .Alif, .Ya, .Ra, .Ha],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Ghain, .Dad, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Ain, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Ain, .Dal],
    [.Lam, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Seen, .Alif, .Alif, .Ta],
    [.Mim, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 116 ∧ verseTotal .Arabic v0_5 = 9438 := ⟨rfl, rfl⟩

/-- 48:7 (Pym 40, 2028). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Jim, .Nun, .Waw, .Dal],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 40 ∧ verseTotal .Arabic v0_6 = 2028 := ⟨rfl, rfl⟩

/-- 48:8 (Pym 27, 2241). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Shin, .Alif, .Ha, .Dal, .Alif],
    [.Waw, .Mim, .Ba, .Shin, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 27 ∧ verseTotal .Arabic v0_7 = 2241 := ⟨rfl, rfl⟩

/-- 48:9 (Pym 49, 3177). -/
def v0_8 : VerseOf .Arabic := [
    [.Lam, .Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ta, .Ain, .Zay, .Ra, .Waw, .Ha],
    [.Waw, .Ta, .Waw, .Qaf, .Ra, .Waw, .Ha],
    [.Waw, .Ta, .Seen, .Ba, .Hha, .Waw, .Ha],
    [.Ba, .Kaf, .Ra, .Ha],
    [.Waw, .Alif, .Sad, .Ya, .Lam, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 49 ∧ verseTotal .Arabic v0_8 = 3177 := ⟨rfl, rfl⟩

/-- 48:10 (Pym 105, 5745). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ba, .Alif, .Ya, .Ain, .Waw, .Nun, .Kaf],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ba, .Alif, .Ya, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Waw, .Qaf],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Mim, .Nun],
    [.Nun, .Kaf, .Tha],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Nun, .Kaf, .Tha],
    [.Ain, .Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Waw, .Fa, .Ya],
    [.Ba, .Mim, .Alif],
    [.Ain, .Alif, .Ha, .Dal],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Seen, .Ya, .Waw, .Ta, .Ya, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 105 ∧ verseTotal .Arabic v0_9 = 5745 := ⟨rfl, rfl⟩

/-- 48:11 (Pym 151, 10987). -/
def v0_10 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Fa, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Shin, .Ghain, .Lam, .Ta, .Nun, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Ha, .Lam, .Waw, .Nun, .Alif],
    [.Fa, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Seen, .Nun, .Ta, .Ha, .Mim],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Fa, .Mim, .Nun],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ra, .Alif, .Dal],
    [.Ba, .Kaf, .Mim],
    [.Dad, .Ra, .Alif],
    [.Alif, .Waw],
    [.Alif, .Ra, .Alif, .Dal],
    [.Ba, .Kaf, .Mim],
    [.Nun, .Fa, .Ain, .Alif],
    [.Ba, .Lam],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 151 ∧ verseTotal .Arabic v0_10 = 10987 := ⟨rfl, rfl⟩

/-- 48:12 (Pym 85, 6968). -/
def v0_11 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Zah, .Nun, .Nun, .Ta, .Mim],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Nun, .Qaf, .Lam, .Ba],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Zay, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Zah, .Nun, .Nun, .Ta, .Mim],
    [.Zah, .Nun],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Kaf, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ba, .Waw, .Ra, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 85 ∧ verseTotal .Arabic v0_11 = 6968 := ⟨rfl, rfl⟩

/-- 48:13 (Pym 43, 2067). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Alif, .Nun, .Alif],
    [.Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 43 ∧ verseTotal .Arabic v0_12 = 2067 := ⟨rfl, rfl⟩

/-- 48:14 (Pym 61, 6339). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ain, .Dhal, .Ba],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 61 ∧ verseTotal .Arabic v0_13 = 6339 := ⟨rfl, rfl⟩

/-- 48:15 (Pym 141, 11286). -/
def v0_14 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Fa, .Waw, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Tta, .Lam, .Qaf, .Ta, .Mim],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ghain, .Alif, .Nun, .Mim],
    [.Lam, .Ta, .Alif, .Kha, .Dhal, .Waw, .Ha, .Alif],
    [.Dhal, .Ra, .Waw, .Nun, .Alif],
    [.Nun, .Ta, .Ba, .Ain, .Kaf, .Mim],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ba, .Dal, .Lam, .Waw, .Alif],
    [.Kaf, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Lam, .Nun],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ba, .Lam],
    [.Ta, .Hha, .Seen, .Dal, .Waw, .Nun, .Nun, .Alif],
    [.Ba, .Lam],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 141 ∧ verseTotal .Arabic v0_14 = 11286 := ⟨rfl, rfl⟩

/-- 48:16 (Pym 124, 9095). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Lam, .Mim, .Kha, .Lam, .Fa, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Seen, .Ta, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Waw, .Lam, .Ya],
    [.Ba, .Alif, .Seen],
    [.Shin, .Dal, .Ya, .Dal],
    [.Ta, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun, .Ha, .Mim],
    [.Alif, .Waw],
    [.Ya, .Seen, .Lam, .Mim, .Waw, .Nun],
    [.Fa, .Alif, .Nun],
    [.Ta, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Ya, .Ain, .Dhal, .Ba, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 124 ∧ verseTotal .Arabic v0_15 = 9095 := ⟨rfl, rfl⟩

/-- 48:17 (Pym 110, 8326). -/
def v0_16 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Mim, .Ya],
    [.Hha, .Ra, .Jim],
    [.Waw, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Jim],
    [.Hha, .Ra, .Jim],
    [.Waw, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Ra, .Ya, .Dad],
    [.Hha, .Ra, .Jim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Tta, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Ya, .Dal, .Kha, .Lam, .Ha],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Lam],
    [.Ya, .Ain, .Dhal, .Ba, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 110 ∧ verseTotal .Arabic v0_16 = 8326 := ⟨rfl, rfl⟩

/-- 48:18 (Pym 86, 6164). -/
def v0_17 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Ra, .Dad, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Dhal],
    [.Ya, .Ba, .Alif, .Ya, .Ain, .Waw, .Nun, .Kaf],
    [.Ta, .Hha, .Ta],
    [.Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Fa, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Seen, .Kaf, .Ya, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Tha, .Alif, .Ba, .Ha, .Mim],
    [.Fa, .Ta, .Hha, .Alif],
    [.Qaf, .Ra, .Ya, .Ba, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 86 ∧ verseTotal .Arabic v0_17 = 6164 := ⟨rfl, rfl⟩

/-- 48:19 (Pym 37, 3562). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Mim, .Ghain, .Alif, .Nun, .Mim],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Ya, .Alif, .Kha, .Dhal, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 37 ∧ verseTotal .Arabic v0_18 = 3562 := ⟨rfl, rfl⟩

/-- 48:20 (Pym 89, 7102). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Ain, .Dal, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ghain, .Alif, .Nun, .Mim],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Ta, .Alif, .Kha, .Dhal, .Waw, .Nun, .Ha, .Alif],
    [.Fa, .Ain, .Jim, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Ha, .Dhal, .Ha],
    [.Waw, .Kaf, .Fa],
    [.Alif, .Ya, .Dal, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Ta, .Kaf, .Waw, .Nun],
    [.Alif, .Ya, .Ha],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Ya, .Ha, .Dal, .Ya, .Kaf, .Mim],
    [.Sad, .Ra, .Alif, .Tta, .Alif],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 89 ∧ verseTotal .Arabic v0_19 = 7102 := ⟨rfl, rfl⟩

/-- 48:21 (Pym 52, 2840). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ra, .Ya],
    [.Lam, .Mim],
    [.Ta, .Qaf, .Dal, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Qaf, .Dal],
    [.Alif, .Hha, .Alif, .Tta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 52 ∧ verseTotal .Arabic v0_20 = 2840 := ⟨rfl, rfl⟩

/-- 48:22 (Pym 52, 3122). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Qaf, .Alif, .Ta, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Dal, .Ba, .Alif, .Ra],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 52 ∧ verseTotal .Arabic v0_21 = 3122 := ⟨rfl, rfl⟩

/-- 48:23 (Pym 41, 3129). -/
def v0_22 : VerseOf .Arabic := [
    [.Seen, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Seen, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ba, .Dal, .Ya, .Lam, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 41 ∧ verseTotal .Arabic v0_22 = 3129 := ⟨rfl, rfl⟩

/-- 48:24 (Pym 77, 4190). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Fa],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Ain, .Nun, .Ha, .Mim],
    [.Ba, .Ba, .Tta, .Nun],
    [.Mim, .Kaf, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Nun],
    [.Alif, .Zah, .Fa, .Ra, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 77 ∧ verseTotal .Arabic v0_23 = 4190 := ⟨rfl, rfl⟩

/-- 48:25 (Pym 179, 13393). -/
def v0_24 : VerseOf .Arabic := [
    [.Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Sad, .Dal, .Waw, .Kaf, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Mim, .Ain, .Kaf, .Waw, .Fa, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ba, .Lam, .Ghain],
    [.Mim, .Hha, .Lam, .Ha],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Ra, .Jim, .Alif, .Lam],
    [.Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Nun, .Seen, .Alif, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ta, .Tta, .Ya, .Waw, .Ha, .Mim],
    [.Fa, .Ta, .Sad, .Ya, .Ba, .Kaf, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Lam, .Ya, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Lam, .Waw],
    [.Ta, .Zay, .Ya, .Lam, .Waw, .Alif],
    [.Lam, .Ain, .Dhal, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 179 ∧ verseTotal .Arabic v0_24 = 13393 := ⟨rfl, rfl⟩

/-- 48:26 (Pym 130, 5627). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Ha],
    [.Hha, .Mim, .Ya, .Ha],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Ha],
    [.Fa, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Kaf, .Ya, .Nun, .Ta, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Zay, .Mim, .Ha, .Mim],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Hha, .Qaf],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Ha, .Lam, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 130 ∧ verseTotal .Arabic v0_25 = 5627 := ⟨rfl, rfl⟩

/-- 48:27 (Pym 120, 8178). -/
def v0_26 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Sad, .Dal, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Waw, .Ya, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Ta, .Dal, .Kha, .Lam, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Nun, .Ya, .Nun],
    [.Mim, .Hha, .Lam, .Qaf, .Ya, .Nun],
    [.Ra, .Alif, .Waw, .Seen, .Kaf, .Mim],
    [.Waw, .Mim, .Qaf, .Sad, .Ra, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Fa, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Fa, .Jim, .Ain, .Lam],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Ta, .Hha, .Alif],
    [.Qaf, .Ra, .Ya, .Ba, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 120 ∧ verseTotal .Arabic v0_26 = 8178 := ⟨rfl, rfl⟩

/-- 48:28 (Pym 60, 3519). -/
def v0_27 : VerseOf .Arabic := [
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
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 60 ∧ verseTotal .Arabic v0_27 = 3519 := ⟨rfl, rfl⟩

/-- 48:29 (Pym 249, 23398) — word-decomposed (long verse). -/
def v0_28_w0 : WordOf .Arabic := [.Mim, .Hha, .Mim, .Dal]
def v0_28_w1 : WordOf .Arabic := [.Ra, .Seen, .Waw, .Lam]
def v0_28_w2 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_28_w3 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_28_w4 : WordOf .Arabic := [.Mim, .Ain, .Ha]
def v0_28_w5 : WordOf .Arabic := [.Alif, .Shin, .Dal, .Alif, .Alif]
def v0_28_w6 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_28_w7 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra]
def v0_28_w8 : WordOf .Arabic := [.Ra, .Hha, .Mim, .Alif, .Alif]
def v0_28_w9 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Ha, .Mim]
def v0_28_w10 : WordOf .Arabic := [.Ta, .Ra, .Alif, .Ha, .Mim]
def v0_28_w11 : WordOf .Arabic := [.Ra, .Kaf, .Ain, .Alif]
def v0_28_w12 : WordOf .Arabic := [.Seen, .Jim, .Dal, .Alif]
def v0_28_w13 : WordOf .Arabic := [.Ya, .Ba, .Ta, .Ghain, .Waw, .Nun]
def v0_28_w14 : WordOf .Arabic := [.Fa, .Dad, .Lam, .Alif]
def v0_28_w15 : WordOf .Arabic := [.Mim, .Nun]
def v0_28_w16 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_28_w17 : WordOf .Arabic := [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun, .Alif]
def v0_28_w18 : WordOf .Arabic := [.Seen, .Ya, .Mim, .Alif, .Ha, .Mim]
def v0_28_w19 : WordOf .Arabic := [.Fa, .Ya]
def v0_28_w20 : WordOf .Arabic := [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim]
def v0_28_w21 : WordOf .Arabic := [.Mim, .Nun]
def v0_28_w22 : WordOf .Arabic := [.Alif, .Tha, .Ra]
def v0_28_w23 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Jim, .Waw, .Dal]
def v0_28_w24 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_28_w25 : WordOf .Arabic := [.Mim, .Tha, .Lam, .Ha, .Mim]
def v0_28_w26 : WordOf .Arabic := [.Fa, .Ya]
def v0_28_w27 : WordOf .Arabic := [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha]
def v0_28_w28 : WordOf .Arabic := [.Waw, .Mim, .Tha, .Lam, .Ha, .Mim]
def v0_28_w29 : WordOf .Arabic := [.Fa, .Ya]
def v0_28_w30 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam]
def v0_28_w31 : WordOf .Arabic := [.Kaf, .Zay, .Ra, .Ain]
def v0_28_w32 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Jim]
def v0_28_w33 : WordOf .Arabic := [.Shin, .Tta, .Alif, .Ha]
def v0_28_w34 : WordOf .Arabic := [.Fa, .Alif, .Zay, .Ra, .Ha]
def v0_28_w35 : WordOf .Arabic := [.Fa, .Alif, .Seen, .Ta, .Ghain, .Lam, .Zah]
def v0_28_w36 : WordOf .Arabic := [.Fa, .Alif, .Seen, .Ta, .Waw, .Ya]
def v0_28_w37 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_28_w38 : WordOf .Arabic := [.Seen, .Waw, .Qaf, .Ha]
def v0_28_w39 : WordOf .Arabic := [.Ya, .Ain, .Jim, .Ba]
def v0_28_w40 : WordOf .Arabic := [.Alif, .Lam, .Zay, .Ra, .Alif, .Ain]
def v0_28_w41 : WordOf .Arabic := [.Lam, .Ya, .Ghain, .Ya, .Zah]
def v0_28_w42 : WordOf .Arabic := [.Ba, .Ha, .Mim]
def v0_28_w43 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra]
def v0_28_w44 : WordOf .Arabic := [.Waw, .Ain, .Dal]
def v0_28_w45 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_28_w46 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_28_w47 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_28_w48 : WordOf .Arabic := [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif]
def v0_28_w49 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta]
def v0_28_w50 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_28_w51 : WordOf .Arabic := [.Mim, .Ghain, .Fa, .Ra, .Ha]
def v0_28_w52 : WordOf .Arabic := [.Waw, .Alif, .Jim, .Ra, .Alif]
def v0_28_w53 : WordOf .Arabic := [.Ain, .Zah, .Ya, .Mim, .Alif]
def v0_28 : VerseOf .Arabic := [v0_28_w0, v0_28_w1, v0_28_w2, v0_28_w3, v0_28_w4, v0_28_w5, v0_28_w6, v0_28_w7, v0_28_w8, v0_28_w9, v0_28_w10, v0_28_w11, v0_28_w12, v0_28_w13, v0_28_w14, v0_28_w15, v0_28_w16, v0_28_w17, v0_28_w18, v0_28_w19, v0_28_w20, v0_28_w21, v0_28_w22, v0_28_w23, v0_28_w24, v0_28_w25, v0_28_w26, v0_28_w27, v0_28_w28, v0_28_w29, v0_28_w30, v0_28_w31, v0_28_w32, v0_28_w33, v0_28_w34, v0_28_w35, v0_28_w36, v0_28_w37, v0_28_w38, v0_28_w39, v0_28_w40, v0_28_w41, v0_28_w42, v0_28_w43, v0_28_w44, v0_28_w45, v0_28_w46, v0_28_w47, v0_28_w48, v0_28_w49, v0_28_w50, v0_28_w51, v0_28_w52, v0_28_w53]
theorem v0_28_pair : verseCount .Arabic v0_28 = 249 ∧ verseTotal .Arabic v0_28 = 23398 := ⟨rfl, rfl⟩
