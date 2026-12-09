/-!
# The Tapestry — Quran 031, part 1 of 1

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


/-- 31:1 (Pym 22, 857). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 857 := ⟨rfl, rfl⟩

/-- 31:2 (Pym 19, 1425). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 19 ∧ verseTotal .Arabic v0_1 = 1425 := ⟨rfl, rfl⟩

/-- 31:3 (Pym 16, 556). -/
def v0_2 : VerseOf .Arabic := [
    [.Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 16 ∧ verseTotal .Arabic v0_2 = 556 := ⟨rfl, rfl⟩

/-- 31:4 (Pym 47, 2863). -/
def v0_3 : VerseOf .Arabic := [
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
theorem v0_3_pair : verseCount .Arabic v0_3 = 47 ∧ verseTotal .Arabic v0_3 = 2863 := ⟨rfl, rfl⟩

/-- 31:5 (Pym 33, 896). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 33 ∧ verseTotal .Arabic v0_4 = 896 := ⟨rfl, rfl⟩

/-- 31:6 (Pym 72, 7113). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Shin, .Ta, .Ra, .Ya],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Tha],
    [.Lam, .Ya, .Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Waw, .Ya, .Ta, .Kha, .Dhal, .Ha, .Alif],
    [.Ha, .Zay, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 72 ∧ verseTotal .Arabic v0_5 = 7113 := ⟨rfl, rfl⟩

/-- 31:7 (Pym 67, 5899). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Lam, .Ya],
    [.Mim, .Seen, .Ta, .Kaf, .Ba, .Ra, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Ha, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Dhal, .Nun, .Ya, .Ha],
    [.Waw, .Qaf, .Ra, .Alif],
    [.Fa, .Ba, .Shin, .Ra, .Ha],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 67 ∧ verseTotal .Arabic v0_6 = 5899 := ⟨rfl, rfl⟩

/-- 31:8 (Pym 39, 2384). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 39 ∧ verseTotal .Arabic v0_7 = 2384 := ⟨rfl, rfl⟩

/-- 31:9 (Pym 35, 1297). -/
def v0_8 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 35 ∧ verseTotal .Arabic v0_8 = 1297 := ⟨rfl, rfl⟩

/-- 31:10 (Pym 105, 7642). -/
def v0_9 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Mim, .Dal],
    [.Ta, .Ra, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Qaf, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ta, .Mim, .Ya, .Dal],
    [.Ba, .Kaf, .Mim],
    [.Waw, .Ba, .Tha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Dal, .Alif, .Ba, .Ha],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Zay, .Waw, .Jim],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 105 ∧ verseTotal .Arabic v0_9 = 7642 := ⟨rfl, rfl⟩

/-- 31:11 (Pym 54, 6410). -/
def v0_10 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Ra, .Waw, .Nun, .Ya],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Ba, .Lam],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 54 ∧ verseTotal .Arabic v0_10 = 6410 := ⟨rfl, rfl⟩

/-- 31:12 (Pym 70, 4832). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Lam, .Qaf, .Mim, .Alif, .Nun],
    [.Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Shin, .Kaf, .Ra],
    [.Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Kaf, .Ra],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Shin, .Kaf, .Ra],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Nun, .Ya],
    [.Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 70 ∧ verseTotal .Arabic v0_11 = 4832 := ⟨rfl, rfl⟩

/-- 31:13 (Pym 54, 5863). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Mim, .Alif, .Nun],
    [.Lam, .Alif, .Ba, .Nun, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ya, .Ain, .Zah, .Ha],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Lam, .Alif],
    [.Ta, .Shin, .Ra, .Kaf],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ra, .Kaf],
    [.Lam, .Zah, .Lam, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 54 ∧ verseTotal .Arabic v0_12 = 5863 := ⟨rfl, rfl⟩

/-- 31:14 (Pym 76, 2780). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Waw, .Sad, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ba, .Waw, .Alif, .Lam, .Dal, .Ya, .Ha],
    [.Hha, .Mim, .Lam, .Ta, .Ha],
    [.Alif, .Mim, .Ha],
    [.Waw, .Ha, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Waw, .Ha, .Nun],
    [.Waw, .Fa, .Sad, .Alif, .Lam, .Ha],
    [.Fa, .Ya],
    [.Ain, .Alif, .Mim, .Ya, .Nun],
    [.Alif, .Nun],
    [.Alif, .Shin, .Kaf, .Ra],
    [.Lam, .Ya],
    [.Waw, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 76 ∧ verseTotal .Arabic v0_13 = 2780 := ⟨rfl, rfl⟩

/-- 31:15 (Pym 112, 5966). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Jim, .Alif, .Ha, .Dal, .Alif, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ta, .Shin, .Ra, .Kaf],
    [.Ba, .Ya],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Tta, .Ain, .Ha, .Mim, .Alif],
    [.Waw, .Sad, .Alif, .Hha, .Ba, .Ha, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Mim, .Ain, .Ra, .Waw, .Fa, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Seen, .Ba, .Ya, .Lam],
    [.Mim, .Nun],
    [.Alif, .Nun, .Alif, .Ba],
    [.Alif, .Lam, .Ya],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Fa, .Alif, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 112 ∧ verseTotal .Arabic v0_14 = 5966 := ⟨rfl, rfl⟩

/-- 31:16 (Pym 82, 7054). -/
def v0_15 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Nun, .Ha, .Alif],
    [.Alif, .Nun],
    [.Ta, .Kaf],
    [.Mim, .Tha, .Qaf, .Alif, .Lam],
    [.Hha, .Ba, .Ha],
    [.Mim, .Nun],
    [.Kha, .Ra, .Dal, .Lam],
    [.Fa, .Ta, .Kaf, .Nun],
    [.Fa, .Ya],
    [.Sad, .Kha, .Ra, .Ha],
    [.Alif, .Waw],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Alif, .Waw],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Alif, .Ta],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Tta, .Ya, .Fa],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 82 ∧ verseTotal .Arabic v0_15 = 7054 := ⟨rfl, rfl⟩

/-- 31:17 (Pym 69, 3420). -/
def v0_16 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Qaf, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Mim, .Ra],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Alif, .Nun, .Ha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Alif, .Sad, .Ba, .Ra],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Kaf],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ain, .Zay, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 69 ∧ verseTotal .Arabic v0_16 = 3420 := ⟨rfl, rfl⟩

/-- 31:18 (Pym 54, 5915). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Sad, .Ain, .Ra],
    [.Kha, .Dal, .Kaf],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Shin],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Ra, .Hha, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Kaf, .Lam],
    [.Mim, .Kha, .Ta, .Alif, .Lam],
    [.Fa, .Kha, .Waw, .Ra]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 54 ∧ verseTotal .Arabic v0_17 = 5915 := ⟨rfl, rfl⟩

/-- 31:19 (Pym 45, 5540). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Sad, .Dal],
    [.Fa, .Ya],
    [.Mim, .Shin, .Ya, .Kaf],
    [.Waw, .Alif, .Ghain, .Dad, .Dad],
    [.Mim, .Nun],
    [.Sad, .Waw, .Ta, .Kaf],
    [.Alif, .Nun],
    [.Alif, .Nun, .Kaf, .Ra],
    [.Alif, .Lam, .Alif, .Sad, .Waw, .Alif, .Ta],
    [.Lam, .Sad, .Waw, .Ta],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 45 ∧ verseTotal .Arabic v0_18 = 5540 := ⟨rfl, rfl⟩

/-- 31:20 (Pym 111, 8872). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Seen, .Ba, .Ghain],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Nun, .Ain, .Mim, .Ha],
    [.Zah, .Alif, .Ha, .Ra, .Ha],
    [.Waw, .Ba, .Alif, .Tta, .Nun, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Lam, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun, .Ya, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 111 ∧ verseTotal .Arabic v0_19 = 8872 := ⟨rfl, rfl⟩

/-- 31:21 (Pym 87, 4401). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam],
    [.Nun, .Ta, .Ba, .Ain],
    [.Mim, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 87 ∧ verseTotal .Arabic v0_20 = 4401 := ⟨rfl, rfl⟩

/-- 31:22 (Pym 66, 2832). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Seen, .Lam, .Mim],
    [.Waw, .Jim, .Ha, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Mim, .Hha, .Seen, .Nun],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Seen, .Ta, .Mim, .Seen, .Kaf],
    [.Ba, .Alif, .Lam, .Ain, .Ra, .Waw, .Ha],
    [.Alif, .Lam, .Waw, .Tha, .Qaf, .Ya],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 66 ∧ verseTotal .Arabic v0_21 = 2832 := ⟨rfl, rfl⟩

/-- 31:23 (Pym 64, 3485). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Fa, .Lam, .Alif],
    [.Ya, .Hha, .Zay, .Nun, .Kaf],
    [.Kaf, .Fa, .Ra, .Ha],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Ra, .Jim, .Ain, .Ha, .Mim],
    [.Fa, .Nun, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 64 ∧ verseTotal .Arabic v0_22 = 3485 := ⟨rfl, rfl⟩

/-- 31:24 (Pym 30, 5174). -/
def v0_23 : VerseOf .Arabic := [
    [.Nun, .Mim, .Ta, .Ain, .Ha, .Mim],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Tha, .Mim],
    [.Nun, .Dad, .Tta, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ghain, .Lam, .Ya, .Zah]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 30 ∧ verseTotal .Arabic v0_23 = 5174 := ⟨rfl, rfl⟩

/-- 31:25 (Pym 65, 4634). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 65 ∧ verseTotal .Arabic v0_24 = 4634 := ⟨rfl, rfl⟩

/-- 31:26 (Pym 40, 3085). -/
def v0_25 : VerseOf .Arabic := [
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 40 ∧ verseTotal .Arabic v0_25 = 3085 := ⟨rfl, rfl⟩

/-- 31:27 (Pym 78, 4272). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Shin, .Jim, .Ra, .Ha],
    [.Alif, .Qaf, .Lam, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ya, .Mim, .Dal, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Seen, .Ba, .Ain, .Ha],
    [.Alif, .Ba, .Hha, .Ra],
    [.Mim, .Alif],
    [.Nun, .Fa, .Dal, .Ta],
    [.Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 78 ∧ verseTotal .Arabic v0_26 = 4272 := ⟨rfl, rfl⟩

/-- 31:28 (Pym 41, 2365). -/
def v0_27 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ba, .Ain, .Tha, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Nun, .Fa, .Seen],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 41 ∧ verseTotal .Arabic v0_27 = 2365 := ⟨rfl, rfl⟩

/-- 31:29 (Pym 97, 5594). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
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
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 97 ∧ verseTotal .Arabic v0_28 = 5594 := ⟨rfl, rfl⟩

/-- 31:30 (Pym 58, 2023). -/
def v0_29 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Mim, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 58 ∧ verseTotal .Arabic v0_29 = 2023 := ⟨rfl, rfl⟩

/-- 31:31 (Pym 68, 5504). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Ta, .Jim, .Ra, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ba, .Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Ra, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Kaf, .Lam],
    [.Sad, .Ba, .Alif, .Ra],
    [.Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 68 ∧ verseTotal .Arabic v0_30 = 5504 := ⟨rfl, rfl⟩

/-- 31:32 (Pym 92, 7719). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ghain, .Shin, .Ya, .Ha, .Mim],
    [.Mim, .Waw, .Jim],
    [.Kaf, .Alif, .Lam, .Zah, .Lam, .Lam],
    [.Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Lam, .Mim, .Alif],
    [.Nun, .Jim, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ba, .Ra],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Qaf, .Ta, .Sad, .Dal],
    [.Waw, .Mim, .Alif],
    [.Ya, .Jim, .Hha, .Dal],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Lam],
    [.Kha, .Ta, .Alif, .Ra],
    [.Kaf, .Fa, .Waw, .Ra]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 92 ∧ verseTotal .Arabic v0_31 = 7719 := ⟨rfl, rfl⟩

/-- 31:33 (Pym 122, 7949). -/
def v0_32 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Kha, .Shin, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Jim, .Zay, .Ya],
    [.Waw, .Alif, .Lam, .Dal],
    [.Ain, .Nun],
    [.Waw, .Lam, .Dal, .Ha],
    [.Waw, .Lam, .Alif],
    [.Mim, .Waw, .Lam, .Waw, .Dal],
    [.Ha, .Waw],
    [.Jim, .Alif, .Zay],
    [.Ain, .Nun],
    [.Waw, .Alif, .Lam, .Dal, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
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
theorem v0_32_pair : verseCount .Arabic v0_32 = 122 ∧ verseTotal .Arabic v0_32 = 7949 := ⟨rfl, rfl⟩

/-- 31:34 (Pym 100, 9635). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Waw, .Ya, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ghain, .Ya, .Tha],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Hha, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Dal, .Ra, .Ya],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ta, .Kaf, .Seen, .Ba],
    [.Ghain, .Dal, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ta, .Dal, .Ra, .Ya],
    [.Nun, .Fa, .Seen],
    [.Ba, .Alif, .Ya],
    [.Alif, .Ra, .Dad],
    [.Ta, .Mim, .Waw, .Ta],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 100 ∧ verseTotal .Arabic v0_33 = 9635 := ⟨rfl, rfl⟩
