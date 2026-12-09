/-!
# The Tapestry — Quran 050, part 1 of 1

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


/-- 50:1 (Pym 33, 1362). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Qaf],
    [.Waw, .Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Mim, .Jim, .Ya, .Dal]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 33 ∧ verseTotal .Arabic v0_0 = 1362 := ⟨rfl, rfl⟩

/-- 50:2 (Pym 44, 3041). -/
def v0_1 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ain, .Jim, .Ba, .Waw, .Alif],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Nun, .Dhal, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Shin, .Ya, .Alif],
    [.Ain, .Jim, .Ya, .Ba]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 44 ∧ verseTotal .Arabic v0_1 = 3041 := ⟨rfl, rfl⟩

/-- 50:3 (Pym 27, 2984). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Alif, .Dhal, .Alif],
    [.Mim, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ra, .Jim, .Ain],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 27 ∧ verseTotal .Arabic v0_2 = 2984 := ⟨rfl, rfl⟩

/-- 50:4 (Pym 36, 3745). -/
def v0_3 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Nun, .Alif],
    [.Mim, .Alif],
    [.Ta, .Nun, .Qaf, .Sad],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Ain, .Nun, .Dal, .Nun, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Hha, .Fa, .Ya, .Zah]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 36 ∧ verseTotal .Arabic v0_3 = 3745 := ⟨rfl, rfl⟩

/-- 50:5 (Pym 32, 1732). -/
def v0_4 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Mim, .Ra],
    [.Mim, .Ra, .Ya, .Jim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 32 ∧ verseTotal .Arabic v0_4 = 1732 := ⟨rfl, rfl⟩

/-- 50:6 (Pym 53, 2494). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Kaf, .Ya, .Fa],
    [.Ba, .Nun, .Ya, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Zay, .Ya, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Alif],
    [.Mim, .Nun],
    [.Fa, .Ra, .Waw, .Jim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 53 ∧ verseTotal .Arabic v0_5 = 2494 := ⟨rfl, rfl⟩

/-- 50:7 (Pym 51, 2496). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Dal, .Dal, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Qaf, .Ya, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Waw, .Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Zay, .Waw, .Jim],
    [.Ba, .Ha, .Ya, .Jim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 51 ∧ verseTotal .Arabic v0_6 = 2496 := ⟨rfl, rfl⟩

/-- 50:8 (Pym 20, 1891). -/
def v0_7 : VerseOf .Arabic := [
    [.Ta, .Ba, .Sad, .Ra, .Ha],
    [.Waw, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Kaf, .Lam],
    [.Ain, .Ba, .Dal],
    [.Mim, .Nun, .Ya, .Ba]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 20 ∧ verseTotal .Arabic v0_7 = 1891 := ⟨rfl, rfl⟩

/-- 50:9 (Pym 45, 1877). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Mim, .Ba, .Alif, .Ra, .Kaf, .Alif],
    [.Fa, .Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Ba, .Ha],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Hha, .Ba],
    [.Alif, .Lam, .Hha, .Sad, .Ya, .Dal]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 45 ∧ verseTotal .Arabic v0_8 = 1877 := ⟨rfl, rfl⟩

/-- 50:10 (Pym 22, 2290). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Nun, .Kha, .Lam],
    [.Ba, .Alif, .Seen, .Qaf, .Alif, .Ta],
    [.Lam, .Ha, .Alif],
    [.Tta, .Lam, .Ain],
    [.Nun, .Dad, .Ya, .Dal]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 22 ∧ verseTotal .Arabic v0_9 = 2290 := ⟨rfl, rfl⟩

/-- 50:11 (Pym 37, 2640). -/
def v0_10 : VerseOf .Arabic := [
    [.Ra, .Zay, .Qaf, .Alif],
    [.Lam, .Lam, .Ain, .Ba, .Alif, .Dal],
    [.Waw, .Alif, .Hha, .Ya, .Ya, .Nun, .Alif],
    [.Ba, .Ha],
    [.Ba, .Lam, .Dal, .Ha],
    [.Mim, .Ya, .Ta, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Kha, .Ra, .Waw, .Jim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 37 ∧ verseTotal .Arabic v0_10 = 2640 := ⟨rfl, rfl⟩

/-- 50:12 (Pym 30, 2464). -/
def v0_11 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Seen],
    [.Waw, .Tha, .Mim, .Waw, .Dal]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 30 ∧ verseTotal .Arabic v0_11 = 2464 := ⟨rfl, rfl⟩

/-- 50:13 (Pym 19, 1202). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Ain, .Alif, .Dal],
    [.Waw, .Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Alif, .Kha, .Waw, .Alif, .Nun],
    [.Lam, .Waw, .Tta]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 19 ∧ verseTotal .Arabic v0_12 = 1202 := ⟨rfl, rfl⟩

/-- 50:14 (Pym 36, 2170). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Qaf, .Waw, .Mim],
    [.Ta, .Ba, .Ain],
    [.Kaf, .Lam],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Fa, .Hha, .Qaf],
    [.Waw, .Ain, .Ya, .Dal]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 36 ∧ verseTotal .Arabic v0_13 = 2170 := ⟨rfl, rfl⟩

/-- 50:15 (Pym 36, 2153). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ain, .Ya, .Ya, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Waw, .Lam],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Lam, .Ba, .Seen],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Jim, .Dal, .Ya, .Dal]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 36 ∧ verseTotal .Arabic v0_14 = 2153 := ⟨rfl, rfl⟩

/-- 50:16 (Pym 57, 2929). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Waw, .Nun, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Waw, .Seen, .Waw, .Seen],
    [.Ba, .Ha],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Nun, .Hha, .Nun],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Hha, .Ba, .Lam],
    [.Alif, .Lam, .Waw, .Ra, .Ya, .Dal]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 57 ∧ verseTotal .Arabic v0_15 = 2929 := ⟨rfl, rfl⟩

/-- 50:17 (Pym 37, 2886). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ya, .Ta, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Lam, .Qaf, .Ya, .Alif, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun],
    [.Waw, .Ain, .Nun],
    [.Alif, .Lam, .Shin, .Mim, .Alif, .Lam],
    [.Qaf, .Ain, .Ya, .Dal]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 37 ∧ verseTotal .Arabic v0_16 = 2886 := ⟨rfl, rfl⟩

/-- 50:18 (Pym 26, 2164). -/
def v0_17 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Lam, .Fa, .Zah],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Lam, .Dal, .Ya, .Ha],
    [.Ra, .Qaf, .Ya, .Ba],
    [.Ain, .Ta, .Ya, .Dal]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 26 ∧ verseTotal .Arabic v0_17 = 2164 := ⟨rfl, rfl⟩

/-- 50:19 (Pym 34, 3092). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif, .Ta],
    [.Seen, .Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun, .Ha],
    [.Ta, .Hha, .Ya, .Dal]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 34 ∧ verseTotal .Arabic v0_18 = 3092 := ⟨rfl, rfl⟩

/-- 50:20 (Pym 23, 2080). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Waw, .Ain, .Ya, .Dal]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 23 ∧ verseTotal .Arabic v0_19 = 2080 := ⟨rfl, rfl⟩

/-- 50:21 (Pym 23, 1263). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif, .Ta],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Ain, .Ha, .Alif],
    [.Seen, .Alif, .Ya, .Qaf],
    [.Waw, .Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 23 ∧ verseTotal .Arabic v0_20 = 1263 := ⟨rfl, rfl⟩

/-- 50:22 (Pym 45, 4812). -/
def v0_21 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Nun, .Ta],
    [.Fa, .Ya],
    [.Ghain, .Fa, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Kaf, .Shin, .Fa, .Nun, .Alif],
    [.Ain, .Nun, .Kaf],
    [.Ghain, .Tta, .Alif, .Alif, .Kaf],
    [.Fa, .Ba, .Sad, .Ra, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Hha, .Dal, .Ya, .Dal]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 45 ∧ verseTotal .Arabic v0_21 = 4812 := ⟨rfl, rfl⟩

/-- 50:23 (Pym 21, 1777). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Qaf, .Ra, .Ya, .Nun, .Ha],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Lam, .Dal, .Ya],
    [.Ain, .Ta, .Ya, .Dal]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 21 ∧ verseTotal .Arabic v0_22 = 1777 := ⟨rfl, rfl⟩

/-- 50:24 (Pym 21, 815). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Lam, .Qaf, .Ya, .Alif],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kaf, .Lam],
    [.Kaf, .Fa, .Alif, .Ra],
    [.Ain, .Nun, .Ya, .Dal]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 21 ∧ verseTotal .Arabic v0_23 = 815 := ⟨rfl, rfl⟩

/-- 50:25 (Pym 17, 1797). -/
def v0_24 : VerseOf .Arabic := [
    [.Mim, .Nun, .Alif, .Ain],
    [.Lam, .Lam, .Kha, .Ya, .Ra],
    [.Mim, .Ain, .Ta, .Dal],
    [.Mim, .Ra, .Ya, .Ba]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 17 ∧ verseTotal .Arabic v0_24 = 1797 := ⟨rfl, rfl⟩

/-- 50:26 (Pym 41, 3328). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Fa, .Alif, .Lam, .Qaf, .Ya, .Alif, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 41 ∧ verseTotal .Arabic v0_25 = 3328 := ⟨rfl, rfl⟩

/-- 50:27 (Pym 37, 3429). -/
def v0_26 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Ra, .Ya, .Nun, .Ha],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Alif],
    [.Alif, .Tta, .Ghain, .Ya, .Ta, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 37 ∧ verseTotal .Arabic v0_26 = 3429 := ⟨rfl, rfl⟩

/-- 50:28 (Pym 34, 2621). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ta, .Kha, .Ta, .Sad, .Mim, .Waw, .Alif],
    [.Lam, .Dal, .Ya],
    [.Waw, .Qaf, .Dal],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Waw, .Ain, .Ya, .Dal]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 34 ∧ verseTotal .Arabic v0_27 = 2621 := ⟨rfl, rfl⟩

/-- 50:29 (Pym 31, 1516). -/
def v0_28 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Ba, .Dal, .Lam],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Lam, .Dal, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Zah, .Lam, .Alif, .Mim],
    [.Lam, .Lam, .Ain, .Ba, .Ya, .Dal]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 31 ∧ verseTotal .Arabic v0_28 = 1516 := ⟨rfl, rfl⟩

/-- 50:30 (Pym 33, 2005). -/
def v0_29 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Lam, .Jim, .Ha, .Nun, .Mim],
    [.Ha, .Lam],
    [.Alif, .Mim, .Ta, .Lam, .Alif, .Ta],
    [.Waw, .Ta, .Qaf, .Waw, .Lam],
    [.Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Zay, .Ya, .Dal]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 33 ∧ verseTotal .Arabic v0_29 = 2005 := ⟨rfl, rfl⟩

/-- 50:31 (Pym 25, 2569). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Alif, .Zay, .Lam, .Fa, .Ta],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 25 ∧ verseTotal .Arabic v0_30 = 2569 := ⟨rfl, rfl⟩

/-- 50:32 (Pym 22, 2371). -/
def v0_31 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Lam, .Kaf, .Lam],
    [.Alif, .Waw, .Alif, .Ba],
    [.Hha, .Fa, .Ya, .Zah]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 22 ∧ verseTotal .Arabic v0_31 = 2371 := ⟨rfl, rfl⟩

/-- 50:33 (Pym 29, 2621). -/
def v0_32 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kha, .Shin, .Ya],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Jim, .Alif, .Alif],
    [.Ba, .Qaf, .Lam, .Ba],
    [.Mim, .Nun, .Ya, .Ba]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 29 ∧ verseTotal .Arabic v0_32 = 2621 := ⟨rfl, rfl⟩

/-- 50:34 (Pym 24, 2257). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Ha, .Alif],
    [.Ba, .Seen, .Lam, .Alif, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Kha, .Lam, .Waw, .Dal]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 24 ∧ verseTotal .Arabic v0_33 = 2257 := ⟨rfl, rfl⟩

/-- 50:35 (Pym 25, 742). -/
def v0_34 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Dal, .Ya, .Nun, .Alif],
    [.Mim, .Zay, .Ya, .Dal]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 25 ∧ verseTotal .Arabic v0_34 = 742 := ⟨rfl, rfl⟩

/-- 50:36 (Pym 54, 2257). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Nun],
    [.Ha, .Mim],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ba, .Tta, .Shin, .Alif],
    [.Fa, .Nun, .Qaf, .Ba, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Dal],
    [.Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Hha, .Ya, .Sad]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 54 ∧ verseTotal .Arabic v0_35 = 2257 := ⟨rfl, rfl⟩

/-- 50:37 (Pym 41, 2894). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha],
    [.Qaf, .Lam, .Ba],
    [.Alif, .Waw],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Ha, .Waw],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 41 ∧ verseTotal .Arabic v0_36 = 2894 := ⟨rfl, rfl⟩

/-- 50:38 (Pym 54, 4586). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ta, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Mim, .Seen, .Nun, .Alif],
    [.Mim, .Nun],
    [.Lam, .Ghain, .Waw, .Ba]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 54 ∧ verseTotal .Arabic v0_37 = 4586 := ⟨rfl, rfl⟩

/-- 50:39 (Pym 49, 3133). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Waw, .Seen, .Ba, .Hha],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Qaf, .Ba, .Lam],
    [.Tta, .Lam, .Waw, .Ain],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Qaf, .Ba, .Lam],
    [.Alif, .Lam, .Ghain, .Ra, .Waw, .Ba]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 49 ∧ verseTotal .Arabic v0_38 = 3133 := ⟨rfl, rfl⟩

/-- 50:40 (Pym 25, 670). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Seen, .Ba, .Hha, .Ha],
    [.Waw, .Alif, .Dal, .Ba, .Alif, .Ra],
    [.Alif, .Lam, .Seen, .Jim, .Waw, .Dal]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 25 ∧ verseTotal .Arabic v0_39 = 670 := ⟨rfl, rfl⟩

/-- 50:41 (Pym 29, 1337). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Mim, .Ain],
    [.Ya, .Waw, .Mim],
    [.Ya, .Nun, .Alif, .Dal],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Dal],
    [.Mim, .Nun],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Qaf, .Ra, .Ya, .Ba]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 29 ∧ verseTotal .Arabic v0_40 = 1337 := ⟨rfl, rfl⟩

/-- 50:42 (Pym 32, 2223). -/
def v0_41 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Ya, .Hha, .Ha],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Kha, .Ra, .Waw, .Jim]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 32 ∧ verseTotal .Arabic v0_41 = 2223 := ⟨rfl, rfl⟩

/-- 50:43 (Pym 27, 1213). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Nun, .Hha, .Ya, .Ya],
    [.Waw, .Nun, .Mim, .Ya, .Ta],
    [.Waw, .Alif, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 27 ∧ verseTotal .Arabic v0_42 = 1213 := ⟨rfl, rfl⟩

/-- 50:44 (Pym 36, 4184). -/
def v0_43 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Shin, .Qaf, .Qaf],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Mim],
    [.Seen, .Ra, .Alif, .Ain, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Hha, .Shin, .Ra],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 36 ∧ verseTotal .Arabic v0_43 = 4184 := ⟨rfl, rfl⟩

/-- 50:45 (Pym 53, 3610). -/
def v0_44 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Jim, .Ba, .Alif, .Ra],
    [.Fa, .Dhal, .Kaf, .Ra],
    [.Ba, .Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ya, .Kha, .Alif, .Fa],
    [.Waw, .Ain, .Ya, .Dal]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 53 ∧ verseTotal .Arabic v0_44 = 3610 := ⟨rfl, rfl⟩
