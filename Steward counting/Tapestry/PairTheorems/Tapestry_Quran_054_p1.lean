/-!
# The Tapestry — Quran 054, part 1 of 1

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


/-- 54:1 (Pym 41, 2884). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Qaf, .Ta, .Ra, .Ba, .Ta],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Waw, .Alif, .Nun, .Shin, .Qaf],
    [.Alif, .Lam, .Qaf, .Mim, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 41 ∧ verseTotal .Arabic v0_0 = 2884 := ⟨rfl, rfl⟩

/-- 54:2 (Pym 31, 2544). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Ya, .Ha],
    [.Ya, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Seen, .Ta, .Mim, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 31 ∧ verseTotal .Arabic v0_1 = 2544 := ⟨rfl, rfl⟩

/-- 54:3 (Pym 31, 2377). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Kaf, .Lam],
    [.Alif, .Mim, .Ra],
    [.Mim, .Seen, .Ta, .Qaf, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 31 ∧ verseTotal .Arabic v0_2 = 2377 := ⟨rfl, rfl⟩

/-- 54:4 (Pym 28, 756). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Ba, .Alif, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya, .Ha],
    [.Mim, .Zay, .Dal, .Jim, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 28 ∧ verseTotal .Arabic v0_3 = 756 := ⟨rfl, rfl⟩

/-- 54:5 (Pym 20, 3663). -/
def v0_4 : VerseOf .Arabic := [
    [.Hha, .Kaf, .Mim, .Ha],
    [.Ba, .Alif, .Lam, .Ghain, .Ha],
    [.Fa, .Mim, .Alif],
    [.Ta, .Ghain, .Nun],
    [.Alif, .Lam, .Nun, .Dhal, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 20 ∧ verseTotal .Arabic v0_4 = 3663 := ⟨rfl, rfl⟩

/-- 54:6 (Pym 28, 1549). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Ya, .Dal, .Ain],
    [.Alif, .Lam, .Dal, .Alif, .Ain],
    [.Alif, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Nun, .Kaf, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 28 ∧ verseTotal .Arabic v0_5 = 1549 := ⟨rfl, rfl⟩

/-- 54:7 (Pym 40, 4123). -/
def v0_6 : VerseOf .Arabic := [
    [.Kha, .Shin, .Ain, .Alif],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Jim, .Dal, .Alif, .Tha],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Jim, .Ra, .Alif, .Dal],
    [.Mim, .Nun, .Ta, .Shin, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 40 ∧ verseTotal .Arabic v0_6 = 4123 := ⟨rfl, rfl⟩

/-- 54:8 (Pym 35, 1957). -/
def v0_7 : VerseOf .Arabic := [
    [.Mim, .Ha, .Tta, .Ain, .Ya, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dal, .Alif, .Ain],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Ain, .Seen, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 35 ∧ verseTotal .Arabic v0_7 = 1957 := ⟨rfl, rfl⟩

/-- 54:9 (Pym 43, 2959). -/
def v0_8 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ain, .Ba, .Dal, .Nun, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Jim, .Nun, .Waw, .Nun],
    [.Waw, .Alif, .Zay, .Dal, .Jim, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 43 ∧ verseTotal .Arabic v0_8 = 2959 := ⟨rfl, rfl⟩

/-- 54:10 (Pym 21, 2322). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Dal, .Ain, .Alif],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ghain, .Lam, .Waw, .Ba],
    [.Fa, .Alif, .Nun, .Ta, .Sad, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 21 ∧ verseTotal .Arabic v0_9 = 2322 := ⟨rfl, rfl⟩

/-- 54:11 (Pym 26, 1143). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Fa, .Ta, .Hha, .Nun, .Alif],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Mim, .Alif, .Alif],
    [.Mim, .Nun, .Ha, .Mim, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 26 ∧ verseTotal .Arabic v0_10 = 1143 := ⟨rfl, rfl⟩

/-- 54:12 (Pym 38, 2962). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Fa, .Jim, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ain, .Ya, .Waw, .Nun, .Alif],
    [.Fa, .Alif, .Lam, .Ta, .Qaf, .Ya],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Mim, .Ra],
    [.Qaf, .Dal],
    [.Qaf, .Dal, .Ra]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 38 ∧ verseTotal .Arabic v0_11 = 2962 := ⟨rfl, rfl⟩

/-- 54:13 (Pym 22, 1667). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Hha, .Mim, .Lam, .Nun, .Alif, .Ha],
    [.Ain, .Lam, .Ya],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Waw, .Alif, .Hha],
    [.Waw, .Dal, .Seen, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 22 ∧ verseTotal .Arabic v0_12 = 1667 := ⟨rfl, rfl⟩

/-- 54:14 (Pym 24, 1300). -/
def v0_13 : VerseOf .Arabic := [
    [.Ta, .Jim, .Ra, .Ya],
    [.Ba, .Alif, .Ain, .Ya, .Nun, .Nun, .Alif],
    [.Jim, .Zay, .Alif, .Alif],
    [.Lam, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Kaf, .Fa, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 24 ∧ verseTotal .Arabic v0_13 = 1300 := ⟨rfl, rfl⟩

/-- 54:15 (Pym 23, 1302). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ta, .Ra, .Kaf, .Nun, .Alif, .Ha, .Alif],
    [.Alif, .Ya, .Ha],
    [.Fa, .Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Dal, .Kaf, .Ra]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 23 ∧ verseTotal .Arabic v0_14 = 1302 := ⟨rfl, rfl⟩

/-- 54:16 (Pym 16, 2000). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Waw, .Nun, .Dhal, .Ra]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 16 ∧ verseTotal .Arabic v0_15 = 2000 := ⟨rfl, rfl⟩

/-- 54:17 (Pym 29, 2292). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ya, .Seen, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Kaf, .Ra],
    [.Fa, .Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Dal, .Kaf, .Ra]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 29 ∧ verseTotal .Arabic v0_16 = 2292 := ⟨rfl, rfl⟩

/-- 54:18 (Pym 23, 3197). -/
def v0_17 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Ain, .Alif, .Dal],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Waw, .Nun, .Dhal, .Ra]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 23 ∧ verseTotal .Arabic v0_17 = 3197 := ⟨rfl, rfl⟩

/-- 54:19 (Pym 36, 2353). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Ya, .Hha, .Alif],
    [.Sad, .Ra, .Sad, .Ra, .Alif],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim],
    [.Nun, .Hha, .Seen],
    [.Mim, .Seen, .Ta, .Mim, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 36 ∧ verseTotal .Arabic v0_18 = 2353 := ⟨rfl, rfl⟩

/-- 54:20 (Pym 27, 2007). -/
def v0_19 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ain],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Ain, .Jim, .Alif, .Zay],
    [.Nun, .Kha, .Lam],
    [.Mim, .Nun, .Qaf, .Ain, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 27 ∧ verseTotal .Arabic v0_19 = 2007 := ⟨rfl, rfl⟩

/-- 54:21 (Pym 16, 2000). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Waw, .Nun, .Dhal, .Ra]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 16 ∧ verseTotal .Arabic v0_20 = 2000 := ⟨rfl, rfl⟩

/-- 54:22 (Pym 29, 2292). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ya, .Seen, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Kaf, .Ra],
    [.Fa, .Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Dal, .Kaf, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 29 ∧ verseTotal .Arabic v0_21 = 2292 := ⟨rfl, rfl⟩

/-- 54:23 (Pym 14, 2655). -/
def v0_22 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Tha, .Mim, .Waw, .Dal],
    [.Ba, .Alif, .Lam, .Nun, .Dhal, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 14 ∧ verseTotal .Arabic v0_22 = 2655 := ⟨rfl, rfl⟩

/-- 54:24 (Pym 41, 3431). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Shin, .Ra, .Alif],
    [.Mim, .Nun, .Alif],
    [.Waw, .Alif, .Hha, .Dal, .Alif],
    [.Nun, .Ta, .Ba, .Ain, .Ha],
    [.Alif, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Waw, .Seen, .Ain, .Ra]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 41 ∧ verseTotal .Arabic v0_23 = 3431 := ⟨rfl, rfl⟩

/-- 54:25 (Pym 32, 2678). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Kaf, .Dhal, .Alif, .Ba],
    [.Alif, .Shin, .Ra]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 32 ∧ verseTotal .Arabic v0_24 = 2678 := ⟨rfl, rfl⟩

/-- 54:26 (Pym 23, 2647). -/
def v0_25 : VerseOf .Arabic := [
    [.Seen, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Ghain, .Dal, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Shin, .Ra]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 23 ∧ verseTotal .Arabic v0_25 = 2647 := ⟨rfl, rfl⟩

/-- 54:27 (Pym 35, 2321). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Mim, .Ra, .Seen, .Lam, .Waw],
    [.Alif, .Lam, .Nun, .Alif, .Qaf, .Ha],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Ha, .Mim],
    [.Fa, .Alif, .Ra, .Ta, .Qaf, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Sad, .Tta, .Ba, .Ra]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 35 ∧ verseTotal .Arabic v0_26 = 2321 := ⟨rfl, rfl⟩

/-- 54:28 (Pym 32, 2549). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Qaf, .Seen, .Mim, .Ha],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Shin, .Ra, .Ba],
    [.Mim, .Hha, .Ta, .Dad, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 32 ∧ verseTotal .Arabic v0_27 = 2549 := ⟨rfl, rfl⟩

/-- 54:29 (Pym 22, 1308). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Nun, .Alif, .Dal, .Waw, .Alif],
    [.Sad, .Alif, .Hha, .Ba, .Ha, .Mim],
    [.Fa, .Ta, .Ain, .Alif, .Tta, .Ya],
    [.Fa, .Ain, .Qaf, .Ra]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 22 ∧ verseTotal .Arabic v0_28 = 1308 := ⟨rfl, rfl⟩

/-- 54:30 (Pym 16, 2000). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Waw, .Nun, .Dhal, .Ra]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 16 ∧ verseTotal .Arabic v0_29 = 2000 := ⟨rfl, rfl⟩

/-- 54:31 (Pym 41, 2798). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Sad, .Ya, .Hha, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Fa, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Kaf, .Ha, .Shin, .Ya, .Mim],
    [.Alif, .Lam, .Mim, .Hha, .Ta, .Zah, .Ra]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 41 ∧ verseTotal .Arabic v0_30 = 2798 := ⟨rfl, rfl⟩

/-- 54:32 (Pym 29, 2292). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ya, .Seen, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Kaf, .Ra],
    [.Fa, .Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Dal, .Kaf, .Ra]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 29 ∧ verseTotal .Arabic v0_31 = 2292 := ⟨rfl, rfl⟩

/-- 54:33 (Pym 16, 2296). -/
def v0_32 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Waw, .Tta],
    [.Ba, .Alif, .Lam, .Nun, .Dhal, .Ra]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 16 ∧ verseTotal .Arabic v0_32 = 2296 := ⟨rfl, rfl⟩

/-- 54:34 (Pym 38, 1188). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Alif, .Sad, .Ba, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam],
    [.Lam, .Waw, .Tta],
    [.Nun, .Jim, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Seen, .Hha, .Ra]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 38 ∧ verseTotal .Arabic v0_33 = 1188 := ⟨rfl, rfl⟩

/-- 54:35 (Pym 24, 1880). -/
def v0_34 : VerseOf .Arabic := [
    [.Nun, .Ain, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Mim, .Nun],
    [.Shin, .Kaf, .Ra]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 24 ∧ verseTotal .Arabic v0_34 = 1880 := ⟨rfl, rfl⟩

/-- 54:36 (Pym 29, 3609). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Nun, .Dhal, .Ra, .Ha, .Mim],
    [.Ba, .Tta, .Shin, .Ta, .Nun, .Alif],
    [.Fa, .Ta, .Mim, .Alif, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Nun, .Dhal, .Ra]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 29 ∧ verseTotal .Arabic v0_35 = 3609 := ⟨rfl, rfl⟩

/-- 54:37 (Pym 43, 4425). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ra, .Alif, .Waw, .Dal, .Waw, .Ha],
    [.Ain, .Nun],
    [.Dad, .Ya, .Fa, .Ha],
    [.Fa, .Tta, .Mim, .Seen, .Nun, .Alif],
    [.Alif, .Ain, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Waw, .Nun, .Dhal, .Ra]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 43 ∧ verseTotal .Arabic v0_36 = 4425 := ⟨rfl, rfl⟩

/-- 54:38 (Pym 22, 2085). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Sad, .Ba, .Hha, .Ha, .Mim],
    [.Ba, .Kaf, .Ra, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Seen, .Ta, .Qaf, .Ra]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 22 ∧ verseTotal .Arabic v0_37 = 2085 := ⟨rfl, rfl⟩

/-- 54:39 (Pym 15, 2632). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Waw, .Nun, .Dhal, .Ra]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 15 ∧ verseTotal .Arabic v0_38 = 2632 := ⟨rfl, rfl⟩

/-- 54:40 (Pym 29, 2292). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ya, .Seen, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Kaf, .Ra],
    [.Fa, .Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Dal, .Kaf, .Ra]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 29 ∧ verseTotal .Arabic v0_39 = 2292 := ⟨rfl, rfl⟩

/-- 54:41 (Pym 19, 1563). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Dhal, .Ra]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 19 ∧ verseTotal .Arabic v0_40 = 1563 := ⟨rfl, rfl⟩

/-- 54:42 (Pym 36, 4866). -/
def v0_41 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Kaf, .Lam, .Ha, .Alif],
    [.Fa, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Kha, .Dhal],
    [.Ain, .Zay, .Ya, .Zay],
    [.Mim, .Qaf, .Ta, .Dal, .Ra]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 36 ∧ verseTotal .Arabic v0_41 = 4866 := ⟨rfl, rfl⟩

/-- 54:43 (Pym 35, 2039). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Kaf, .Fa, .Alif, .Ra, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Mim],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ra, .Alif, .Alif, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Zay, .Ba, .Ra]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 35 ∧ verseTotal .Arabic v0_42 = 2039 := ⟨rfl, rfl⟩

/-- 54:44 (Pym 20, 1254). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Nun, .Hha, .Nun],
    [.Jim, .Mim, .Ya, .Ain],
    [.Mim, .Nun, .Ta, .Sad, .Ra]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 20 ∧ verseTotal .Arabic v0_43 = 1254 := ⟨rfl, rfl⟩

/-- 54:45 (Pym 21, 611). -/
def v0_44 : VerseOf .Arabic := [
    [.Seen, .Ya, .Ha, .Zay, .Mim],
    [.Alif, .Lam, .Jim, .Mim, .Ain],
    [.Waw, .Ya, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Dal, .Ba, .Ra]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 21 ∧ verseTotal .Arabic v0_44 = 611 := ⟨rfl, rfl⟩

/-- 54:46 (Pym 29, 804). -/
def v0_45 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Mim, .Waw, .Ain, .Dal, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Dal, .Ha, .Ya],
    [.Waw, .Alif, .Mim, .Ra]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 29 ∧ verseTotal .Arabic v0_45 = 804 := ⟨rfl, rfl⟩

/-- 54:47 (Pym 20, 1712). -/
def v0_46 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Waw, .Seen, .Ain, .Ra]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 20 ∧ verseTotal .Arabic v0_46 = 1712 := ⟨rfl, rfl⟩

/-- 54:48 (Pym 35, 2012). -/
def v0_47 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Seen, .Hha, .Ba, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Mim, .Seen],
    [.Seen, .Qaf, .Ra]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 35 ∧ verseTotal .Arabic v0_47 = 2012 := ⟨rfl, rfl⟩

/-- 54:49 (Pym 18, 1505). -/
def v0_48 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha],
    [.Ba, .Qaf, .Dal, .Ra]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 18 ∧ verseTotal .Arabic v0_48 = 1505 := ⟨rfl, rfl⟩

/-- 54:50 (Pym 26, 818). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Kaf, .Lam, .Mim, .Hha],
    [.Ba, .Alif, .Lam, .Ba, .Sad, .Ra]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 26 ∧ verseTotal .Arabic v0_49 = 818 := ⟨rfl, rfl⟩

/-- 54:51 (Pym 26, 1158). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Shin, .Ya, .Alif, .Ain, .Kaf, .Mim],
    [.Fa, .Ha, .Lam],
    [.Mim, .Nun],
    [.Mim, .Dal, .Kaf, .Ra]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 26 ∧ verseTotal .Arabic v0_50 = 1158 := ⟨rfl, rfl⟩

/-- 54:52 (Pym 18, 888). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ain, .Lam, .Waw, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Zay, .Ba, .Ra]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 18 ∧ verseTotal .Arabic v0_51 = 888 := ⟨rfl, rfl⟩

/-- 54:53 (Pym 17, 2303). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam],
    [.Sad, .Ghain, .Ya, .Ra],
    [.Waw, .Kaf, .Ba, .Ya, .Ra],
    [.Mim, .Seen, .Ta, .Tta, .Ra]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 17 ∧ verseTotal .Arabic v0_52 = 2303 := ⟨rfl, rfl⟩

/-- 54:54 (Pym 19, 1487). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Nun, .Ha, .Ra]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 19 ∧ verseTotal .Arabic v0_53 = 1487 := ⟨rfl, rfl⟩

/-- 54:55 (Pym 21, 1466). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Mim, .Qaf, .Ain, .Dal],
    [.Sad, .Dal, .Qaf],
    [.Ain, .Nun, .Dal],
    [.Mim, .Lam, .Ya, .Kaf],
    [.Mim, .Qaf, .Ta, .Dal, .Ra]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 21 ∧ verseTotal .Arabic v0_54 = 1466 := ⟨rfl, rfl⟩
