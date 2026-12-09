/-!
# The Tapestry — Quran 043, part 1 of 1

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


/-- 43:1 (Pym 21, 834). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Hha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 834 := ⟨rfl, rfl⟩

/-- 43:2 (Pym 13, 593). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 593 := ⟨rfl, rfl⟩

/-- 43:3 (Pym 30, 1692). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 30 ∧ verseTotal .Arabic v0_2 = 1692 := ⟨rfl, rfl⟩

/-- 43:4 (Pym 27, 960). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Fa, .Ya],
    [.Alif, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Dal, .Ya, .Nun, .Alif],
    [.Lam, .Ain, .Lam, .Ya],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 27 ∧ verseTotal .Arabic v0_3 = 960 := ⟨rfl, rfl⟩

/-- 43:5 (Pym 35, 3591). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Fa, .Nun, .Dad, .Ra, .Ba],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Sad, .Fa, .Hha, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 35 ∧ verseTotal .Arabic v0_4 = 3591 := ⟨rfl, rfl⟩

/-- 43:6 (Pym 23, 778). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Nun, .Ba, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 23 ∧ verseTotal .Arabic v0_5 = 778 := ⟨rfl, rfl⟩

/-- 43:7 (Pym 32, 1330). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Ba, .Ya],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 32 ∧ verseTotal .Arabic v0_6 = 1330 := ⟨rfl, rfl⟩

/-- 43:8 (Pym 32, 2493). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ba, .Tta, .Shin, .Alif],
    [.Waw, .Mim, .Dad, .Ya],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 32 ∧ verseTotal .Arabic v0_7 = 2493 := ⟨rfl, rfl⟩

/-- 43:9 (Pym 52, 4346). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Kha, .Lam, .Qaf, .Ha, .Nun],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 52 ∧ verseTotal .Arabic v0_8 = 4346 := ⟨rfl, rfl⟩

/-- 43:10 (Pym 45, 3459). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Ha, .Dal, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Ba, .Lam, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 45 ∧ verseTotal .Arabic v0_9 = 3459 := ⟨rfl, rfl⟩

/-- 43:11 (Pym 50, 4615). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Ba, .Qaf, .Dal, .Ra],
    [.Fa, .Alif, .Nun, .Shin, .Ra, .Nun, .Alif],
    [.Ba, .Ha],
    [.Ba, .Lam, .Dal, .Ha],
    [.Mim, .Ya, .Ta, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ta, .Kha, .Ra, .Jim, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 50 ∧ verseTotal .Arabic v0_10 = 4615 := ⟨rfl, rfl⟩

/-- 43:12 (Pym 49, 2950). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Zay, .Waw, .Alif, .Jim],
    [.Kaf, .Lam, .Ha, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Mim, .Alif],
    [.Ta, .Ra, .Kaf, .Ba, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 49 ∧ verseTotal .Arabic v0_11 = 2950 := ⟨rfl, rfl⟩

/-- 43:13 (Pym 84, 9818). -/
def v0_12 : VerseOf .Arabic := [
    [.Lam, .Ta, .Seen, .Ta, .Waw, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Zah, .Ha, .Waw, .Ra, .Ha],
    [.Tha, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Seen, .Ta, .Waw, .Ya, .Ta, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Seen, .Kha, .Ra],
    [.Lam, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Lam, .Ha],
    [.Mim, .Qaf, .Ra, .Nun, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 84 ∧ verseTotal .Arabic v0_12 = 9818 := ⟨rfl, rfl⟩

/-- 43:14 (Pym 19, 660). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Mim, .Nun, .Qaf, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 19 ∧ verseTotal .Arabic v0_13 = 660 := ⟨rfl, rfl⟩

/-- 43:15 (Pym 37, 1017). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Lam, .Kaf, .Fa, .Waw, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 37 ∧ verseTotal .Arabic v0_14 = 1017 := ⟨rfl, rfl⟩

/-- 43:16 (Pym 31, 3399). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Mim, .Mim, .Alif],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Ba, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Sad, .Fa, .Alif, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Nun, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 31 ∧ verseTotal .Arabic v0_15 = 3399 := ⟨rfl, rfl⟩

/-- 43:17 (Pym 46, 5289). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ba, .Shin, .Ra],
    [.Alif, .Hha, .Dal, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Dad, .Ra, .Ba],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Mim, .Tha, .Lam, .Alif],
    [.Zah, .Lam],
    [.Waw, .Jim, .Ha, .Ha],
    [.Mim, .Seen, .Waw, .Dal, .Alif],
    [.Waw, .Ha, .Waw],
    [.Kaf, .Zah, .Ya, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 46 ∧ verseTotal .Arabic v0_16 = 5289 := ⟨rfl, rfl⟩

/-- 43:18 (Pym 34, 2813). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Waw, .Mim, .Nun],
    [.Ya, .Nun, .Shin, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Lam, .Ya, .Ha],
    [.Waw, .Ha, .Waw],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Sad, .Alif, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 34 ∧ verseTotal .Arabic v0_17 = 2813 := ⟨rfl, rfl⟩

/-- 43:19 (Pym 66, 4940). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Nun, .Alif, .Tha, .Alif],
    [.Alif, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Kha, .Lam, .Qaf, .Ha, .Mim],
    [.Seen, .Ta, .Kaf, .Ta, .Ba],
    [.Shin, .Ha, .Alif, .Dal, .Ta, .Ha, .Mim],
    [.Waw, .Ya, .Seen, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 66 ∧ verseTotal .Arabic v0_18 = 4940 := ⟨rfl, rfl⟩

/-- 43:20 (Pym 53, 3206). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Mim, .Alif],
    [.Ain, .Ba, .Dal, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ba, .Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Kha, .Ra, .Sad, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 53 ∧ verseTotal .Arabic v0_19 = 3206 := ⟨rfl, rfl⟩

/-- 43:21 (Pym 33, 2007). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Fa, .Ha, .Mim],
    [.Ba, .Ha],
    [.Mim, .Seen, .Ta, .Mim, .Seen, .Kaf, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 33 ∧ verseTotal .Arabic v0_20 = 2007 := ⟨rfl, rfl⟩

/-- 43:22 (Pym 46, 1918). -/
def v0_21 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra, .Ha, .Mim],
    [.Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 46 ∧ verseTotal .Arabic v0_21 = 1918 := ⟨rfl, rfl⟩

/-- 43:23 (Pym 83, 5594). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Ta, .Ra, .Fa, .Waw, .Ha, .Alif],
    [.Alif, .Nun, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra, .Ha, .Mim],
    [.Mim, .Qaf, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 83 ∧ verseTotal .Arabic v0_22 = 5594 := ⟨rfl, rfl⟩

/-- 43:24 (Pym 60, 2711). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Waw, .Lam, .Waw],
    [.Jim, .Ya, .Ta, .Kaf, .Mim],
    [.Ba, .Alif, .Ha, .Dal, .Ya],
    [.Mim, .Mim, .Alif],
    [.Waw, .Jim, .Dal, .Ta, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ba, .Alif, .Alif, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta, .Mim],
    [.Ba, .Ha],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 60 ∧ verseTotal .Arabic v0_23 = 2711 := ⟨rfl, rfl⟩

/-- 43:25 (Pym 36, 3300). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ta, .Qaf, .Mim, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 36 ∧ verseTotal .Arabic v0_24 = 3300 := ⟨rfl, rfl⟩

/-- 43:26 (Pym 40, 2230). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Waw, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun, .Nun, .Ya],
    [.Ba, .Ra, .Alif, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 40 ∧ verseTotal .Arabic v0_25 = 2230 := ⟨rfl, rfl⟩

/-- 43:27 (Pym 22, 1397). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Tta, .Ra, .Nun, .Ya],
    [.Fa, .Alif, .Nun, .Ha],
    [.Seen, .Ya, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 22 ∧ verseTotal .Arabic v0_26 = 1397 := ⟨rfl, rfl⟩

/-- 43:28 (Pym 32, 1109). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Ha, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Ba, .Alif, .Qaf, .Ya, .Ha],
    [.Fa, .Ya],
    [.Ain, .Qaf, .Ba, .Ha],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 32 ∧ verseTotal .Arabic v0_27 = 1109 := ⟨rfl, rfl⟩

/-- 43:29 (Pym 39, 2052). -/
def v0_28 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Mim, .Ta, .Ain, .Ta],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Waw, .Alif, .Ba, .Alif, .Alif, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ra, .Seen, .Waw, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 39 ∧ verseTotal .Arabic v0_28 = 2052 := ⟨rfl, rfl⟩

/-- 43:30 (Pym 36, 1800). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Seen, .Hha, .Ra],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ba, .Ha],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 36 ∧ verseTotal .Arabic v0_29 = 1800 := ⟨rfl, rfl⟩

/-- 43:31 (Pym 42, 3640). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Nun, .Zay, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ra, .Jim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ta, .Ya, .Nun],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 42 ∧ verseTotal .Arabic v0_30 = 3640 := ⟨rfl, rfl⟩

/-- 43:32 (Pym 111, 12091). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Ha, .Mim],
    [.Ya, .Qaf, .Seen, .Mim, .Waw, .Nun],
    [.Ra, .Hha, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Nun, .Hha, .Nun],
    [.Qaf, .Seen, .Mim, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Mim, .Ain, .Ya, .Shin, .Ta, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ra, .Fa, .Ain, .Nun, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Fa, .Waw, .Qaf],
    [.Ba, .Ain, .Dad],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Lam, .Ya, .Ta, .Kha, .Dhal],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ba, .Ain, .Dad, .Alif],
    [.Seen, .Kha, .Ra, .Ya, .Alif],
    [.Waw, .Ra, .Hha, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Mim, .Mim, .Alif],
    [.Ya, .Jim, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 111 ∧ verseTotal .Arabic v0_31 = 12091 := ⟨rfl, rfl⟩

/-- 43:33 (Pym 77, 4683). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Lam, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Lam, .Ba, .Ya, .Waw, .Ta, .Ha, .Mim],
    [.Seen, .Qaf, .Fa, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Ha],
    [.Waw, .Mim, .Ain, .Alif, .Ra, .Jim],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Ya, .Zah, .Ha, .Ra, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 77 ∧ verseTotal .Arabic v0_32 = 4683 := ⟨rfl, rfl⟩

/-- 43:34 (Pym 30, 1591). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ba, .Ya, .Waw, .Ta, .Ha, .Mim],
    [.Alif, .Ba, .Waw, .Alif, .Ba, .Alif],
    [.Waw, .Seen, .Ra, .Ra, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Ya, .Ta, .Kaf, .Ya, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 30 ∧ verseTotal .Arabic v0_33 = 1591 := ⟨rfl, rfl⟩

/-- 43:35 (Pym 53, 4333). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Zay, .Kha, .Ra, .Fa, .Alif],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Alif],
    [.Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 53 ∧ verseTotal .Arabic v0_34 = 4333 := ⟨rfl, rfl⟩

/-- 43:36 (Pym 38, 3697). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Shin],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Nun, .Qaf, .Ya, .Dad],
    [.Lam, .Ha],
    [.Shin, .Ya, .Tta, .Alif, .Nun, .Alif],
    [.Fa, .Ha, .Waw],
    [.Lam, .Ha],
    [.Qaf, .Ra, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 38 ∧ verseTotal .Arabic v0_35 = 3697 := ⟨rfl, rfl⟩

/-- 43:37 (Pym 38, 1333). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Sad, .Dal, .Waw, .Nun, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 38 ∧ verseTotal .Arabic v0_36 = 1333 := ⟨rfl, rfl⟩

/-- 43:38 (Pym 49, 3268). -/
def v0_37 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf, .Ya, .Nun],
    [.Fa, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 49 ∧ verseTotal .Arabic v0_37 = 3268 := ⟨rfl, rfl⟩

/-- 43:39 (Pym 40, 4575). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun],
    [.Ya, .Nun, .Fa, .Ain, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Dhal],
    [.Zah, .Lam, .Mim, .Ta, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Shin, .Ta, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 40 ∧ verseTotal .Arabic v0_38 = 4575 := ⟨rfl, rfl⟩

/-- 43:40 (Pym 40, 3060). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Fa, .Alif, .Nun, .Ta],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Sad, .Mim],
    [.Alif, .Waw],
    [.Ta, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ain, .Mim, .Ya],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 40 ∧ verseTotal .Arabic v0_39 = 3060 := ⟨rfl, rfl⟩

/-- 43:41 (Pym 26, 1904). -/
def v0_40 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Nun, .Dhal, .Ha, .Ba, .Nun],
    [.Ba, .Kaf],
    [.Fa, .Alif, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun, .Ta, .Qaf, .Mim, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 26 ∧ verseTotal .Arabic v0_40 = 1904 := ⟨rfl, rfl⟩

/-- 43:42 (Pym 34, 2341). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Nun, .Ra, .Ya, .Nun, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Waw, .Ain, .Dal, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Qaf, .Ta, .Dal, .Ra, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 34 ∧ verseTotal .Arabic v0_41 = 2341 := ⟨rfl, rfl⟩

/-- 43:43 (Pym 36, 2621). -/
def v0_42 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Mim, .Seen, .Kaf],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Nun, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 36 ∧ verseTotal .Arabic v0_42 = 2621 := ⟨rfl, rfl⟩

/-- 43:44 (Pym 26, 1963). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Dhal, .Kaf, .Ra],
    [.Lam, .Kaf],
    [.Waw, .Lam, .Qaf, .Waw, .Mim, .Kaf],
    [.Waw, .Seen, .Waw, .Fa],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 26 ∧ verseTotal .Arabic v0_43 = 1963 := ⟨rfl, rfl⟩

/-- 43:45 (Pym 53, 2020). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Alif, .Lam],
    [.Mim, .Nun],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ha, .Ha],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 53 ∧ verseTotal .Arabic v0_44 = 2020 := ⟨rfl, rfl⟩

/-- 43:46 (Pym 55, 2603). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Ya, .Ha],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 55 ∧ verseTotal .Arabic v0_45 = 2603 := ⟨rfl, rfl⟩

/-- 43:47 (Pym 31, 2403). -/
def v0_46 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ya, .Dad, .Hha, .Kaf, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 31 ∧ verseTotal .Arabic v0_46 = 2403 := ⟨rfl, rfl⟩

/-- 43:48 (Pym 55, 4548). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Nun, .Ra, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Ya],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Mim, .Nun],
    [.Alif, .Kha, .Ta, .Ha, .Alif],
    [.Waw, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 55 ∧ verseTotal .Arabic v0_47 = 4548 := ⟨rfl, rfl⟩

/-- 43:49 (Pym 47, 1752). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha],
    [.Alif, .Lam, .Seen, .Alif, .Hha, .Ra],
    [.Alif, .Dal, .Ain],
    [.Lam, .Nun, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Ain, .Ha, .Dal],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Alif, .Nun, .Nun, .Alif],
    [.Lam, .Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 47 ∧ verseTotal .Arabic v0_48 = 1752 := ⟨rfl, rfl⟩

/-- 43:50 (Pym 30, 2954). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Kaf, .Shin, .Fa, .Nun, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Kaf, .Tha, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 30 ∧ verseTotal .Arabic v0_49 = 2954 := ⟨rfl, rfl⟩

/-- 43:51 (Pym 67, 4952). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Ya, .Seen],
    [.Lam, .Ya],
    [.Mim, .Lam, .Kaf],
    [.Mim, .Sad, .Ra],
    [.Waw, .Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ya],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 67 ∧ verseTotal .Arabic v0_50 = 4952 := ⟨rfl, rfl⟩

/-- 43:52 (Pym 34, 2700). -/
def v0_51 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Nun, .Alif],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ha, .Waw],
    [.Mim, .Ha, .Ya, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kaf, .Alif, .Dal],
    [.Ya, .Ba, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 34 ∧ verseTotal .Arabic v0_51 = 2700 := ⟨rfl, rfl⟩

/-- 43:53 (Pym 46, 2586). -/
def v0_52 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Seen, .Waw, .Ra, .Ha],
    [.Mim, .Nun],
    [.Dhal, .Ha, .Ba],
    [.Alif, .Waw],
    [.Jim, .Alif, .Alif],
    [.Mim, .Ain, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Mim, .Qaf, .Ta, .Ra, .Nun, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 46 ∧ verseTotal .Arabic v0_52 = 2586 := ⟨rfl, rfl⟩

/-- 43:54 (Pym 36, 2166). -/
def v0_53 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Kha, .Fa],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Fa, .Alif, .Tta, .Alif, .Ain, .Waw, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 36 ∧ verseTotal .Arabic v0_53 = 2166 := ⟨rfl, rfl⟩

/-- 43:55 (Pym 36, 2777). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Seen, .Fa, .Waw, .Nun, .Alif],
    [.Alif, .Nun, .Ta, .Qaf, .Mim, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 36 ∧ verseTotal .Arabic v0_54 = 2777 := ⟨rfl, rfl⟩

/-- 43:56 (Pym 24, 1948). -/
def v0_55 : VerseOf .Arabic := [
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Seen, .Lam, .Fa, .Alif],
    [.Waw, .Mim, .Tha, .Lam, .Alif],
    [.Lam, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 24 ∧ verseTotal .Arabic v0_55 = 1948 := ⟨rfl, rfl⟩

/-- 43:57 (Pym 33, 3116). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Dad, .Ra, .Ba],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Mim, .Tha, .Lam, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Mim, .Nun, .Ha],
    [.Ya, .Sad, .Dal, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 33 ∧ verseTotal .Arabic v0_56 = 3116 := ⟨rfl, rfl⟩

/-- 43:58 (Pym 48, 3677). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim],
    [.Ha, .Waw],
    [.Mim, .Alif],
    [.Dad, .Ra, .Ba, .Waw, .Ha],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Jim, .Dal, .Lam, .Alif],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Kha, .Sad, .Mim, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 48 ∧ verseTotal .Arabic v0_57 = 3677 := ⟨rfl, rfl⟩

/-- 43:59 (Pym 42, 1637). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Ain, .Ba, .Dal],
    [.Alif, .Nun, .Ain, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Lam, .Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 42 ∧ verseTotal .Arabic v0_58 = 1637 := ⟨rfl, rfl⟩

/-- 43:60 (Pym 36, 2732). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Lam, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Kha, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 36 ∧ verseTotal .Arabic v0_59 = 2732 := ⟨rfl, rfl⟩

/-- 43:61 (Pym 45, 3828). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Ain, .Lam, .Mim],
    [.Lam, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Mim, .Ta, .Ra, .Nun],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 45 ∧ verseTotal .Arabic v0_60 = 3828 := ⟨rfl, rfl⟩

/-- 43:62 (Pym 29, 980). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Sad, .Dal, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 29 ∧ verseTotal .Arabic v0_61 = 980 := ⟨rfl, rfl⟩

/-- 43:63 (Pym 79, 5811). -/
def v0_62 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Ain, .Ya, .Seen, .Ya],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Dal],
    [.Jim, .Ya, .Ta, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Lam, .Alif, .Ba, .Ya, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun],
    [.Fa, .Ya, .Ha],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 79 ∧ verseTotal .Arabic v0_62 = 5811 := ⟨rfl, rfl⟩

/-- 43:64 (Pym 36, 2432). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Ha],
    [.Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 36 ∧ verseTotal .Arabic v0_63 = 2432 := ⟨rfl, rfl⟩

/-- 43:65 (Pym 47, 4361). -/
def v0_64 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Ta, .Lam, .Fa],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 47 ∧ verseTotal .Arabic v0_64 = 4361 := ⟨rfl, rfl⟩

/-- 43:66 (Pym 40, 4482). -/
def v0_65 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Nun],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 40 ∧ verseTotal .Arabic v0_65 = 4482 := ⟨rfl, rfl⟩

/-- 43:67 (Pym 34, 3992). -/
def v0_66 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif, .Kha, .Lam, .Alif, .Alif],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Ain, .Dal, .Waw],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 34 ∧ verseTotal .Arabic v0_66 = 3992 := ⟨rfl, rfl⟩

/-- 43:68 (Pym 34, 2111). -/
def v0_67 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ta, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 34 ∧ verseTotal .Arabic v0_67 = 2111 := ⟨rfl, rfl⟩

/-- 43:69 (Pym 29, 1668). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 29 ∧ verseTotal .Arabic v0_68 = 1668 := ⟨rfl, rfl⟩

/-- 43:70 (Pym 29, 1972). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim],
    [.Ta, .Hha, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 29 ∧ verseTotal .Arabic v0_69 = 1972 := ⟨rfl, rfl⟩

/-- 43:71 (Pym 69, 5336). -/
def v0_70 : VerseOf .Arabic := [
    [.Ya, .Tta, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Sad, .Hha, .Alif, .Fa],
    [.Mim, .Nun],
    [.Dhal, .Ha, .Ba],
    [.Waw, .Alif, .Kaf, .Waw, .Alif, .Ba],
    [.Waw, .Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Ta, .Shin, .Ta, .Ha, .Ya, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Seen],
    [.Waw, .Ta, .Lam, .Dhal],
    [.Alif, .Lam, .Alif, .Ain, .Ya, .Nun],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 69 ∧ verseTotal .Arabic v0_70 = 5336 := ⟨rfl, rfl⟩

/-- 43:72 (Pym 35, 3294). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Waw, .Ra, .Tha, .Ta, .Mim, .Waw, .Ha, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 35 ∧ verseTotal .Arabic v0_71 = 3294 := ⟨rfl, rfl⟩

/-- 43:73 (Pym 27, 1635). -/
def v0_72 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 27 ∧ verseTotal .Arabic v0_72 = 1635 := ⟨rfl, rfl⟩

/-- 43:74 (Pym 26, 2077). -/
def v0_73 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Fa, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 26 ∧ verseTotal .Arabic v0_73 = 2077 := ⟨rfl, rfl⟩

/-- 43:75 (Pym 22, 1220). -/
def v0_74 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Fa, .Ta, .Ra],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Mim, .Ba, .Lam, .Seen, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 22 ∧ verseTotal .Arabic v0_74 = 1220 := ⟨rfl, rfl⟩

/-- 43:76 (Pym 29, 2404). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 29 ∧ verseTotal .Arabic v0_75 = 2404 := ⟨rfl, rfl⟩

/-- 43:77 (Pym 37, 2352). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Alif, .Lam, .Kaf],
    [.Lam, .Ya, .Qaf, .Dad],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Alif, .Kaf, .Tha, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 37 ∧ verseTotal .Arabic v0_76 = 2352 := ⟨rfl, rfl⟩

/-- 43:78 (Pym 34, 1736). -/
def v0_77 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Kaf, .Mim],
    [.Lam, .Lam, .Hha, .Qaf],
    [.Kaf, .Alif, .Ra, .Ha, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 34 ∧ verseTotal .Arabic v0_77 = 1736 := ⟨rfl, rfl⟩

/-- 43:79 (Pym 22, 1003). -/
def v0_78 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Ba, .Ra, .Mim, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Alif],
    [.Fa, .Alif, .Nun, .Alif],
    [.Mim, .Ba, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 22 ∧ verseTotal .Arabic v0_78 = 1003 := ⟨rfl, rfl⟩

/-- 43:80 (Pym 48, 1862). -/
def v0_79 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Nun, .Alif],
    [.Lam, .Alif],
    [.Nun, .Seen, .Mim, .Ain],
    [.Seen, .Ra, .Ha, .Mim],
    [.Waw, .Nun, .Jim, .Waw, .Alif, .Ha, .Mim],
    [.Ba, .Lam, .Ya],
    [.Waw, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Lam, .Dal, .Ya, .Ha, .Mim],
    [.Ya, .Kaf, .Ta, .Ba, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 48 ∧ verseTotal .Arabic v0_79 = 1862 := ⟨rfl, rfl⟩

/-- 43:81 (Pym 31, 987). -/
def v0_80 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Lam, .Dal],
    [.Fa, .Alif, .Nun, .Alif],
    [.Alif, .Waw, .Lam],
    [.Alif, .Lam, .Ain, .Alif, .Ba, .Dal, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 31 ∧ verseTotal .Arabic v0_80 = 987 := ⟨rfl, rfl⟩

/-- 43:82 (Pym 36, 3050). -/
def v0_81 : VerseOf .Arabic := [
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Ain, .Mim, .Alif],
    [.Ya, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 36 ∧ verseTotal .Arabic v0_81 = 3050 := ⟨rfl, rfl⟩

/-- 43:83 (Pym 42, 4127). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Ra, .Ha, .Mim],
    [.Ya, .Kha, .Waw, .Dad, .Waw, .Alif],
    [.Waw, .Ya, .Lam, .Ain, .Ba, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Lam, .Alif, .Qaf, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 42 ∧ verseTotal .Arabic v0_82 = 4127 := ⟨rfl, rfl⟩

/-- 43:84 (Pym 44, 2488). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Ha],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 44 ∧ verseTotal .Arabic v0_83 = 2488 := ⟨rfl, rfl⟩

/-- 43:85 (Pym 63, 4450). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Waw, .Ain, .Nun, .Dal, .Ha],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 63 ∧ verseTotal .Arabic v0_84 = 4450 := ⟨rfl, rfl⟩

/-- 43:86 (Pym 52, 2539). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Shin, .Fa, .Alif, .Ain, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Shin, .Ha, .Dal],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 52 ∧ verseTotal .Arabic v0_85 = 2539 := ⟨rfl, rfl⟩

/-- 43:87 (Pym 37, 2102). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf, .Ha, .Mim],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ya, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 37 ∧ verseTotal .Arabic v0_86 = 2102 := ⟨rfl, rfl⟩

/-- 43:88 (Pym 27, 797). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam, .Ha],
    [.Ya, .Alif],
    [.Ra, .Ba],
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 27 ∧ verseTotal .Arabic v0_87 = 797 := ⟨rfl, rfl⟩

/-- 43:89 (Pym 26, 1123). -/
def v0_88 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Fa, .Hha],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Lam],
    [.Seen, .Lam, .Alif, .Mim],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 26 ∧ verseTotal .Arabic v0_88 = 1123 := ⟨rfl, rfl⟩
