/-!
# The Tapestry — Quran 015, part 1 of 1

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


/-- 15:1 (Pym 44, 2792). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Ra],
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 44 ∧ verseTotal .Arabic v0_0 = 2792 := ⟨rfl, rfl⟩

/-- 15:2 (Pym 30, 1705). -/
def v0_1 : VerseOf .Arabic := [
    [.Ra, .Ba, .Mim, .Alif],
    [.Ya, .Waw, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 30 ∧ verseTotal .Arabic v0_1 = 1705 := ⟨rfl, rfl⟩

/-- 15:3 (Pym 39, 2576). -/
def v0_2 : VerseOf .Arabic := [
    [.Dhal, .Ra, .Ha, .Mim],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Ya, .Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Waw, .Ya, .Lam, .Ha, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Lam],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 39 ∧ verseTotal .Arabic v0_2 = 2576 := ⟨rfl, rfl⟩

/-- 15:4 (Pym 31, 1242). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Waw, .Lam, .Ha, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 31 ∧ verseTotal .Arabic v0_3 = 1242 := ⟨rfl, rfl⟩

/-- 15:5 (Pym 27, 2153). -/
def v0_4 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ta, .Seen, .Ba, .Qaf],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ha],
    [.Alif, .Jim, .Lam, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Alif, .Kha, .Ra, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 27 ∧ verseTotal .Arabic v0_4 = 2153 := ⟨rfl, rfl⟩

/-- 15:6 (Pym 37, 2316). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 37 ∧ verseTotal .Arabic v0_5 = 2316 := ⟨rfl, rfl⟩

/-- 15:7 (Pym 34, 1975). -/
def v0_6 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Mim, .Alif],
    [.Ta, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 34 ∧ verseTotal .Arabic v0_6 = 1975 := ⟨rfl, rfl⟩

/-- 15:8 (Pym 39, 2565). -/
def v0_7 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Nun, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Nun, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 39 ∧ verseTotal .Arabic v0_7 = 2565 := ⟨rfl, rfl⟩

/-- 15:9 (Pym 29, 2417). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Ha],
    [.Lam, .Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 29 ∧ verseTotal .Arabic v0_8 = 2417 := ⟨rfl, rfl⟩

/-- 15:10 (Pym 28, 1322). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Shin, .Ya, .Ain],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 28 ∧ verseTotal .Arabic v0_9 = 1322 := ⟨rfl, rfl⟩

/-- 15:11 (Pym 33, 1564). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 33 ∧ verseTotal .Arabic v0_10 = 1564 := ⟨rfl, rfl⟩

/-- 15:12 (Pym 23, 1537). -/
def v0_11 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Seen, .Lam, .Kaf, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 23 ∧ verseTotal .Arabic v0_11 = 1537 := ⟨rfl, rfl⟩

/-- 15:13 (Pym 26, 1583). -/
def v0_12 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Seen, .Nun, .Ha],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 26 ∧ verseTotal .Arabic v0_12 = 1583 := ⟨rfl, rfl⟩

/-- 15:14 (Pym 39, 2416). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Fa, .Ta, .Hha, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Ba, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Zah, .Lam, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Ain, .Ra, .Jim, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 39 ∧ verseTotal .Arabic v0_13 = 2416 := ⟨rfl, rfl⟩

/-- 15:15 (Pym 36, 1941). -/
def v0_14 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Seen, .Kaf, .Ra, .Ta],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Nun, .Alif],
    [.Ba, .Lam],
    [.Nun, .Hha, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Seen, .Hha, .Waw, .Ra, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 36 ∧ verseTotal .Arabic v0_14 = 1941 := ⟨rfl, rfl⟩

/-- 15:16 (Pym 37, 2080). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Ra, .Waw, .Jim, .Alif],
    [.Waw, .Zay, .Ya, .Nun, .Alif, .Ha, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 37 ∧ verseTotal .Arabic v0_15 = 2080 := ⟨rfl, rfl⟩

/-- 15:17 (Pym 21, 1814). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Hha, .Fa, .Zah, .Nun, .Alif, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ra, .Jim, .Ya, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 21 ∧ verseTotal .Arabic v0_16 = 1814 := ⟨rfl, rfl⟩

/-- 15:18 (Pym 29, 2052). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Ra, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Ha],
    [.Shin, .Ha, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 29 ∧ verseTotal .Arabic v0_17 = 2052 := ⟨rfl, rfl⟩

/-- 15:19 (Pym 52, 2880). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Dal, .Dal, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Qaf, .Ya, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Waw, .Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Mim, .Waw, .Zay, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 52 ∧ verseTotal .Arabic v0_18 = 2880 := ⟨rfl, rfl⟩

/-- 15:20 (Pym 34, 1798). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Ain, .Alif, .Ya, .Shin],
    [.Waw, .Mim, .Nun],
    [.Lam, .Seen, .Ta, .Mim],
    [.Lam, .Ha],
    [.Ba, .Ra, .Alif, .Zay, .Qaf, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 34 ∧ verseTotal .Arabic v0_19 = 1798 := ⟨rfl, rfl⟩

/-- 15:21 (Pym 42, 2051). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Kha, .Zay, .Alif, .Ya, .Nun, .Ha],
    [.Waw, .Mim, .Alif],
    [.Nun, .Nun, .Zay, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Qaf, .Dal, .Ra],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 42 ∧ verseTotal .Arabic v0_20 = 2051 := ⟨rfl, rfl⟩

/-- 15:22 (Pym 63, 2893). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Lam, .Waw, .Alif, .Qaf, .Hha],
    [.Fa, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Seen, .Qaf, .Ya, .Nun, .Alif, .Kaf, .Mim, .Waw, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Lam, .Ha],
    [.Ba, .Kha, .Alif, .Zay, .Nun, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 63 ∧ verseTotal .Arabic v0_21 = 2893 := ⟨rfl, rfl⟩

/-- 15:23 (Pym 29, 1688). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Nun, .Hha, .Nun],
    [.Nun, .Hha, .Ya, .Ya],
    [.Waw, .Nun, .Mim, .Ya, .Ta],
    [.Waw, .Nun, .Hha, .Nun],
    [.Alif, .Lam, .Waw, .Alif, .Ra, .Tha, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 29 ∧ verseTotal .Arabic v0_22 = 1688 := ⟨rfl, rfl⟩

/-- 15:24 (Pym 42, 2939). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Qaf, .Dal, .Mim, .Ya, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 42 ∧ verseTotal .Arabic v0_23 = 2939 := ⟨rfl, rfl⟩

/-- 15:25 (Pym 25, 1137). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Ya, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Hha, .Kaf, .Ya, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 25 ∧ verseTotal .Arabic v0_24 = 1137 := ⟨rfl, rfl⟩

/-- 15:26 (Pym 33, 1790). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Sad, .Lam, .Sad, .Alif, .Lam],
    [.Mim, .Nun],
    [.Hha, .Mim, .Alif],
    [.Mim, .Seen, .Nun, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 33 ∧ verseTotal .Arabic v0_25 = 1790 := ⟨rfl, rfl⟩

/-- 15:27 (Pym 28, 1617). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Jim, .Alif, .Nun],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Mim, .Nun],
    [.Nun, .Alif, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Waw, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 28 ∧ verseTotal .Arabic v0_26 = 1617 := ⟨rfl, rfl⟩

/-- 15:28 (Pym 45, 3197). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun, .Ya],
    [.Kha, .Alif, .Lam, .Qaf],
    [.Ba, .Shin, .Ra, .Alif],
    [.Mim, .Nun],
    [.Sad, .Lam, .Sad, .Alif, .Lam],
    [.Mim, .Nun],
    [.Hha, .Mim, .Alif],
    [.Mim, .Seen, .Nun, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 45 ∧ verseTotal .Arabic v0_27 = 3197 := ⟨rfl, rfl⟩

/-- 15:29 (Pym 36, 3228). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Seen, .Waw, .Ya, .Ta, .Ha],
    [.Waw, .Nun, .Fa, .Kha, .Ta],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Waw, .Hha, .Ya],
    [.Fa, .Qaf, .Ain, .Waw, .Alif],
    [.Lam, .Ha],
    [.Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 36 ∧ verseTotal .Arabic v0_28 = 3228 := ⟨rfl, rfl⟩

/-- 15:30 (Pym 22, 549). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Kaf, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 22 ∧ verseTotal .Arabic v0_29 = 549 := ⟨rfl, rfl⟩

/-- 15:31 (Pym 27, 554). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Alif, .Ba, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Mim, .Ain],
    [.Alif, .Lam, .Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 27 ∧ verseTotal .Arabic v0_30 = 554 := ⟨rfl, rfl⟩

/-- 15:32 (Pym 31, 1113). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Mim, .Alif],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Ain],
    [.Alif, .Lam, .Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 31 ∧ verseTotal .Arabic v0_31 = 1113 := ⟨rfl, rfl⟩

/-- 15:33 (Pym 39, 2713). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Mim],
    [.Alif, .Kaf, .Nun],
    [.Lam, .Alif, .Seen, .Jim, .Dal],
    [.Lam, .Ba, .Shin, .Ra],
    [.Kha, .Lam, .Qaf, .Ta, .Ha],
    [.Mim, .Nun],
    [.Sad, .Lam, .Sad, .Alif, .Lam],
    [.Mim, .Nun],
    [.Hha, .Mim, .Alif],
    [.Mim, .Seen, .Nun, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 39 ∧ verseTotal .Arabic v0_32 = 2713 := ⟨rfl, rfl⟩

/-- 15:34 (Pym 20, 1515). -/
def v0_33 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Ra, .Jim, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 20 ∧ verseTotal .Arabic v0_33 = 1515 := ⟨rfl, rfl⟩

/-- 15:35 (Pym 24, 565). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 24 ∧ verseTotal .Arabic v0_34 = 565 := ⟨rfl, rfl⟩

/-- 15:36 (Pym 24, 2359). -/
def v0_35 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Nun, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 24 ∧ verseTotal .Arabic v0_35 = 2359 := ⟨rfl, rfl⟩

/-- 15:37 (Pym 17, 1653). -/
def v0_36 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 17 ∧ verseTotal .Arabic v0_36 = 1653 := ⟨rfl, rfl⟩

/-- 15:38 (Pym 18, 851). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Waw, .Qaf, .Ta],
    [.Alif, .Lam, .Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 18 ∧ verseTotal .Arabic v0_37 = 851 := ⟨rfl, rfl⟩

/-- 15:39 (Pym 46, 4520). -/
def v0_38 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ghain, .Waw, .Ya, .Ta, .Nun, .Ya],
    [.Lam, .Alif, .Zay, .Ya, .Nun, .Nun],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif, .Ghain, .Waw, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 46 ∧ verseTotal .Arabic v0_38 = 4520 := ⟨rfl, rfl⟩

/-- 15:40 (Pym 20, 1115). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Kaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 20 ∧ verseTotal .Arabic v0_39 = 1115 := ⟨rfl, rfl⟩

/-- 15:41 (Pym 19, 1897). -/
def v0_40 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta],
    [.Ain, .Lam, .Ya],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 19 ∧ verseTotal .Arabic v0_40 = 1897 := ⟨rfl, rfl⟩

/-- 15:42 (Pym 41, 2396). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Waw, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 41 ∧ verseTotal .Arabic v0_41 = 2396 := ⟨rfl, rfl⟩

/-- 15:43 (Pym 20, 524). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Lam, .Mim, .Waw, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 20 ∧ verseTotal .Arabic v0_42 = 524 := ⟨rfl, rfl⟩

/-- 15:44 (Pym 30, 662). -/
def v0_43 : VerseOf .Arabic := [
    [.Lam, .Ha, .Alif],
    [.Seen, .Ba, .Ain, .Ha],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Lam, .Kaf, .Lam],
    [.Ba, .Alif, .Ba],
    [.Mim, .Nun, .Ha, .Mim],
    [.Jim, .Zay, .Alif],
    [.Mim, .Qaf, .Seen, .Waw, .Mim]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 30 ∧ verseTotal .Arabic v0_43 = 662 := ⟨rfl, rfl⟩

/-- 15:45 (Pym 20, 1368). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 20 ∧ verseTotal .Arabic v0_44 = 1368 := ⟨rfl, rfl⟩

/-- 15:46 (Pym 17, 931). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Ha, .Alif],
    [.Ba, .Seen, .Lam, .Alif, .Mim],
    [.Alif, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 17 ∧ verseTotal .Arabic v0_45 = 931 := ⟨rfl, rfl⟩

/-- 15:47 (Pym 40, 3642). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Nun, .Zay, .Ain, .Nun, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ghain, .Lam],
    [.Alif, .Kha, .Waw, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Seen, .Ra, .Ra],
    [.Mim, .Ta, .Qaf, .Alif, .Ba, .Lam, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 40 ∧ verseTotal .Arabic v0_46 = 3642 := ⟨rfl, rfl⟩

/-- 15:48 (Pym 30, 1517). -/
def v0_47 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Mim, .Seen, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Nun, .Sad, .Ba],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ba, .Mim, .Kha, .Ra, .Jim, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 30 ∧ verseTotal .Arabic v0_47 = 1517 := ⟨rfl, rfl⟩

/-- 15:49 (Pym 26, 1868). -/
def v0_48 : VerseOf .Arabic := [
    [.Nun, .Ba, .Ya],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 26 ∧ verseTotal .Arabic v0_48 = 1868 := ⟨rfl, rfl⟩

/-- 15:50 (Pym 22, 1767). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 22 ∧ verseTotal .Arabic v0_49 = 1767 := ⟨rfl, rfl⟩

/-- 15:51 (Pym 18, 1382). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ain, .Nun],
    [.Dad, .Ya, .Fa],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 18 ∧ verseTotal .Arabic v0_50 = 1382 := ⟨rfl, rfl⟩

/-- 15:52 (Pym 37, 2235). -/
def v0_51 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Lam, .Alif, .Mim, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 37 ∧ verseTotal .Arabic v0_51 = 2235 := ⟨rfl, rfl⟩

/-- 15:53 (Pym 28, 2455). -/
def v0_52 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Waw, .Jim, .Lam],
    [.Alif, .Nun, .Alif],
    [.Nun, .Ba, .Shin, .Ra, .Kaf],
    [.Ba, .Ghain, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 28 ∧ verseTotal .Arabic v0_52 = 2455 := ⟨rfl, rfl⟩

/-- 15:54 (Pym 35, 2794). -/
def v0_53 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Shin, .Ra, .Ta, .Mim, .Waw, .Nun, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Mim, .Seen, .Nun, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ra],
    [.Fa, .Ba, .Mim],
    [.Ta, .Ba, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 35 ∧ verseTotal .Arabic v0_53 = 2794 := ⟨rfl, rfl⟩

/-- 15:55 (Pym 32, 1774). -/
def v0_54 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Shin, .Ra, .Nun, .Alif, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Alif, .Nun, .Tta, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 32 ∧ verseTotal .Arabic v0_54 = 1774 := ⟨rfl, rfl⟩

/-- 15:56 (Pym 29, 1896). -/
def v0_55 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ya, .Qaf, .Nun, .Tta],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ha],
    [.Ra, .Ba, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 29 ∧ verseTotal .Arabic v0_55 = 1896 := ⟨rfl, rfl⟩

/-- 15:57 (Pym 23, 1357). -/
def v0_56 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Mim, .Alif],
    [.Kha, .Tta, .Ba, .Kaf, .Mim],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 23 ∧ verseTotal .Arabic v0_56 = 1357 := ⟨rfl, rfl⟩

/-- 15:58 (Pym 26, 1062). -/
def v0_57 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 26 ∧ verseTotal .Arabic v0_57 = 1062 := ⟨rfl, rfl⟩

/-- 15:59 (Pym 24, 508). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam],
    [.Lam, .Waw, .Tta],
    [.Alif, .Nun, .Alif],
    [.Lam, .Mim, .Nun, .Jim, .Waw, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 24 ∧ verseTotal .Arabic v0_58 = 508 := ⟨rfl, rfl⟩

/-- 15:60 (Pym 29, 2505). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ha],
    [.Qaf, .Dal, .Ra, .Nun, .Alif],
    [.Alif, .Nun, .Ha, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 29 ∧ verseTotal .Arabic v0_59 = 2505 := ⟨rfl, rfl⟩

/-- 15:61 (Pym 20, 649). -/
def v0_60 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam],
    [.Lam, .Waw, .Tta],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 20 ∧ verseTotal .Arabic v0_60 = 649 := ⟨rfl, rfl⟩

/-- 15:62 (Pym 16, 754). -/
def v0_61 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Nun, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 16 ∧ verseTotal .Arabic v0_61 = 754 := ⟨rfl, rfl⟩

/-- 15:63 (Pym 29, 1176). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam],
    [.Jim, .Ya, .Nun, .Alif, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Mim, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 29 ∧ verseTotal .Arabic v0_62 = 1176 := ⟨rfl, rfl⟩

/-- 15:64 (Pym 23, 968). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Sad, .Alif, .Dal, .Qaf, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 23 ∧ verseTotal .Arabic v0_63 = 968 := ⟨rfl, rfl⟩

/-- 15:65 (Pym 62, 4697). -/
def v0_64 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ra],
    [.Ba, .Alif, .Ha, .Lam, .Kaf],
    [.Ba, .Qaf, .Tta, .Ain],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Alif, .Dal, .Ba, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Lam, .Ta, .Fa, .Ta],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Hha, .Dal],
    [.Waw, .Alif, .Mim, .Dad, .Waw, .Alif],
    [.Hha, .Ya, .Tha],
    [.Ta, .Waw, .Mim, .Ra, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 62 ∧ verseTotal .Arabic v0_64 = 4697 := ⟨rfl, rfl⟩

/-- 15:66 (Pym 40, 2761). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dad, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Alif, .Nun],
    [.Dal, .Alif, .Ba, .Ra],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Mim, .Qaf, .Tta, .Waw, .Ain],
    [.Mim, .Sad, .Ba, .Hha, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 40 ∧ verseTotal .Arabic v0_65 = 2761 := ⟨rfl, rfl⟩

/-- 15:67 (Pym 22, 1215). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Ya, .Seen, .Ta, .Ba, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 22 ∧ verseTotal .Arabic v0_66 = 1215 := ⟨rfl, rfl⟩

/-- 15:68 (Pym 23, 2580). -/
def v0_67 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Dad, .Ya, .Fa, .Ya],
    [.Fa, .Lam, .Alif],
    [.Ta, .Fa, .Dad, .Hha, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 23 ∧ verseTotal .Arabic v0_67 = 2580 := ⟨rfl, rfl⟩

/-- 15:69 (Pym 18, 1680). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Zay, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 18 ∧ verseTotal .Arabic v0_68 = 1680 := ⟨rfl, rfl⟩

/-- 15:70 (Pym 23, 692). -/
def v0_69 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Mim],
    [.Nun, .Nun, .Ha, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 23 ∧ verseTotal .Arabic v0_69 = 692 := ⟨rfl, rfl⟩

/-- 15:71 (Pym 25, 1439). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Ba, .Nun, .Alif, .Ta, .Ya],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Alif, .Ain, .Lam, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 25 ∧ verseTotal .Arabic v0_70 = 1439 := ⟨rfl, rfl⟩

/-- 15:72 (Pym 24, 1482). -/
def v0_71 : VerseOf .Arabic := [
    [.Lam, .Ain, .Mim, .Ra, .Kaf],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Fa, .Ya],
    [.Seen, .Kaf, .Ra, .Ta, .Ha, .Mim],
    [.Ya, .Ain, .Mim, .Ha, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 24 ∧ verseTotal .Arabic v0_71 = 1482 := ⟨rfl, rfl⟩

/-- 15:73 (Pym 19, 2670). -/
def v0_72 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Sad, .Ya, .Hha, .Ha],
    [.Mim, .Shin, .Ra, .Qaf, .Ya, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 19 ∧ verseTotal .Arabic v0_72 = 2670 := ⟨rfl, rfl⟩

/-- 15:74 (Pym 41, 1400). -/
def v0_73 : VerseOf .Arabic := [
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ain, .Alif, .Lam, .Ya, .Ha, .Alif],
    [.Seen, .Alif, .Fa, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Mim, .Tta, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Jim, .Alif, .Ra, .Ha],
    [.Mim, .Nun],
    [.Seen, .Jim, .Ya, .Lam]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 41 ∧ verseTotal .Arabic v0_73 = 1400 := ⟨rfl, rfl⟩

/-- 15:75 (Pym 21, 1999). -/
def v0_74 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Lam, .Mim, .Ta, .Waw, .Seen, .Mim, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 21 ∧ verseTotal .Arabic v0_74 = 1999 := ⟨rfl, rfl⟩

/-- 15:76 (Pym 15, 387). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha, .Alif],
    [.Lam, .Ba, .Seen, .Ba, .Ya, .Lam],
    [.Mim, .Qaf, .Ya, .Mim]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 15 ∧ verseTotal .Arabic v0_75 = 387 := ⟨rfl, rfl⟩

/-- 15:77 (Pym 19, 1193). -/
def v0_76 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 19 ∧ verseTotal .Arabic v0_76 = 1193 := ⟨rfl, rfl⟩

/-- 15:78 (Pym 24, 1358). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 24 ∧ verseTotal .Arabic v0_77 = 1358 := ⟨rfl, rfl⟩

/-- 15:79 (Pym 28, 1176). -/
def v0_78 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ta, .Qaf, .Mim, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ha, .Mim, .Alif],
    [.Lam, .Ba, .Alif, .Mim, .Alif, .Mim],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 28 ∧ verseTotal .Arabic v0_78 = 1176 := ⟨rfl, rfl⟩

/-- 15:80 (Pym 25, 1627). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Jim, .Ra],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 25 ∧ verseTotal .Arabic v0_79 = 1627 := ⟨rfl, rfl⟩

/-- 15:81 (Pym 30, 2430). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Ain, .Ra, .Dad, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 30 ∧ verseTotal .Arabic v0_80 = 2430 := ⟨rfl, rfl⟩

/-- 15:82 (Pym 30, 1335). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Nun, .Hha, .Ta, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Alif, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 30 ∧ verseTotal .Arabic v0_81 = 1335 := ⟨rfl, rfl⟩

/-- 15:83 (Pym 19, 2170). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Sad, .Ya, .Hha, .Ha],
    [.Mim, .Sad, .Ba, .Hha, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 19 ∧ verseTotal .Arabic v0_82 = 2170 := ⟨rfl, rfl⟩

/-- 15:84 (Pym 24, 1614). -/
def v0_83 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 24 ∧ verseTotal .Arabic v0_83 = 1614 := ⟨rfl, rfl⟩

/-- 15:85 (Pym 69, 3985). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Lam, .Alif, .Ta, .Ya, .Ha],
    [.Fa, .Alif, .Sad, .Fa, .Hha],
    [.Alif, .Lam, .Sad, .Fa, .Hha],
    [.Alif, .Lam, .Jim, .Mim, .Ya, .Lam]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 69 ∧ verseTotal .Arabic v0_84 = 3985 := ⟨rfl, rfl⟩

/-- 15:86 (Pym 19, 1227). -/
def v0_85 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Kha, .Lam, .Alif, .Qaf],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 19 ∧ verseTotal .Arabic v0_85 = 1227 := ⟨rfl, rfl⟩

/-- 15:87 (Pym 36, 2916). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Kaf],
    [.Seen, .Ba, .Ain, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Tha, .Alif, .Nun, .Ya],
    [.Waw, .Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 36 ∧ verseTotal .Arabic v0_86 = 2916 := ⟨rfl, rfl⟩

/-- 15:88 (Pym 63, 3971). -/
def v0_87 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Mim, .Dal, .Nun],
    [.Ain, .Ya, .Nun, .Ya, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Mim, .Ta, .Ain, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Kha, .Fa, .Dad],
    [.Jim, .Nun, .Alif, .Hha, .Kaf],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 63 ∧ verseTotal .Arabic v0_87 = 3971 := ⟨rfl, rfl⟩

/-- 15:89 (Pym 21, 1373). -/
def v0_88 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Nun, .Dhal, .Ya, .Ra],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 21 ∧ verseTotal .Arabic v0_88 = 1373 := ⟨rfl, rfl⟩

/-- 15:90 (Pym 21, 1041). -/
def v0_89 : VerseOf .Arabic := [
    [.Kaf, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Qaf, .Ta, .Seen, .Mim, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 21 ∧ verseTotal .Arabic v0_89 = 1041 := ⟨rfl, rfl⟩

/-- 15:91 (Pym 20, 2213). -/
def v0_90 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Jim, .Ain, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ain, .Dad, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 20 ∧ verseTotal .Arabic v0_90 = 2213 := ⟨rfl, rfl⟩

/-- 15:92 (Pym 19, 748). -/
def v0_91 : VerseOf .Arabic := [
    [.Fa, .Waw, .Ra, .Ba, .Kaf],
    [.Lam, .Nun, .Seen, .Alif, .Lam, .Nun, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 19 ∧ verseTotal .Arabic v0_91 = 748 := ⟨rfl, rfl⟩

/-- 15:93 (Pym 14, 395). -/
def v0_92 : VerseOf .Arabic := [
    [.Ain, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 14 ∧ verseTotal .Arabic v0_92 = 395 := ⟨rfl, rfl⟩

/-- 15:94 (Pym 27, 2782). -/
def v0_93 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Dal, .Ain],
    [.Ba, .Mim, .Alif],
    [.Ta, .Waw, .Mim, .Ra],
    [.Waw, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 27 ∧ verseTotal .Arabic v0_93 = 2782 := ⟨rfl, rfl⟩

/-- 15:95 (Pym 19, 846). -/
def v0_94 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Fa, .Ya, .Nun, .Alif, .Kaf],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Ha, .Zay, .Ya, .Ya, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 19 ∧ verseTotal .Arabic v0_94 = 846 := ⟨rfl, rfl⟩

/-- 15:96 (Pym 34, 2406). -/
def v0_95 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Jim, .Ain, .Lam, .Waw, .Nun],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 34 ∧ verseTotal .Arabic v0_95 = 2406 := ⟨rfl, rfl⟩

/-- 15:97 (Pym 28, 1880). -/
def v0_96 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Nun, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Kaf],
    [.Ya, .Dad, .Ya, .Qaf],
    [.Sad, .Dal, .Ra, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 28 ∧ verseTotal .Arabic v0_96 = 1880 := ⟨rfl, rfl⟩

/-- 15:98 (Pym 24, 751). -/
def v0_97 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ba, .Hha],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 24 ∧ verseTotal .Arabic v0_97 = 751 := ⟨rfl, rfl⟩

/-- 15:99 (Pym 22, 1365). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Ba, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Hha, .Ta, .Ya],
    [.Ya, .Alif, .Ta, .Ya, .Kaf],
    [.Alif, .Lam, .Ya, .Qaf, .Ya, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 22 ∧ verseTotal .Arabic v0_98 = 1365 := ⟨rfl, rfl⟩
