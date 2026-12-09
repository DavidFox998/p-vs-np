/-!
# The Tapestry — Quran 076, part 1 of 1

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


/-- 76:1 (Pym 59, 3371). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ha, .Lam],
    [.Alif, .Ta, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Hha, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dal, .Ha, .Ra],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Mim, .Dhal, .Kaf, .Waw, .Ra, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 59 ∧ verseTotal .Arabic v0_0 = 3371 := ⟨rfl, rfl⟩

/-- 76:2 (Pym 49, 2825). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Alif, .Mim, .Shin, .Alif, .Jim],
    [.Nun, .Ba, .Ta, .Lam, .Ya, .Ha],
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Seen, .Mim, .Ya, .Ain, .Alif],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 49 ∧ verseTotal .Arabic v0_1 = 2825 := ⟨rfl, rfl⟩

/-- 76:3 (Pym 32, 1179). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Ha, .Dal, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Alif, .Mim, .Alif],
    [.Shin, .Alif, .Kaf, .Ra, .Alif],
    [.Waw, .Alif, .Mim, .Alif],
    [.Kaf, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 32 ∧ verseTotal .Arabic v0_2 = 1179 := ⟨rfl, rfl⟩

/-- 76:4 (Pym 35, 2596). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Seen, .Lam, .Alif, .Seen, .Lam],
    [.Waw, .Alif, .Ghain, .Lam, .Alif, .Lam, .Alif],
    [.Waw, .Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 35 ∧ verseTotal .Arabic v0_3 = 2596 := ⟨rfl, rfl⟩

/-- 76:5 (Pym 35, 1661). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Ba, .Ra, .Alif, .Ra],
    [.Ya, .Shin, .Ra, .Ba, .Waw, .Nun],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Seen],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Zay, .Alif, .Jim, .Ha, .Alif],
    [.Kaf, .Alif, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 35 ∧ verseTotal .Arabic v0_4 = 1661 := ⟨rfl, rfl⟩

/-- 76:6 (Pym 33, 1843). -/
def v0_5 : VerseOf .Arabic := [
    [.Ain, .Ya, .Nun, .Alif],
    [.Ya, .Shin, .Ra, .Ba],
    [.Ba, .Ha, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Fa, .Jim, .Ra, .Waw, .Nun, .Ha, .Alif],
    [.Ta, .Fa, .Jim, .Ya, .Ra, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 33 ∧ verseTotal .Arabic v0_5 = 1843 := ⟨rfl, rfl⟩

/-- 76:7 (Pym 35, 3241). -/
def v0_6 : VerseOf .Arabic := [
    [.Ya, .Waw, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Nun, .Dhal, .Ra],
    [.Waw, .Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Ya, .Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Shin, .Ra, .Ha],
    [.Mim, .Seen, .Ta, .Tta, .Ya, .Ra, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 35 ∧ verseTotal .Arabic v0_6 = 3241 := ⟨rfl, rfl⟩

/-- 76:8 (Pym 37, 1393). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Ya, .Tta, .Ain, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Tta, .Ain, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Hha, .Ba, .Ha],
    [.Mim, .Seen, .Kaf, .Ya, .Nun, .Alif],
    [.Waw, .Ya, .Ta, .Ya, .Mim, .Alif],
    [.Waw, .Alif, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 37 ∧ verseTotal .Arabic v0_7 = 1393 := ⟨rfl, rfl⟩

/-- 76:9 (Pym 40, 1452). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Nun, .Tta, .Ain, .Mim, .Kaf, .Mim],
    [.Lam, .Waw, .Jim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Nun, .Ra, .Ya, .Dal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Jim, .Zay, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Shin, .Kaf, .Waw, .Ra, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 40 ∧ verseTotal .Arabic v0_8 = 1452 := ⟨rfl, rfl⟩

/-- 76:10 (Pym 29, 1882). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Nun, .Kha, .Alif, .Fa],
    [.Mim, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Ain, .Ba, .Waw, .Seen, .Alif],
    [.Qaf, .Mim, .Tta, .Ra, .Ya, .Ra, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 29 ∧ verseTotal .Arabic v0_9 = 1882 := ⟨rfl, rfl⟩

/-- 76:11 (Pym 36, 3345). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Waw, .Qaf, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ra],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Waw, .Lam, .Qaf, .Alif, .Ha, .Mim],
    [.Nun, .Dad, .Ra, .Ha],
    [.Waw, .Seen, .Ra, .Waw, .Ra, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 36 ∧ verseTotal .Arabic v0_10 = 3345 := ⟨rfl, rfl⟩

/-- 76:12 (Pym 23, 887). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Jim, .Zay, .Alif, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Jim, .Nun, .Ha],
    [.Waw, .Hha, .Ra, .Ya, .Ra, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 23 ∧ verseTotal .Arabic v0_11 = 887 := ⟨rfl, rfl⟩

/-- 76:13 (Pym 44, 2293). -/
def v0_12 : VerseOf .Arabic := [
    [.Mim, .Ta, .Kaf, .Ya, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Alif, .Ya, .Kaf],
    [.Lam, .Alif],
    [.Ya, .Ra, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Shin, .Mim, .Seen, .Alif],
    [.Waw, .Lam, .Alif],
    [.Zay, .Mim, .Ha, .Ra, .Ya, .Ra, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 44 ∧ verseTotal .Arabic v0_12 = 2293 := ⟨rfl, rfl⟩

/-- 76:14 (Pym 34, 3736). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Dal, .Alif, .Nun, .Ya, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Zah, .Lam, .Alif, .Lam, .Ha, .Alif],
    [.Waw, .Dhal, .Lam, .Lam, .Ta],
    [.Qaf, .Tta, .Waw, .Fa, .Ha, .Alif],
    [.Ta, .Dhal, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 34 ∧ verseTotal .Arabic v0_13 = 3736 := ⟨rfl, rfl⟩

/-- 76:15 (Pym 37, 2329). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Ya, .Tta, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Nun, .Ya, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Ha],
    [.Waw, .Alif, .Kaf, .Waw, .Alif, .Ba],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Qaf, .Waw, .Alif, .Ra, .Ya, .Ra, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 37 ∧ verseTotal .Arabic v0_14 = 2329 := ⟨rfl, rfl⟩

/-- 76:16 (Pym 23, 2523). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Waw, .Alif, .Ra, .Ya, .Ra],
    [.Mim, .Nun],
    [.Fa, .Dad, .Ha],
    [.Qaf, .Dal, .Ra, .Waw, .Ha, .Alif],
    [.Ta, .Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 23 ∧ verseTotal .Arabic v0_15 = 2523 := ⟨rfl, rfl⟩

/-- 76:17 (Pym 30, 641). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Qaf, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kaf, .Alif, .Seen, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Zay, .Alif, .Jim, .Ha, .Alif],
    [.Zay, .Nun, .Jim, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 30 ∧ verseTotal .Arabic v0_16 = 641 := ⟨rfl, rfl⟩

/-- 76:18 (Pym 19, 930). -/
def v0_17 : VerseOf .Arabic := [
    [.Ain, .Ya, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ta, .Seen, .Mim, .Ya],
    [.Seen, .Lam, .Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 19 ∧ verseTotal .Arabic v0_17 = 930 := ⟨rfl, rfl⟩

/-- 76:19 (Pym 47, 3830). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Ya, .Tta, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Dal, .Alif, .Nun],
    [.Mim, .Kha, .Lam, .Dal, .Waw, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Ya, .Ta, .Ha, .Mim],
    [.Hha, .Seen, .Ba, .Ta, .Ha, .Mim],
    [.Lam, .Waw, .Lam, .Waw, .Alif],
    [.Mim, .Nun, .Tha, .Waw, .Ra, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 47 ∧ verseTotal .Arabic v0_18 = 3830 := ⟨rfl, rfl⟩

/-- 76:20 (Pym 29, 2971). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Ya, .Ta],
    [.Tha, .Mim],
    [.Ra, .Alif, .Ya, .Ta],
    [.Nun, .Ain, .Ya, .Mim, .Alif],
    [.Waw, .Mim, .Lam, .Kaf, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 29 ∧ verseTotal .Arabic v0_19 = 2971 := ⟨rfl, rfl⟩

/-- 76:21 (Pym 59, 5690). -/
def v0_20 : VerseOf .Arabic := [
    [.Ain, .Alif, .Lam, .Ya, .Ha, .Mim],
    [.Tha, .Ya, .Alif, .Ba],
    [.Seen, .Nun, .Dal, .Seen],
    [.Kha, .Dad, .Ra],
    [.Waw, .Alif, .Seen, .Ta, .Ba, .Ra, .Qaf],
    [.Waw, .Hha, .Lam, .Waw, .Alif],
    [.Alif, .Seen, .Alif, .Waw, .Ra],
    [.Mim, .Nun],
    [.Fa, .Dad, .Ha],
    [.Waw, .Seen, .Qaf, .Alif, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Shin, .Ra, .Alif, .Ba, .Alif],
    [.Tta, .Ha, .Waw, .Ra, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 59 ∧ verseTotal .Arabic v0_20 = 5690 := ⟨rfl, rfl⟩

/-- 76:22 (Pym 30, 1774). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Jim, .Zay, .Alif, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Seen, .Ain, .Ya, .Kaf, .Mim],
    [.Mim, .Shin, .Kaf, .Waw, .Ra, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 30 ∧ verseTotal .Arabic v0_21 = 1774 := ⟨rfl, rfl⟩

/-- 76:23 (Pym 27, 1308). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ta, .Nun, .Zay, .Ya, .Lam, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 27 ∧ verseTotal .Arabic v0_22 = 1308 := ⟨rfl, rfl⟩

/-- 76:24 (Pym 33, 2200). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Lam, .Hha, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ain],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Tha, .Mim, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 33 ∧ verseTotal .Arabic v0_23 = 2200 := ⟨rfl, rfl⟩

/-- 76:25 (Pym 21, 1615). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Alif, .Seen, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Kaf, .Ra, .Ha],
    [.Waw, .Alif, .Sad, .Ya, .Lam, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 21 ∧ verseTotal .Arabic v0_24 = 1615 := ⟨rfl, rfl⟩

/-- 76:26 (Pym 29, 588). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Alif, .Seen, .Jim, .Dal],
    [.Lam, .Ha],
    [.Waw, .Seen, .Ba, .Hha, .Ha],
    [.Lam, .Ya, .Lam, .Alif],
    [.Tta, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 29 ∧ verseTotal .Arabic v0_25 = 588 := ⟨rfl, rfl⟩

/-- 76:27 (Pym 40, 2233). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Ya, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Jim, .Lam, .Ha],
    [.Waw, .Ya, .Dhal, .Ra, .Waw, .Nun],
    [.Waw, .Ra, .Alif, .Alif, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Alif],
    [.Tha, .Qaf, .Ya, .Lam, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 40 ∧ verseTotal .Arabic v0_26 = 2233 := ⟨rfl, rfl⟩

/-- 76:28 (Pym 47, 3825). -/
def v0_27 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Shin, .Dal, .Dal, .Nun, .Alif],
    [.Alif, .Seen, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Shin, .Ya, .Nun, .Alif],
    [.Ba, .Dal, .Lam, .Nun, .Alif],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Ha, .Mim],
    [.Ta, .Ba, .Dal, .Ya, .Lam, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 47 ∧ verseTotal .Arabic v0_27 = 3825 := ⟨rfl, rfl⟩

/-- 76:29 (Pym 31, 4610). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Ta, .Dhal, .Kaf, .Ra, .Ha],
    [.Fa, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 31 ∧ verseTotal .Arabic v0_28 = 4610 := ⟨rfl, rfl⟩

/-- 76:30 (Pym 41, 1684). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Shin, .Alif, .Alif, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 41 ∧ verseTotal .Arabic v0_29 = 1684 := ⟨rfl, rfl⟩

/-- 76:31 (Pym 42, 3863). -/
def v0_30 : VerseOf .Arabic := [
    [.Ya, .Dal, .Kha, .Lam],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Alif, .Ain, .Dal],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 42 ∧ verseTotal .Arabic v0_30 = 3863 := ⟨rfl, rfl⟩
