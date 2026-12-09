/-!
# The Tapestry — Quran 088, part 1 of 1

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


/-- 88:1 (Pym 36, 3112). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ha, .Lam],
    [.Alif, .Ta, .Alif, .Kaf],
    [.Hha, .Dal, .Ya, .Tha],
    [.Alif, .Lam, .Ghain, .Alif, .Shin, .Ya, .Ha]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 36 ∧ verseTotal .Arabic v0_0 = 3112 := ⟨rfl, rfl⟩

/-- 88:2 (Pym 14, 1762). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Jim, .Waw, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Kha, .Alif, .Shin, .Ain, .Ha]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 14 ∧ verseTotal .Arabic v0_1 = 1762 := ⟨rfl, rfl⟩

/-- 88:3 (Pym 10, 294). -/
def v0_2 : VerseOf .Arabic := [
    [.Ain, .Alif, .Mim, .Lam, .Ha],
    [.Nun, .Alif, .Sad, .Ba, .Ha]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 10 ∧ verseTotal .Arabic v0_2 = 294 := ⟨rfl, rfl⟩

/-- 88:4 (Pym 13, 846). -/
def v0_3 : VerseOf .Arabic := [
    [.Ta, .Sad, .Lam, .Ya],
    [.Nun, .Alif, .Ra, .Alif],
    [.Hha, .Alif, .Mim, .Ya, .Ha]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 13 ∧ verseTotal .Arabic v0_3 = 846 := ⟨rfl, rfl⟩

/-- 88:5 (Pym 13, 856). -/
def v0_4 : VerseOf .Arabic := [
    [.Ta, .Seen, .Qaf, .Ya],
    [.Mim, .Nun],
    [.Ain, .Ya, .Nun],
    [.Alif, .Nun, .Ya, .Ha]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 13 ∧ verseTotal .Arabic v0_4 = 856 := ⟨rfl, rfl⟩

/-- 88:6 (Pym 19, 1497). -/
def v0_5 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha, .Mim],
    [.Tta, .Ain, .Alif, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Dad, .Ra, .Ya, .Ain]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 19 ∧ verseTotal .Arabic v0_5 = 1497 := ⟨rfl, rfl⟩

/-- 88:7 (Pym 18, 1467). -/
def v0_6 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Mim, .Nun],
    [.Jim, .Waw, .Ain]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 18 ∧ verseTotal .Arabic v0_6 = 1467 := ⟨rfl, rfl⟩

/-- 88:8 (Pym 14, 952). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Jim, .Waw, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Nun, .Alif, .Ain, .Mim, .Ha]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 952 := ⟨rfl, rfl⟩

/-- 88:9 (Pym 11, 1192). -/
def v0_8 : VerseOf .Arabic := [
    [.Lam, .Seen, .Ain, .Ya, .Ha, .Alif],
    [.Ra, .Alif, .Dad, .Ya, .Ha]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 11 ∧ verseTotal .Arabic v0_8 = 1192 := ⟨rfl, rfl⟩

/-- 88:10 (Pym 10, 264). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Jim, .Nun, .Ha],
    [.Ain, .Alif, .Lam, .Ya, .Ha]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 10 ∧ verseTotal .Arabic v0_9 = 264 := ⟨rfl, rfl⟩

/-- 88:11 (Pym 15, 1743). -/
def v0_10 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Alif, .Ghain, .Ya, .Ha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 15 ∧ verseTotal .Arabic v0_10 = 1743 := ⟨rfl, rfl⟩

/-- 88:12 (Pym 12, 445). -/
def v0_11 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Alif],
    [.Ain, .Ya, .Nun],
    [.Jim, .Alif, .Ra, .Ya, .Ha]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 12 ∧ verseTotal .Arabic v0_11 = 445 := ⟨rfl, rfl⟩

/-- 88:13 (Pym 13, 957). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Ra, .Ra],
    [.Mim, .Ra, .Fa, .Waw, .Ain, .Ha]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 13 ∧ verseTotal .Arabic v0_12 = 957 := ⟨rfl, rfl⟩

/-- 88:14 (Pym 12, 963). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kaf, .Waw, .Alif, .Ba],
    [.Mim, .Waw, .Dad, .Waw, .Ain, .Ha]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 12 ∧ verseTotal .Arabic v0_13 = 963 := ⟨rfl, rfl⟩

/-- 88:15 (Pym 12, 698). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Nun, .Mim, .Alif, .Ra, .Qaf],
    [.Mim, .Sad, .Fa, .Waw, .Fa, .Ha]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 12 ∧ verseTotal .Arabic v0_14 = 698 := ⟨rfl, rfl⟩

/-- 88:16 (Pym 12, 1279). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Zay, .Ra, .Alif, .Ba, .Ya],
    [.Mim, .Ba, .Tha, .Waw, .Tha, .Ha]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 12 ∧ verseTotal .Arabic v0_15 = 1279 := ⟨rfl, rfl⟩

/-- 88:17 (Pym 25, 2673). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ba, .Lam],
    [.Kaf, .Ya, .Fa],
    [.Kha, .Lam, .Qaf, .Ta]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 25 ∧ verseTotal .Arabic v0_16 = 2673 := ⟨rfl, rfl⟩

/-- 88:18 (Pym 17, 1040). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Ra, .Fa, .Ain, .Ta]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 17 ∧ verseTotal .Arabic v0_17 = 1040 := ⟨rfl, rfl⟩

/-- 88:19 (Pym 17, 766). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Kaf, .Ya, .Fa],
    [.Nun, .Sad, .Ba, .Ta]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 17 ∧ verseTotal .Arabic v0_18 = 766 := ⟨rfl, rfl⟩

/-- 88:20 (Pym 16, 1666). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Ya, .Fa],
    [.Seen, .Tta, .Hha, .Ta]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 16 ∧ verseTotal .Arabic v0_19 = 1666 := ⟨rfl, rfl⟩

/-- 88:21 (Pym 15, 2503). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Kaf, .Ra],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Dhal, .Kaf, .Ra]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 15 ∧ verseTotal .Arabic v0_20 = 2503 := ⟨rfl, rfl⟩

/-- 88:22 (Pym 14, 996). -/
def v0_21 : VerseOf .Arabic := [
    [.Lam, .Seen, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Sad, .Ya, .Tta, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 14 ∧ verseTotal .Arabic v0_21 = 996 := ⟨rfl, rfl⟩

/-- 88:23 (Pym 13, 874). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ta, .Waw, .Lam, .Ya],
    [.Waw, .Kaf, .Fa, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 13 ∧ verseTotal .Arabic v0_22 = 874 := ⟨rfl, rfl⟩

/-- 88:24 (Pym 22, 1991). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ain, .Dhal, .Ba, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kaf, .Ba, .Ra]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 22 ∧ verseTotal .Arabic v0_23 = 1991 := ⟨rfl, rfl⟩

/-- 88:25 (Pym 13, 202). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Ya, .Alif, .Ba, .Ha, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 13 ∧ verseTotal .Arabic v0_24 = 202 := ⟨rfl, rfl⟩

/-- 88:26 (Pym 15, 868). -/
def v0_25 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Hha, .Seen, .Alif, .Ba, .Ha, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 15 ∧ verseTotal .Arabic v0_25 = 868 := ⟨rfl, rfl⟩
