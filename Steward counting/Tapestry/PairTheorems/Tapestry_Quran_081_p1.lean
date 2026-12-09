/-!
# The Tapestry — Quran 081, part 1 of 1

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


/-- 81:1 (Pym 31, 2545). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Kaf, .Waw, .Ra, .Ta]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 31 ∧ verseTotal .Arabic v0_0 = 2545 := ⟨rfl, rfl⟩

/-- 81:2 (Pym 16, 1513). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Mim],
    [.Alif, .Nun, .Kaf, .Dal, .Ra, .Ta]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 16 ∧ verseTotal .Arabic v0_1 = 1513 := ⟨rfl, rfl⟩

/-- 81:3 (Pym 14, 1445). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Seen, .Ya, .Ra, .Ta]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 14 ∧ verseTotal .Arabic v0_2 = 1445 := ⟨rfl, rfl⟩

/-- 81:4 (Pym 14, 1819). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Ain, .Shin, .Alif, .Ra],
    [.Ain, .Tta, .Lam, .Ta]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 14 ∧ verseTotal .Arabic v0_3 = 1819 := ⟨rfl, rfl⟩

/-- 81:5 (Pym 14, 1967). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Waw, .Hha, .Waw, .Shin],
    [.Hha, .Shin, .Ra, .Ta]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 14 ∧ verseTotal .Arabic v0_4 = 1967 := ⟨rfl, rfl⟩

/-- 81:6 (Pym 14, 1613). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Ba, .Hha, .Alif, .Ra],
    [.Seen, .Jim, .Ra, .Ta]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 14 ∧ verseTotal .Arabic v0_5 = 1613 := ⟨rfl, rfl⟩

/-- 81:7 (Pym 14, 1351). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Nun, .Fa, .Waw, .Seen],
    [.Zay, .Waw, .Jim, .Ta]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 14 ∧ verseTotal .Arabic v0_6 = 1351 := ⟨rfl, rfl⟩

/-- 81:8 (Pym 16, 1301). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Alif, .Waw, .Dal, .Ha],
    [.Seen, .Ya, .Lam, .Ta]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 16 ∧ verseTotal .Arabic v0_7 = 1301 := ⟨rfl, rfl⟩

/-- 81:9 (Pym 10, 1695). -/
def v0_8 : VerseOf .Arabic := [
    [.Ba, .Alif, .Ya],
    [.Dhal, .Nun, .Ba],
    [.Qaf, .Ta, .Lam, .Ta]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 10 ∧ verseTotal .Arabic v0_8 = 1695 := ⟨rfl, rfl⟩

/-- 81:10 (Pym 13, 1867). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Sad, .Hha, .Fa],
    [.Nun, .Shin, .Ra, .Ta]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 13 ∧ verseTotal .Arabic v0_9 = 1867 := ⟨rfl, rfl⟩

/-- 81:11 (Pym 14, 1570). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Shin, .Tta, .Ta]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 14 ∧ verseTotal .Arabic v0_10 = 1570 := ⟨rfl, rfl⟩

/-- 81:12 (Pym 14, 1530). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim],
    [.Seen, .Ain, .Ra, .Ta]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 14 ∧ verseTotal .Arabic v0_11 = 1530 := ⟨rfl, rfl⟩

/-- 81:13 (Pym 14, 1315). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Zay, .Lam, .Fa, .Ta]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 14 ∧ verseTotal .Arabic v0_12 = 1315 := ⟨rfl, rfl⟩

/-- 81:14 (Pym 14, 2180). -/
def v0_13 : VerseOf .Arabic := [
    [.Ain, .Lam, .Mim, .Ta],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Alif, .Hha, .Dad, .Ra, .Ta]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 14 ∧ verseTotal .Arabic v0_13 = 2180 := ⟨rfl, rfl⟩

/-- 81:15 (Pym 13, 1055). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Alif, .Lam, .Kha, .Nun, .Seen]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 13 ∧ verseTotal .Arabic v0_14 = 1055 := ⟨rfl, rfl⟩

/-- 81:16 (Pym 11, 402). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Lam, .Jim, .Waw, .Alif, .Ra],
    [.Alif, .Lam, .Kaf, .Nun, .Seen]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 11 ∧ verseTotal .Arabic v0_15 = 402 := ⟨rfl, rfl⟩

/-- 81:17 (Pym 13, 1069). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Ain, .Seen, .Ain, .Seen]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 13 ∧ verseTotal .Arabic v0_16 = 1069 := ⟨rfl, rfl⟩

/-- 81:18 (Pym 13, 1429). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Sad, .Ba, .Hha],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Nun, .Fa, .Seen]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 13 ∧ verseTotal .Arabic v0_17 = 1429 := ⟨rfl, rfl⟩

/-- 81:19 (Pym 15, 788). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Lam, .Qaf, .Waw, .Lam],
    [.Ra, .Seen, .Waw, .Lam],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 15 ∧ verseTotal .Arabic v0_18 = 788 := ⟨rfl, rfl⟩

/-- 81:20 (Pym 19, 2376). -/
def v0_19 : VerseOf .Arabic := [
    [.Dhal, .Ya],
    [.Qaf, .Waw, .Ha],
    [.Ain, .Nun, .Dal],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Mim, .Kaf, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 19 ∧ verseTotal .Arabic v0_19 = 2376 := ⟨rfl, rfl⟩

/-- 81:21 (Pym 10, 761). -/
def v0_20 : VerseOf .Arabic := [
    [.Mim, .Tta, .Alif, .Ain],
    [.Tha, .Mim],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 10 ∧ verseTotal .Arabic v0_20 = 761 := ⟨rfl, rfl⟩

/-- 81:22 (Pym 15, 359). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Sad, .Alif, .Hha, .Ba, .Kaf, .Mim],
    [.Ba, .Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 15 ∧ verseTotal .Arabic v0_21 = 359 := ⟨rfl, rfl⟩

/-- 81:23 (Pym 19, 693). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ra, .Alif, .Ha],
    [.Ba, .Alif, .Lam, .Alif, .Fa, .Qaf],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 19 ∧ verseTotal .Arabic v0_22 = 693 := ⟨rfl, rfl⟩

/-- 81:24 (Pym 18, 2123). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Ba, .Dad, .Nun, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 18 ∧ verseTotal .Arabic v0_23 = 2123 := ⟨rfl, rfl⟩

/-- 81:25 (Pym 18, 819). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Ba, .Qaf, .Waw, .Lam],
    [.Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ra, .Jim, .Ya, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 18 ∧ verseTotal .Arabic v0_24 = 819 := ⟨rfl, rfl⟩

/-- 81:26 (Pym 10, 1304). -/
def v0_25 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ya, .Nun],
    [.Ta, .Dhal, .Ha, .Ba, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 10 ∧ verseTotal .Arabic v0_25 = 1304 := ⟨rfl, rfl⟩

/-- 81:27 (Pym 18, 1275). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 18 ∧ verseTotal .Arabic v0_26 = 1275 := ⟨rfl, rfl⟩

/-- 81:28 (Pym 18, 1243). -/
def v0_27 : VerseOf .Arabic := [
    [.Lam, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 18 ∧ verseTotal .Arabic v0_27 = 1243 := ⟨rfl, rfl⟩

/-- 81:29 (Pym 32, 1700). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Shin, .Alif, .Alif, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 32 ∧ verseTotal .Arabic v0_28 = 1700 := ⟨rfl, rfl⟩
