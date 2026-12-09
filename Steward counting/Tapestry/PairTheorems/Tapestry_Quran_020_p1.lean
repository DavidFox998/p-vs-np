/-!
# The Tapestry — Quran 020, part 1 of 1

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


/-- 20:1 (Pym 21, 800). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Tta, .Ha]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 800 := ⟨rfl, rfl⟩

/-- 20:2 (Pym 23, 1532). -/
def v0_1 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Ta, .Shin, .Qaf, .Ya]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 23 ∧ verseTotal .Arabic v0_1 = 1532 := ⟨rfl, rfl⟩

/-- 20:3 (Pym 15, 2397). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Ha],
    [.Lam, .Mim, .Nun],
    [.Ya, .Kha, .Shin, .Ya]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 15 ∧ verseTotal .Arabic v0_2 = 2397 := ⟨rfl, rfl⟩

/-- 20:4 (Pym 31, 3076). -/
def v0_3 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam, .Alif],
    [.Mim, .Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Ain, .Lam, .Ya]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 31 ∧ verseTotal .Arabic v0_3 = 3076 := ⟨rfl, rfl⟩

/-- 20:5 (Pym 19, 1517). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Alif, .Seen, .Ta, .Waw, .Ya]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 19 ∧ verseTotal .Arabic v0_4 = 1517 := ⟨rfl, rfl⟩

/-- 20:6 (Pym 44, 3625). -/
def v0_5 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ta, .Hha, .Ta],
    [.Alif, .Lam, .Tha, .Ra, .Ya]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 44 ∧ verseTotal .Arabic v0_5 = 3625 := ⟨rfl, rfl⟩

/-- 20:7 (Pym 30, 2108). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Jim, .Ha, .Ra],
    [.Ba, .Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Seen, .Ra],
    [.Waw, .Alif, .Kha, .Fa, .Ya]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 30 ∧ verseTotal .Arabic v0_6 = 2108 := ⟨rfl, rfl⟩

/-- 20:8 (Pym 29, 504). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Lam, .Ha],
    [.Alif, .Lam, .Alif, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 29 ∧ verseTotal .Arabic v0_7 = 504 := ⟨rfl, rfl⟩

/-- 20:9 (Pym 15, 1101). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Ha, .Lam],
    [.Alif, .Ta, .Alif, .Kaf],
    [.Hha, .Dal, .Ya, .Tha],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 15 ∧ verseTotal .Arabic v0_8 = 1101 := ⟨rfl, rfl⟩

/-- 20:10 (Pym 68, 4135). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ra, .Alif, .Ya],
    [.Nun, .Alif, .Ra, .Alif],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Mim, .Kaf, .Tha, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Seen, .Ta],
    [.Nun, .Alif, .Ra, .Alif],
    [.Lam, .Ain, .Lam, .Ya],
    [.Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ba, .Qaf, .Ba, .Seen],
    [.Alif, .Waw],
    [.Alif, .Jim, .Dal],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Dal, .Ya]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 68 ∧ verseTotal .Arabic v0_9 = 4135 := ⟨rfl, rfl⟩

/-- 20:11 (Pym 19, 756). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Alif],
    [.Nun, .Waw, .Dal, .Ya],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 19 ∧ verseTotal .Arabic v0_10 = 756 := ⟨rfl, rfl⟩

/-- 20:12 (Pym 37, 1671). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Alif, .Kha, .Lam, .Ain],
    [.Nun, .Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Nun, .Kaf],
    [.Ba, .Alif, .Lam, .Waw, .Alif, .Dal],
    [.Alif, .Lam, .Mim, .Qaf, .Dal, .Seen],
    [.Tta, .Waw, .Ya]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 37 ∧ verseTotal .Arabic v0_11 = 1671 := ⟨rfl, rfl⟩

/-- 20:13 (Pym 23, 2435). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Kha, .Ta, .Ra, .Ta, .Kaf],
    [.Fa, .Alif, .Seen, .Ta, .Mim, .Ain],
    [.Lam, .Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 23 ∧ verseTotal .Arabic v0_12 = 2435 := ⟨rfl, rfl⟩

/-- 20:14 (Pym 44, 1861). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Nun, .Nun, .Ya],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Nun, .Ya],
    [.Waw, .Alif, .Qaf, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Lam, .Dhal, .Kaf, .Ra, .Ya]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 44 ∧ verseTotal .Arabic v0_13 = 1861 := ⟨rfl, rfl⟩

/-- 20:15 (Pym 39, 2630). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Ta, .Ya, .Ha],
    [.Alif, .Kaf, .Alif, .Dal],
    [.Alif, .Kha, .Fa, .Ya, .Ha, .Alif],
    [.Lam, .Ta, .Jim, .Zay, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ba, .Mim, .Alif],
    [.Ta, .Seen, .Ain, .Ya]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 39 ∧ verseTotal .Arabic v0_14 = 2630 := ⟨rfl, rfl⟩

/-- 20:16 (Pym 37, 1836). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ya, .Sad, .Dal, .Nun, .Kaf],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Ha, .Waw, .Alif, .Ha],
    [.Fa, .Ta, .Ra, .Dal, .Ya]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 37 ∧ verseTotal .Arabic v0_15 = 1836 := ⟨rfl, rfl⟩

/-- 20:17 (Pym 18, 756). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Lam, .Kaf],
    [.Ba, .Ya, .Mim, .Ya, .Nun, .Kaf],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 18 ∧ verseTotal .Arabic v0_16 = 756 := ⟨rfl, rfl⟩

/-- 20:18 (Pym 48, 3587). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Ya],
    [.Ain, .Sad, .Alif, .Ya],
    [.Alif, .Ta, .Waw, .Kaf, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Ha, .Shin],
    [.Ba, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ghain, .Nun, .Mim, .Ya],
    [.Waw, .Lam, .Ya],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif, .Ra, .Ba],
    [.Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 48 ∧ verseTotal .Arabic v0_17 = 3587 := ⟨rfl, rfl⟩

/-- 20:19 (Pym 14, 395). -/
def v0_18 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Qaf, .Ha, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 14 ∧ verseTotal .Arabic v0_18 = 395 := ⟨rfl, rfl⟩

/-- 20:20 (Pym 20, 1578). -/
def v0_19 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf, .Alif, .Ha, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Hha, .Ya, .Ha],
    [.Ta, .Seen, .Ain, .Ya]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 20 ∧ verseTotal .Arabic v0_19 = 1578 := ⟨rfl, rfl⟩

/-- 20:21 (Pym 32, 3508). -/
def v0_20 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Kha, .Dhal, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Seen, .Nun, .Ain, .Ya, .Dal, .Ha, .Alif],
    [.Seen, .Ya, .Ra, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 32 ∧ verseTotal .Arabic v0_20 = 3508 := ⟨rfl, rfl⟩

/-- 20:22 (Pym 40, 5255). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dad, .Mim, .Mim],
    [.Ya, .Dal, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Jim, .Nun, .Alif, .Hha, .Kaf],
    [.Ta, .Kha, .Ra, .Jim],
    [.Ba, .Ya, .Dad, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Seen, .Waw, .Alif],
    [.Alif, .Ya, .Ha],
    [.Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 40 ∧ verseTotal .Arabic v0_21 = 5255 := ⟨rfl, rfl⟩

/-- 20:23 (Pym 19, 1126). -/
def v0_22 : VerseOf .Arabic := [
    [.Lam, .Nun, .Ra, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Kaf, .Ba, .Ra, .Ya]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 19 ∧ verseTotal .Arabic v0_22 = 1126 := ⟨rfl, rfl⟩

/-- 20:24 (Pym 18, 2230). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Ha, .Ba],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Tta, .Ghain, .Ya]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 18 ∧ verseTotal .Arabic v0_23 = 2230 := ⟨rfl, rfl⟩

/-- 20:25 (Pym 15, 1186). -/
def v0_24 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Shin, .Ra, .Hha],
    [.Lam, .Ya],
    [.Sad, .Dal, .Ra, .Ya]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 15 ∧ verseTotal .Arabic v0_24 = 1186 := ⟨rfl, rfl⟩

/-- 20:26 (Pym 10, 567). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ra],
    [.Lam, .Ya],
    [.Alif, .Mim, .Ra, .Ya]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 10 ∧ verseTotal .Arabic v0_25 = 567 := ⟨rfl, rfl⟩

/-- 20:27 (Pym 16, 495). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Hha, .Lam, .Lam],
    [.Ain, .Qaf, .Dal, .Ha],
    [.Mim, .Nun],
    [.Lam, .Seen, .Alif, .Nun, .Ya]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 16 ∧ verseTotal .Arabic v0_26 = 495 := ⟨rfl, rfl⟩

/-- 20:28 (Pym 10, 348). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Alif],
    [.Qaf, .Waw, .Lam, .Ya]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 10 ∧ verseTotal .Arabic v0_27 = 348 := ⟨rfl, rfl⟩

/-- 20:29 (Pym 18, 510). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Alif, .Jim, .Ain, .Lam],
    [.Lam, .Ya],
    [.Waw, .Zay, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Ya]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 18 ∧ verseTotal .Arabic v0_28 = 510 := ⟨rfl, rfl⟩

/-- 20:30 (Pym 8, 873). -/
def v0_29 : VerseOf .Arabic := [
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Alif, .Kha, .Ya]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 8 ∧ verseTotal .Arabic v0_29 = 873 := ⟨rfl, rfl⟩

/-- 20:31 (Pym 10, 534). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Shin, .Dal, .Dal],
    [.Ba, .Ha],
    [.Alif, .Zay, .Ra, .Ya]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 10 ∧ verseTotal .Arabic v0_30 = 534 := ⟨rfl, rfl⟩

/-- 20:32 (Pym 12, 873). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Shin, .Ra, .Kaf, .Ha],
    [.Fa, .Ya],
    [.Alif, .Mim, .Ra, .Ya]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 12 ∧ verseTotal .Arabic v0_31 = 873 := ⟨rfl, rfl⟩

/-- 20:33 (Pym 12, 901). -/
def v0_32 : VerseOf .Arabic := [
    [.Kaf, .Ya],
    [.Nun, .Seen, .Ba, .Hha, .Kaf],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 12 ∧ verseTotal .Arabic v0_32 = 901 := ⟨rfl, rfl⟩

/-- 20:34 (Pym 11, 1727). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Nun, .Dhal, .Kaf, .Ra, .Kaf],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 11 ∧ verseTotal .Arabic v0_33 = 1727 := ⟨rfl, rfl⟩

/-- 20:35 (Pym 14, 897). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf],
    [.Kaf, .Nun, .Ta],
    [.Ba, .Nun, .Alif],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 14 ∧ verseTotal .Arabic v0_34 = 897 := ⟨rfl, rfl⟩

/-- 20:36 (Pym 20, 1295). -/
def v0_35 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Dal],
    [.Alif, .Waw, .Ta, .Ya, .Ta],
    [.Seen, .Waw, .Lam, .Kaf],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 20 ∧ verseTotal .Arabic v0_35 = 1295 := ⟨rfl, rfl⟩

/-- 20:37 (Pym 19, 1467). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Mim, .Nun, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Ra, .Ha],
    [.Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 19 ∧ verseTotal .Arabic v0_36 = 1467 := ⟨rfl, rfl⟩

/-- 20:38 (Pym 20, 954). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Kaf],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 20 ∧ verseTotal .Arabic v0_37 = 954 := ⟨rfl, rfl⟩

/-- 20:39 (Pym 93, 6777). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Qaf, .Dhal, .Fa, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ta, .Alif, .Ba, .Waw, .Ta],
    [.Fa, .Alif, .Qaf, .Dhal, .Fa, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ya, .Mim],
    [.Fa, .Lam, .Ya, .Lam, .Qaf, .Ha],
    [.Alif, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Seen, .Alif, .Hha, .Lam],
    [.Ya, .Alif, .Kha, .Dhal, .Ha],
    [.Ain, .Dal, .Waw],
    [.Lam, .Ya],
    [.Waw, .Ain, .Dal, .Waw],
    [.Lam, .Ha],
    [.Waw, .Alif, .Lam, .Qaf, .Ya, .Ta],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Hha, .Ba, .Ha],
    [.Mim, .Nun, .Ya],
    [.Waw, .Lam, .Ta, .Sad, .Nun, .Ain],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ya, .Nun, .Ya]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 93 ∧ verseTotal .Arabic v0_38 = 6777 := ⟨rfl, rfl⟩

/-- 20:40 (Pym 130, 11959). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ta, .Mim, .Shin, .Ya],
    [.Alif, .Kha, .Ta, .Kaf],
    [.Fa, .Ta, .Qaf, .Waw, .Lam],
    [.Ha, .Lam],
    [.Alif, .Dal, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Lam, .Ha],
    [.Fa, .Ra, .Jim, .Ain, .Nun, .Alif, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Kaf],
    [.Kaf, .Ya],
    [.Ta, .Qaf, .Ra],
    [.Ain, .Ya, .Nun, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun],
    [.Waw, .Qaf, .Ta, .Lam, .Ta],
    [.Nun, .Fa, .Seen, .Alif],
    [.Fa, .Nun, .Jim, .Ya, .Nun, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Mim],
    [.Waw, .Fa, .Ta, .Nun, .Alif, .Kaf],
    [.Fa, .Ta, .Waw, .Nun, .Alif],
    [.Fa, .Lam, .Ba, .Tha, .Ta],
    [.Seen, .Nun, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ha, .Lam],
    [.Mim, .Dal, .Ya, .Nun],
    [.Tha, .Mim],
    [.Jim, .Ya, .Ta],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Dal, .Ra],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 130 ∧ verseTotal .Arabic v0_39 = 11959 := ⟨rfl, rfl⟩

/-- 20:41 (Pym 13, 876). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Tta, .Nun, .Ain, .Ta, .Kaf],
    [.Lam, .Nun, .Fa, .Seen, .Ya]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 13 ∧ verseTotal .Arabic v0_40 = 876 := ⟨rfl, rfl⟩

/-- 20:42 (Pym 31, 3734). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Ha, .Ba],
    [.Alif, .Nun, .Ta],
    [.Waw, .Alif, .Kha, .Waw, .Kaf],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Ya, .Alif],
    [.Fa, .Ya],
    [.Dhal, .Kaf, .Ra, .Ya]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 31 ∧ verseTotal .Arabic v0_41 = 3734 := ⟨rfl, rfl⟩

/-- 20:43 (Pym 19, 2231). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Ha, .Ba, .Alif],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Tta, .Ghain, .Ya]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 19 ∧ verseTotal .Arabic v0_42 = 2231 := ⟨rfl, rfl⟩

/-- 20:44 (Pym 30, 2872). -/
def v0_43 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Waw, .Lam, .Alif],
    [.Lam, .Ha],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Lam, .Ya, .Nun, .Alif],
    [.Lam, .Ain, .Lam, .Ha],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Alif, .Waw],
    [.Ya, .Kha, .Shin, .Ya]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 30 ∧ verseTotal .Arabic v0_43 = 2872 := ⟨rfl, rfl⟩

/-- 20:45 (Pym 35, 2816). -/
def v0_44 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Nun, .Alif],
    [.Nun, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Fa, .Ra, .Tta],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Waw],
    [.Alif, .Nun],
    [.Ya, .Tta, .Ghain, .Ya]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 35 ∧ verseTotal .Arabic v0_44 = 2816 := ⟨rfl, rfl⟩

/-- 20:46 (Pym 27, 1914). -/
def v0_45 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Alif],
    [.Alif, .Nun, .Nun, .Ya],
    [.Mim, .Ain, .Kaf, .Mim, .Alif],
    [.Alif, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Ra, .Ya]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 27 ∧ verseTotal .Arabic v0_45 = 1914 := ⟨rfl, rfl⟩

/-- 20:47 (Pym 87, 4854). -/
def v0_46 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Ya, .Alif, .Ha],
    [.Fa, .Qaf, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Alif, .Ra, .Seen, .Lam],
    [.Mim, .Ain, .Nun, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Qaf, .Dal],
    [.Jim, .Ya, .Nun, .Alif, .Kaf],
    [.Ba, .Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Alif, .Lam, .Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Ha, .Dal, .Ya]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 87 ∧ verseTotal .Arabic v0_46 = 4854 := ⟨rfl, rfl⟩

/-- 20:48 (Pym 35, 2502). -/
def v0_47 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Qaf, .Dal],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Kaf, .Dhal, .Ba],
    [.Waw, .Ta, .Waw, .Lam, .Ya]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 35 ∧ verseTotal .Arabic v0_47 = 2502 := ⟨rfl, rfl⟩

/-- 20:49 (Pym 17, 691). -/
def v0_48 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 17 ∧ verseTotal .Arabic v0_48 = 691 := ⟨rfl, rfl⟩

/-- 20:50 (Pym 29, 2870). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ain, .Tta, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Kha, .Lam, .Qaf, .Ha],
    [.Tha, .Mim],
    [.Ha, .Dal, .Ya]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 29 ∧ verseTotal .Arabic v0_49 = 2870 := ⟨rfl, rfl⟩

/-- 20:51 (Pym 21, 750). -/
def v0_50 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Mim, .Alif],
    [.Ba, .Alif, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 21 ∧ verseTotal .Arabic v0_50 = 750 := ⟨rfl, rfl⟩

/-- 20:52 (Pym 35, 2376). -/
def v0_51 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ain, .Lam, .Mim, .Ha, .Alif],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ya],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Alif],
    [.Ya, .Dad, .Lam],
    [.Ra, .Ba, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Seen, .Ya]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 35 ∧ verseTotal .Arabic v0_51 = 2376 := ⟨rfl, rfl⟩

/-- 20:53 (Pym 74, 4984). -/
def v0_52 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Ha, .Dal, .Alif],
    [.Waw, .Seen, .Lam, .Kaf],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Ba, .Lam, .Alif],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Mim, .Nun],
    [.Nun, .Ba, .Alif, .Ta],
    [.Shin, .Ta, .Ya]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 74 ∧ verseTotal .Arabic v0_52 = 4984 := ⟨rfl, rfl⟩

/-- 20:54 (Pym 39, 2069). -/
def v0_53 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Ra, .Ain, .Waw, .Alif],
    [.Alif, .Nun, .Ain, .Alif, .Mim, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Ya]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 39 ∧ verseTotal .Arabic v0_53 = 2069 := ⟨rfl, rfl⟩

/-- 20:55 (Pym 41, 3665). -/
def v0_54 : VerseOf .Arabic := [
    [.Mim, .Nun, .Ha, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Fa, .Ya, .Ha, .Alif],
    [.Nun, .Ain, .Ya, .Dal, .Kaf, .Mim],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Nun, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Ta, .Alif, .Ra, .Ha],
    [.Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 41 ∧ verseTotal .Arabic v0_54 = 3665 := ⟨rfl, rfl⟩

/-- 20:56 (Pym 28, 1747). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Kaf, .Lam, .Ha, .Alif],
    [.Fa, .Kaf, .Dhal, .Ba],
    [.Waw, .Alif, .Ba, .Ya]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 28 ∧ verseTotal .Arabic v0_55 = 1747 := ⟨rfl, rfl⟩

/-- 20:57 (Pym 34, 3439). -/
def v0_56 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Jim, .Ya, .Ta, .Nun, .Alif],
    [.Lam, .Ta, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ra, .Dad, .Nun, .Alif],
    [.Ba, .Seen, .Hha, .Ra, .Kaf],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 34 ∧ verseTotal .Arabic v0_56 = 3439 := ⟨rfl, rfl⟩

/-- 20:58 (Pym 60, 3572). -/
def v0_57 : VerseOf .Arabic := [
    [.Fa, .Lam, .Nun, .Alif, .Ta, .Ya, .Nun, .Kaf],
    [.Ba, .Seen, .Hha, .Ra],
    [.Mim, .Tha, .Lam, .Ha],
    [.Fa, .Alif, .Jim, .Ain, .Lam],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Kaf],
    [.Mim, .Waw, .Ain, .Dal, .Alif],
    [.Lam, .Alif],
    [.Nun, .Kha, .Lam, .Fa, .Ha],
    [.Nun, .Hha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Seen, .Waw, .Ya]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 60 ∧ verseTotal .Arabic v0_57 = 3572 := ⟨rfl, rfl⟩

/-- 20:59 (Pym 33, 2005). -/
def v0_58 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Ain, .Dal, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Zay, .Ya, .Nun, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ya, .Hha, .Shin, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Dad, .Hha, .Ya]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 33 ∧ verseTotal .Arabic v0_58 = 2005 := ⟨rfl, rfl⟩

/-- 20:60 (Pym 23, 2115). -/
def v0_59 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Jim, .Mim, .Ain],
    [.Kaf, .Ya, .Dal, .Ha],
    [.Tha, .Mim],
    [.Alif, .Ta, .Ya]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 23 ∧ verseTotal .Arabic v0_59 = 2115 := ⟨rfl, rfl⟩

/-- 20:61 (Pym 59, 5332). -/
def v0_60 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ya, .Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Fa, .Ta, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Fa, .Ya, .Seen, .Hha, .Ta, .Kaf, .Mim],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Qaf, .Dal],
    [.Kha, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 59 ∧ verseTotal .Arabic v0_60 = 5332 := ⟨rfl, rfl⟩

/-- 20:62 (Pym 30, 1382). -/
def v0_61 : VerseOf .Arabic := [
    [.Fa, .Ta, .Nun, .Alif, .Zay, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Ya]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 30 ∧ verseTotal .Arabic v0_61 = 1382 := ⟨rfl, rfl⟩

/-- 20:63 (Pym 67, 6078). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif, .Nun],
    [.Lam, .Seen, .Alif, .Hha, .Ra, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Alif, .Nun],
    [.Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ra, .Dad, .Kaf, .Mim],
    [.Ba, .Seen, .Hha, .Ra, .Ha, .Mim, .Alif],
    [.Waw, .Ya, .Dhal, .Ha, .Ba, .Alif],
    [.Ba, .Tta, .Ra, .Ya, .Qaf, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Tha, .Lam, .Ya]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 67 ∧ verseTotal .Arabic v0_62 = 6078 := ⟨rfl, rfl⟩

/-- 20:64 (Pym 42, 2401). -/
def v0_63 : VerseOf .Arabic := [
    [.Fa, .Alif, .Jim, .Mim, .Ain, .Waw, .Alif],
    [.Kaf, .Ya, .Dal, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Alif, .Ya, .Ta, .Waw, .Alif],
    [.Sad, .Fa, .Alif],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Ain, .Lam, .Ya]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 42 ∧ verseTotal .Arabic v0_63 = 2401 := ⟨rfl, rfl⟩

/-- 20:65 (Pym 39, 1391). -/
def v0_64 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Ta, .Lam, .Qaf, .Ya],
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Nun, .Kaf, .Waw, .Nun],
    [.Alif, .Waw, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ya]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 39 ∧ verseTotal .Arabic v0_64 = 1391 := ⟨rfl, rfl⟩

/-- 20:66 (Pym 49, 3086). -/
def v0_65 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ba, .Lam],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Hha, .Ba, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Ain, .Sad, .Ya, .Ha, .Mim],
    [.Ya, .Kha, .Ya, .Lam],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Seen, .Hha, .Ra, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Alif],
    [.Ta, .Seen, .Ain, .Ya]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 49 ∧ verseTotal .Arabic v0_65 = 3086 := ⟨rfl, rfl⟩

/-- 20:67 (Pym 19, 1246). -/
def v0_66 : VerseOf .Arabic := [
    [.Fa, .Alif, .Waw, .Jim, .Seen],
    [.Fa, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Kha, .Ya, .Fa, .Ha],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 19 ∧ verseTotal .Arabic v0_66 = 1246 := ⟨rfl, rfl⟩

/-- 20:68 (Pym 21, 1956). -/
def v0_67 : VerseOf .Arabic := [
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 21 ∧ verseTotal .Arabic v0_67 = 1956 := ⟨rfl, rfl⟩

/-- 20:69 (Pym 59, 3272). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Ya, .Mim, .Ya, .Nun, .Kaf],
    [.Ta, .Lam, .Qaf, .Fa],
    [.Mim, .Alif],
    [.Sad, .Nun, .Ain, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Sad, .Nun, .Ain, .Waw, .Alif],
    [.Kaf, .Ya, .Dal],
    [.Seen, .Alif, .Hha, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Seen, .Alif, .Hha, .Ra],
    [.Hha, .Ya, .Tha],
    [.Alif, .Ta, .Ya]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 59 ∧ verseTotal .Arabic v0_68 = 3272 := ⟨rfl, rfl⟩

/-- 20:70 (Pym 37, 1411). -/
def v0_69 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Seen, .Jim, .Dal, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ra, .Ba],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Waw, .Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 37 ∧ verseTotal .Arabic v0_69 = 1411 := ⟨rfl, rfl⟩

/-- 20:71 (Pym 115, 8600). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Lam, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Alif, .Dhal, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ha],
    [.Lam, .Kaf, .Ba, .Ya, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ain, .Lam, .Mim, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Hha, .Ra],
    [.Fa, .Lam, .Alif, .Qaf, .Tta, .Ain, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Ra, .Jim, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Alif, .Fa],
    [.Waw, .Lam, .Alif, .Sad, .Lam, .Ba, .Nun, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Jim, .Dhal, .Waw, .Ain],
    [.Alif, .Lam, .Nun, .Kha, .Lam],
    [.Waw, .Lam, .Ta, .Ain, .Lam, .Mim, .Nun],
    [.Alif, .Ya, .Nun, .Alif],
    [.Alif, .Shin, .Dal],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Waw, .Alif, .Ba, .Qaf, .Ya]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 115 ∧ verseTotal .Arabic v0_70 = 8600 := ⟨rfl, rfl⟩

/-- 20:72 (Pym 76, 7509). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun],
    [.Nun, .Waw, .Tha, .Ra, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Tta, .Ra, .Nun, .Alif],
    [.Fa, .Alif, .Qaf, .Dad],
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Qaf, .Alif, .Dad],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Qaf, .Dad, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 76 ∧ verseTotal .Arabic v0_71 = 7509 := ⟨rfl, rfl⟩

/-- 20:73 (Pym 61, 4701). -/
def v0_72 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ra, .Ba, .Nun, .Alif],
    [.Lam, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Kha, .Tta, .Alif, .Ya, .Alif, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Kaf, .Ra, .Ha, .Ta, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Hha, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Ba, .Qaf, .Ya]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 61 ∧ verseTotal .Arabic v0_72 = 4701 := ⟨rfl, rfl⟩

/-- 20:74 (Pym 42, 1970). -/
def v0_73 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha],
    [.Mim, .Jim, .Ra, .Mim, .Alif],
    [.Fa, .Alif, .Nun],
    [.Lam, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Lam, .Alif],
    [.Ya, .Mim, .Waw, .Ta],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Ya, .Ya]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 42 ∧ verseTotal .Arabic v0_73 = 1970 := ⟨rfl, rfl⟩

/-- 20:75 (Pym 46, 2456). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Alif, .Ta, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Alif],
    [.Qaf, .Dal],
    [.Ain, .Mim, .Lam],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Dal, .Ra, .Jim, .Alif, .Ta],
    [.Alif, .Lam, .Ain, .Lam, .Ya]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 46 ∧ verseTotal .Arabic v0_74 = 2456 := ⟨rfl, rfl⟩

/-- 20:76 (Pym 49, 4469). -/
def v0_75 : VerseOf .Arabic := [
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ta, .Zay, .Kaf, .Ya]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 49 ∧ verseTotal .Arabic v0_75 = 4469 := ⟨rfl, rfl⟩

/-- 20:77 (Pym 69, 5340). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Seen, .Ra],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ya],
    [.Fa, .Alif, .Dad, .Ra, .Ba],
    [.Lam, .Ha, .Mim],
    [.Tta, .Ra, .Ya, .Qaf, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ya, .Ba, .Seen, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa],
    [.Dal, .Ra, .Kaf, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Shin, .Ya]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 69 ∧ verseTotal .Arabic v0_76 = 5340 := ⟨rfl, rfl⟩

/-- 20:78 (Pym 37, 4076). -/
def v0_77 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Ha, .Mim],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ba, .Jim, .Nun, .Waw, .Dal, .Ha],
    [.Fa, .Ghain, .Shin, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ya, .Mim],
    [.Mim, .Alif],
    [.Ghain, .Shin, .Ya, .Ha, .Mim]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 37 ∧ verseTotal .Arabic v0_77 = 4076 := ⟨rfl, rfl⟩

/-- 20:79 (Pym 19, 1460). -/
def v0_78 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dad, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ha, .Dal, .Ya]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 19 ∧ verseTotal .Arabic v0_78 = 1460 := ⟨rfl, rfl⟩

/-- 20:80 (Pym 75, 2104). -/
def v0_79 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Qaf, .Dal],
    [.Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ain, .Dal, .Waw, .Kaf, .Mim],
    [.Waw, .Waw, .Alif, .Ain, .Dal, .Nun, .Alif, .Kaf, .Mim],
    [.Jim, .Alif, .Nun, .Ba],
    [.Alif, .Lam, .Tta, .Waw, .Ra],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Nun],
    [.Waw, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Nun],
    [.Waw, .Alif, .Lam, .Seen, .Lam, .Waw, .Ya]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 75 ∧ verseTotal .Arabic v0_79 = 2104 := ⟨rfl, rfl⟩

/-- 20:81 (Pym 65, 6992). -/
def v0_80 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Tta, .Ya, .Ba, .Alif, .Ta],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ghain, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Fa, .Ya, .Hha, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ghain, .Dad, .Ba, .Ya],
    [.Waw, .Mim, .Nun],
    [.Ya, .Hha, .Lam, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ghain, .Dad, .Ba, .Ya],
    [.Fa, .Qaf, .Dal],
    [.Ha, .Waw, .Ya]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 65 ∧ verseTotal .Arabic v0_80 = 6992 := ⟨rfl, rfl⟩

/-- 20:82 (Pym 35, 3234). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ya],
    [.Lam, .Ghain, .Fa, .Alif, .Ra],
    [.Lam, .Mim, .Nun],
    [.Ta, .Alif, .Ba],
    [.Waw, .Alif, .Mim, .Nun],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Tha, .Mim],
    [.Alif, .Ha, .Ta, .Dal, .Ya]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 35 ∧ verseTotal .Arabic v0_81 = 3234 := ⟨rfl, rfl⟩

/-- 20:83 (Pym 20, 584). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ain, .Jim, .Lam, .Kaf],
    [.Ain, .Nun],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 20 ∧ verseTotal .Arabic v0_82 = 584 := ⟨rfl, rfl⟩

/-- 20:84 (Pym 33, 3248). -/
def v0_83 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Mim],
    [.Alif, .Waw, .Lam, .Alif, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Ra, .Ya],
    [.Waw, .Ain, .Jim, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Ra, .Ba],
    [.Lam, .Ta, .Ra, .Dad, .Ya]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 33 ∧ verseTotal .Arabic v0_83 = 3248 := ⟨rfl, rfl⟩

/-- 20:85 (Pym 36, 2474). -/
def v0_84 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Nun, .Alif],
    [.Qaf, .Dal],
    [.Fa, .Ta, .Nun, .Alif],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Kaf],
    [.Waw, .Alif, .Dad, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Mim, .Ra, .Ya]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 36 ∧ verseTotal .Arabic v0_84 = 2474 := ⟨rfl, rfl⟩

/-- 20:86 (Pym 105, 8492). -/
def v0_85 : VerseOf .Arabic := [
    [.Fa, .Ra, .Jim, .Ain],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Ghain, .Dad, .Ba, .Alif, .Nun],
    [.Alif, .Seen, .Fa, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Mim],
    [.Ya, .Ain, .Dal, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ain, .Dal, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Alif, .Fa, .Tta, .Alif, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ain, .Ha, .Dal],
    [.Alif, .Mim],
    [.Alif, .Ra, .Dal, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ya, .Hha, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ghain, .Dad, .Ba],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Kha, .Lam, .Fa, .Ta, .Mim],
    [.Mim, .Waw, .Ain, .Dal, .Ya]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 105 ∧ verseTotal .Arabic v0_85 = 8492 := ⟨rfl, rfl⟩

/-- 20:87 (Pym 75, 4365). -/
def v0_86 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Kha, .Lam, .Fa, .Nun, .Alif],
    [.Mim, .Waw, .Ain, .Dal, .Kaf],
    [.Ba, .Mim, .Lam, .Kaf, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Nun, .Alif],
    [.Hha, .Mim, .Lam, .Nun, .Alif],
    [.Alif, .Waw, .Zay, .Alif, .Ra, .Alif],
    [.Mim, .Nun],
    [.Zay, .Ya, .Nun, .Ha],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Fa, .Qaf, .Dhal, .Fa, .Nun, .Alif, .Ha, .Alif],
    [.Fa, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Seen, .Alif, .Mim, .Ra, .Ya]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 75 ∧ verseTotal .Arabic v0_86 = 4365 := ⟨rfl, rfl⟩

/-- 20:88 (Pym 48, 3351). -/
def v0_87 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Ra, .Jim],
    [.Lam, .Ha, .Mim],
    [.Ain, .Jim, .Lam, .Alif],
    [.Jim, .Seen, .Dal, .Alif],
    [.Lam, .Ha],
    [.Kha, .Waw, .Alif, .Ra],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Fa, .Nun, .Seen, .Ya]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 48 ∧ verseTotal .Arabic v0_87 = 3351 := ⟨rfl, rfl⟩

/-- 20:89 (Pym 44, 2367). -/
def v0_88 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ya, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Dad, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Fa, .Ain, .Alif]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 44 ∧ verseTotal .Arabic v0_88 = 2367 := ⟨rfl, rfl⟩

/-- 20:90 (Pym 68, 3677). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Fa, .Ta, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Nun, .Ya],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Ya]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 68 ∧ verseTotal .Arabic v0_89 = 3677 := ⟨rfl, rfl⟩

/-- 20:91 (Pym 37, 1733). -/
def v0_90 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun],
    [.Nun, .Ba, .Ra, .Hha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ain, .Alif, .Kaf, .Fa, .Ya, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 37 ∧ verseTotal .Arabic v0_90 = 1733 := ⟨rfl, rfl⟩

/-- 20:92 (Pym 28, 2819). -/
def v0_91 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Mim, .Alif],
    [.Mim, .Nun, .Ain, .Kaf],
    [.Alif, .Dhal],
    [.Ra, .Alif, .Ya, .Ta, .Ha, .Mim],
    [.Dad, .Lam, .Waw, .Alif]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 28 ∧ verseTotal .Arabic v0_91 = 2819 := ⟨rfl, rfl⟩

/-- 20:93 (Pym 18, 1856). -/
def v0_92 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Nun],
    [.Alif, .Fa, .Ain, .Sad, .Ya, .Ta],
    [.Alif, .Mim, .Ra, .Ya]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 18 ∧ verseTotal .Arabic v0_92 = 1856 := ⟨rfl, rfl⟩

/-- 20:94 (Pym 71, 6836). -/
def v0_93 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ba, .Nun],
    [.Alif, .Mim],
    [.Lam, .Alif],
    [.Ta, .Alif, .Kha, .Dhal],
    [.Ba, .Lam, .Hha, .Ya, .Ta, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ba, .Ra, .Alif, .Seen, .Ya],
    [.Alif, .Nun, .Ya],
    [.Kha, .Shin, .Ya, .Ta],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Fa, .Ra, .Qaf, .Ta],
    [.Ba, .Ya, .Nun],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Waw, .Lam, .Mim],
    [.Ta, .Ra, .Qaf, .Ba],
    [.Qaf, .Waw, .Lam, .Ya]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 71 ∧ verseTotal .Arabic v0_93 = 6836 := ⟨rfl, rfl⟩

/-- 20:95 (Pym 17, 1205). -/
def v0_94 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Mim, .Alif],
    [.Kha, .Tta, .Ba, .Kaf],
    [.Ya, .Alif],
    [.Seen, .Alif, .Mim, .Ra, .Ya]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 17 ∧ verseTotal .Arabic v0_94 = 1205 := ⟨rfl, rfl⟩

/-- 20:96 (Pym 62, 7409). -/
def v0_95 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ba, .Sad, .Ra, .Ta],
    [.Ba, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Qaf, .Ba, .Dad, .Ta],
    [.Qaf, .Ba, .Dad, .Ha],
    [.Mim, .Nun],
    [.Alif, .Tha, .Ra],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Nun, .Ba, .Dhal, .Ta, .Ha, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Seen, .Waw, .Lam, .Ta],
    [.Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ya]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 62 ∧ verseTotal .Arabic v0_95 = 7409 := ⟨rfl, rfl⟩

/-- 20:97 (Pym 104, 8729). -/
def v0_96 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Dhal, .Ha, .Ba],
    [.Fa, .Alif, .Nun],
    [.Lam, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Lam, .Alif],
    [.Mim, .Seen, .Alif, .Seen],
    [.Waw, .Alif, .Nun],
    [.Lam, .Kaf],
    [.Mim, .Waw, .Ain, .Dal, .Alif],
    [.Lam, .Nun],
    [.Ta, .Kha, .Lam, .Fa, .Ha],
    [.Waw, .Alif, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Zah, .Lam, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ain, .Alif, .Kaf, .Fa, .Alif],
    [.Lam, .Nun, .Hha, .Ra, .Qaf, .Nun, .Ha],
    [.Tha, .Mim],
    [.Lam, .Nun, .Nun, .Seen, .Fa, .Nun, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ya, .Mim],
    [.Nun, .Seen, .Fa, .Alif]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 104 ∧ verseTotal .Arabic v0_96 = 8729 := ⟨rfl, rfl⟩

/-- 20:98 (Pym 39, 1743). -/
def v0_97 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Waw, .Seen, .Ain],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Mim, .Alif]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 39 ∧ verseTotal .Arabic v0_97 = 1743 := ⟨rfl, rfl⟩

/-- 20:99 (Pym 44, 3280). -/
def v0_98 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Qaf, .Sad],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Mim, .Alif],
    [.Qaf, .Dal],
    [.Seen, .Ba, .Qaf],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Alif],
    [.Dhal, .Kaf, .Ra, .Alif]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 44 ∧ verseTotal .Arabic v0_98 = 3280 := ⟨rfl, rfl⟩

/-- 20:100 (Pym 31, 1967). -/
def v0_99 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ya, .Hha, .Mim, .Lam],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Zay, .Ra, .Alif]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 31 ∧ verseTotal .Arabic v0_99 = 1967 := ⟨rfl, rfl⟩

/-- 20:101 (Pym 30, 1255). -/
def v0_100 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha],
    [.Waw, .Seen, .Alif, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Hha, .Mim, .Lam, .Alif]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 30 ∧ verseTotal .Arabic v0_100 = 1255 := ⟨rfl, rfl⟩

/-- 20:102 (Pym 36, 3225). -/
def v0_101 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Waw, .Nun, .Hha, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Zay, .Ra, .Qaf, .Alif]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 36 ∧ verseTotal .Arabic v0_101 = 3225 := ⟨rfl, rfl⟩

/-- 20:103 (Pym 27, 3280). -/
def v0_102 : VerseOf .Arabic := [
    [.Ya, .Ta, .Kha, .Alif, .Fa, .Ta, .Waw, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ain, .Shin, .Ra, .Alif]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 27 ∧ verseTotal .Arabic v0_102 = 3280 := ⟨rfl, rfl⟩

/-- 20:104 (Pym 47, 3393). -/
def v0_103 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Dhal],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Mim, .Tha, .Lam, .Ha, .Mim],
    [.Tta, .Ra, .Ya, .Qaf, .Ha],
    [.Alif, .Nun],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Waw, .Mim, .Alif]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 47 ∧ verseTotal .Arabic v0_103 = 3393 := ⟨rfl, rfl⟩

/-- 20:105 (Pym 32, 1189). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Fa, .Qaf, .Lam],
    [.Ya, .Nun, .Seen, .Fa, .Ha, .Alif],
    [.Ra, .Ba, .Ya],
    [.Nun, .Seen, .Fa, .Alif]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 32 ∧ verseTotal .Arabic v0_104 = 1189 := ⟨rfl, rfl⟩

/-- 20:106 (Pym 15, 1509). -/
def v0_105 : VerseOf .Arabic := [
    [.Fa, .Ya, .Dhal, .Ra, .Ha, .Alif],
    [.Qaf, .Alif, .Ain, .Alif],
    [.Sad, .Fa, .Sad, .Fa, .Alif]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 15 ∧ verseTotal .Arabic v0_105 = 1509 := ⟨rfl, rfl⟩

/-- 20:107 (Pym 20, 1296). -/
def v0_106 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Ra, .Ya],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ain, .Waw, .Jim, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Mim, .Ta, .Alif]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 20 ∧ verseTotal .Arabic v0_106 = 1296 := ⟨rfl, rfl⟩

/-- 20:108 (Pym 56, 4647). -/
def v0_107 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Dal, .Alif, .Ain, .Ya],
    [.Lam, .Alif],
    [.Ain, .Waw, .Jim],
    [.Lam, .Ha],
    [.Waw, .Kha, .Shin, .Ain, .Ta],
    [.Alif, .Lam, .Alif, .Sad, .Waw, .Alif, .Ta],
    [.Lam, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Alif],
    [.Ha, .Mim, .Seen, .Alif]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 56 ∧ verseTotal .Arabic v0_107 = 4647 := ⟨rfl, rfl⟩

/-- 20:109 (Pym 44, 4309). -/
def v0_108 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Alif],
    [.Ta, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Shin, .Fa, .Alif, .Ain, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Dhal, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Ra, .Dad, .Ya],
    [.Lam, .Ha],
    [.Qaf, .Waw, .Lam, .Alif]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 44 ∧ verseTotal .Arabic v0_108 = 4309 := ⟨rfl, rfl⟩

/-- 20:110 (Pym 38, 1403). -/
def v0_109 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Ya, .Tta, .Waw, .Nun],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim, .Alif]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 38 ∧ verseTotal .Arabic v0_109 = 1403 := ⟨rfl, rfl⟩

/-- 20:111 (Pym 35, 2694). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Ain, .Nun, .Ta],
    [.Alif, .Lam, .Waw, .Jim, .Waw, .Ha],
    [.Lam, .Lam, .Hha, .Ya],
    [.Alif, .Lam, .Qaf, .Ya, .Waw, .Mim],
    [.Waw, .Qaf, .Dal],
    [.Kha, .Alif, .Ba],
    [.Mim, .Nun],
    [.Hha, .Mim, .Lam],
    [.Zah, .Lam, .Mim, .Alif]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 35 ∧ verseTotal .Arabic v0_110 = 2694 := ⟨rfl, rfl⟩

/-- 20:112 (Pym 42, 3706). -/
def v0_111 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Mim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Ha, .Waw],
    [.Mim, .Waw, .Mim, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ya, .Kha, .Alif, .Fa],
    [.Zah, .Lam, .Mim, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ha, .Dad, .Mim, .Alif]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 42 ∧ verseTotal .Arabic v0_111 = 3706 := ⟨rfl, rfl⟩

/-- 20:113 (Pym 62, 4554). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Waw, .Sad, .Ra, .Fa, .Nun, .Alif],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Waw, .Ain, .Ya, .Dal],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Qaf, .Waw, .Nun],
    [.Alif, .Waw],
    [.Ya, .Hha, .Dal, .Tha],
    [.Lam, .Ha, .Mim],
    [.Dhal, .Kaf, .Ra, .Alif]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 62 ∧ verseTotal .Arabic v0_112 = 4554 := ⟨rfl, rfl⟩

/-- 20:114 (Pym 65, 3674). -/
def v0_113 : VerseOf .Arabic := [
    [.Fa, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Jim, .Lam],
    [.Ba, .Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Hha, .Ya, .Ha],
    [.Waw, .Qaf, .Lam],
    [.Ra, .Ba],
    [.Zay, .Dal, .Nun, .Ya],
    [.Ain, .Lam, .Mim, .Alif]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 65 ∧ verseTotal .Arabic v0_113 = 3674 := ⟨rfl, rfl⟩

/-- 20:115 (Pym 36, 1064). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Ha, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Dal, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Nun, .Seen, .Ya],
    [.Waw, .Lam, .Mim],
    [.Nun, .Jim, .Dal],
    [.Lam, .Ha],
    [.Ain, .Zay, .Mim, .Alif]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 36 ∧ verseTotal .Arabic v0_114 = 1064 := ⟨rfl, rfl⟩

/-- 20:116 (Pym 42, 1506). -/
def v0_115 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Alif, .Dal, .Mim],
    [.Fa, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Alif, .Ba, .Ya]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 42 ∧ verseTotal .Arabic v0_115 = 1506 := ⟨rfl, rfl⟩

/-- 20:117 (Pym 49, 3380). -/
def v0_116 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Lam, .Nun, .Alif],
    [.Ya, .Alif],
    [.Alif, .Dal, .Mim],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ain, .Dal, .Waw],
    [.Lam, .Kaf],
    [.Waw, .Lam, .Zay, .Waw, .Jim, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Ya, .Kha, .Ra, .Jim, .Nun, .Kaf, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Fa, .Ta, .Shin, .Qaf, .Ya]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 49 ∧ verseTotal .Arabic v0_116 = 3380 := ⟨rfl, rfl⟩

/-- 20:118 (Pym 22, 1425). -/
def v0_117 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ta, .Jim, .Waw, .Ain],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Ra, .Ya]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 22 ∧ verseTotal .Arabic v0_117 = 1425 := ⟨rfl, rfl⟩

/-- 20:119 (Pym 21, 2800). -/
def v0_118 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Kaf],
    [.Lam, .Alif],
    [.Ta, .Zah, .Mim, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dad, .Hha, .Ya]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 21 ∧ verseTotal .Arabic v0_118 = 2800 := ⟨rfl, rfl⟩

/-- 20:120 (Pym 52, 2398). -/
def v0_119 : VerseOf .Arabic := [
    [.Fa, .Waw, .Seen, .Waw, .Seen],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Dal, .Mim],
    [.Ha, .Lam],
    [.Alif, .Dal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Shin, .Jim, .Ra, .Ha],
    [.Alif, .Lam, .Kha, .Lam, .Dal],
    [.Waw, .Mim, .Lam, .Kaf],
    [.Lam, .Alif],
    [.Ya, .Ba, .Lam, .Ya]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 52 ∧ verseTotal .Arabic v0_119 = 2398 := ⟨rfl, rfl⟩

/-- 20:121 (Pym 65, 4495). -/
def v0_120 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kaf, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Ba, .Dal, .Ta],
    [.Lam, .Ha, .Mim, .Alif],
    [.Seen, .Waw, .Alif, .Ta, .Ha, .Mim, .Alif],
    [.Waw, .Tta, .Fa, .Qaf, .Alif],
    [.Ya, .Kha, .Sad, .Fa, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Waw, .Ra, .Qaf],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Ain, .Sad, .Ya],
    [.Alif, .Dal, .Mim],
    [.Ra, .Ba, .Ha],
    [.Fa, .Ghain, .Waw, .Ya]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 65 ∧ verseTotal .Arabic v0_120 = 4495 := ⟨rfl, rfl⟩

/-- 20:122 (Pym 23, 1782). -/
def v0_121 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Jim, .Ta, .Ba, .Alif, .Ha],
    [.Ra, .Ba, .Ha],
    [.Fa, .Ta, .Alif, .Ba],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Ha, .Dal, .Ya]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 23 ∧ verseTotal .Arabic v0_121 = 1782 := ⟨rfl, rfl⟩

/-- 20:123 (Pym 70, 5126). -/
def v0_122 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ha, .Ba, .Tta, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Ain, .Dal, .Waw],
    [.Fa, .Alif, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Kaf, .Mim],
    [.Mim, .Nun, .Ya],
    [.Ha, .Dal, .Ya],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Ha, .Dal, .Alif, .Ya],
    [.Fa, .Lam, .Alif],
    [.Ya, .Dad, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ya, .Shin, .Qaf, .Ya]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 70 ∧ verseTotal .Arabic v0_122 = 5126 := ⟨rfl, rfl⟩

/-- 20:124 (Pym 47, 4612). -/
def v0_123 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Fa, .Alif, .Nun],
    [.Lam, .Ha],
    [.Mim, .Ain, .Ya, .Shin, .Ha],
    [.Dad, .Nun, .Kaf, .Alif],
    [.Waw, .Nun, .Hha, .Shin, .Ra, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Ain, .Mim, .Ya]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 47 ∧ verseTotal .Arabic v0_123 = 4612 := ⟨rfl, rfl⟩

/-- 20:125 (Pym 28, 2375). -/
def v0_124 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Lam, .Mim],
    [.Hha, .Shin, .Ra, .Ta, .Nun, .Ya],
    [.Alif, .Ain, .Mim, .Ya],
    [.Waw, .Qaf, .Dal],
    [.Kaf, .Nun, .Ta],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 28 ∧ verseTotal .Arabic v0_124 = 2375 := ⟨rfl, rfl⟩

/-- 20:126 (Pym 38, 4174). -/
def v0_125 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Ta, .Ta, .Kaf],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Nun, .Seen, .Ya, .Ta, .Ha, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ta, .Nun, .Seen, .Ya]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 38 ∧ verseTotal .Arabic v0_125 = 4174 := ⟨rfl, rfl⟩

/-- 20:127 (Pym 50, 4150). -/
def v0_126 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ra, .Fa],
    [.Waw, .Lam, .Mim],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha],
    [.Waw, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Shin, .Dal],
    [.Waw, .Alif, .Ba, .Qaf, .Ya]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 50 ∧ verseTotal .Arabic v0_126 = 4150 := ⟨rfl, rfl⟩

/-- 20:128 (Pym 67, 3284). -/
def v0_127 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Ha, .Dal],
    [.Lam, .Ha, .Mim],
    [.Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Ya, .Mim, .Shin, .Waw, .Nun],
    [.Fa, .Ya],
    [.Mim, .Seen, .Alif, .Kaf, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Ya]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 67 ∧ verseTotal .Arabic v0_127 = 3284 := ⟨rfl, rfl⟩

/-- 20:129 (Pym 35, 1412). -/
def v0_128 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Seen, .Ba, .Qaf, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Kaf, .Alif, .Nun],
    [.Lam, .Zay, .Alif, .Mim, .Alif],
    [.Waw, .Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 35 ∧ verseTotal .Arabic v0_128 = 1412 := ⟨rfl, rfl⟩

/-- 20:130 (Pym 85, 5652). -/
def v0_129 : VerseOf .Arabic := [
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
    [.Ghain, .Ra, .Waw, .Ba, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Nun, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Seen, .Ba, .Hha],
    [.Waw, .Alif, .Tta, .Ra, .Alif, .Fa],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Lam, .Ain, .Lam, .Kaf],
    [.Ta, .Ra, .Dad, .Ya]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 85 ∧ verseTotal .Arabic v0_129 = 5652 := ⟨rfl, rfl⟩

/-- 20:131 (Pym 75, 4077). -/
def v0_130 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Dal, .Nun],
    [.Ain, .Ya, .Nun, .Ya, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Mim, .Ta, .Ain, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Zay, .Ha, .Ra, .Ha],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Lam, .Nun, .Fa, .Ta, .Nun, .Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Waw, .Ra, .Zay, .Qaf],
    [.Ra, .Ba, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Ba, .Qaf, .Ya]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 75 ∧ verseTotal .Arabic v0_130 = 4077 := ⟨rfl, rfl⟩

/-- 20:132 (Pym 59, 2662). -/
def v0_131 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Ra],
    [.Alif, .Ha, .Lam, .Kaf],
    [.Ba, .Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Sad, .Tta, .Ba, .Ra],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Lam, .Alif],
    [.Nun, .Seen, .Alif, .Lam, .Kaf],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Nun, .Hha, .Nun],
    [.Nun, .Ra, .Zay, .Qaf, .Kaf],
    [.Waw, .Alif, .Lam, .Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Lam, .Lam, .Ta, .Qaf, .Waw, .Ya]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 59 ∧ verseTotal .Arabic v0_131 = 2662 := ⟨rfl, rfl⟩

/-- 20:133 (Pym 53, 2406). -/
def v0_132 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Ba, .Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ta, .Alif, .Ta, .Ha, .Mim],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Hha, .Fa],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 53 ∧ verseTotal .Arabic v0_132 = 2406 := ⟨rfl, rfl⟩

/-- 20:134 (Pym 79, 5576). -/
def v0_133 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Lam, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Fa, .Nun, .Ta, .Ba, .Ain],
    [.Alif, .Ya, .Alif, .Ta, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Nun, .Dhal, .Lam],
    [.Waw, .Nun, .Kha, .Zay, .Ya]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 79 ∧ verseTotal .Arabic v0_133 = 5576 := ⟨rfl, rfl⟩

/-- 20:135 (Pym 50, 3573). -/
def v0_134 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Kaf, .Lam],
    [.Mim, .Ta, .Ra, .Ba, .Sad],
    [.Fa, .Ta, .Ra, .Ba, .Sad, .Waw, .Alif],
    [.Fa, .Seen, .Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Sad, .Ra, .Alif, .Tta],
    [.Alif, .Lam, .Seen, .Waw, .Ya],
    [.Waw, .Mim, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Ya]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 50 ∧ verseTotal .Arabic v0_134 = 3573 := ⟨rfl, rfl⟩
