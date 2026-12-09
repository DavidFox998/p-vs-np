/-!
# The Tapestry — Quran 037, part 1 of 1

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


/-- 37:1 (Pym 30, 1566). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Fa, .Alif, .Ta],
    [.Sad, .Fa, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 30 ∧ verseTotal .Arabic v0_0 = 1566 := ⟨rfl, rfl⟩

/-- 37:2 (Pym 13, 934). -/
def v0_1 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Zay, .Alif, .Jim, .Ra, .Alif, .Ta],
    [.Zay, .Jim, .Ra, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 934 := ⟨rfl, rfl⟩

/-- 37:3 (Pym 13, 1874). -/
def v0_2 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ta, .Alif, .Lam, .Ya, .Alif, .Ta],
    [.Dhal, .Kaf, .Ra, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 13 ∧ verseTotal .Arabic v0_2 = 1874 := ⟨rfl, rfl⟩

/-- 37:4 (Pym 12, 196). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Lam, .Waw, .Alif, .Hha, .Dal]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 12 ∧ verseTotal .Arabic v0_3 = 196 := ⟨rfl, rfl⟩

/-- 37:5 (Pym 35, 2814). -/
def v0_4 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Waw, .Ra, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Alif, .Ra, .Qaf]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 35 ∧ verseTotal .Arabic v0_4 = 2814 := ⟨rfl, rfl⟩

/-- 37:6 (Pym 31, 503). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Zay, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ba, .Zay, .Ya, .Nun, .Ha],
    [.Alif, .Lam, .Kaf, .Waw, .Alif, .Kaf, .Ba]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 31 ∧ verseTotal .Arabic v0_5 = 503 := ⟨rfl, rfl⟩

/-- 37:7 (Pym 18, 1750). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Hha, .Fa, .Zah, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Tta, .Alif, .Nun],
    [.Mim, .Alif, .Ra, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 18 ∧ verseTotal .Arabic v0_6 = 1750 := ⟨rfl, rfl⟩

/-- 37:8 (Pym 37, 1700). -/
def v0_7 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya],
    [.Waw, .Ya, .Qaf, .Dhal, .Fa, .Waw, .Nun],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Jim, .Alif, .Nun, .Ba]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 37 ∧ verseTotal .Arabic v0_7 = 1700 := ⟨rfl, rfl⟩

/-- 37:9 (Pym 17, 1172). -/
def v0_8 : VerseOf .Arabic := [
    [.Dal, .Hha, .Waw, .Ra, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Alif, .Sad, .Ba]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 17 ∧ verseTotal .Arabic v0_8 = 1172 := ⟨rfl, rfl⟩

/-- 37:10 (Pym 28, 3005). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Kha, .Tta, .Fa],
    [.Alif, .Lam, .Kha, .Tta, .Fa, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Ha],
    [.Shin, .Ha, .Alif, .Ba],
    [.Tha, .Alif, .Qaf, .Ba]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 28 ∧ verseTotal .Arabic v0_9 = 3005 := ⟨rfl, rfl⟩

/-- 37:11 (Pym 46, 4137). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Fa, .Ta, .Ha, .Mim],
    [.Alif, .Ha, .Mim],
    [.Alif, .Shin, .Dal],
    [.Kha, .Lam, .Qaf, .Alif],
    [.Alif, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun],
    [.Lam, .Alif, .Zay, .Ba]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 46 ∧ verseTotal .Arabic v0_10 = 4137 := ⟨rfl, rfl⟩

/-- 37:12 (Pym 13, 1439). -/
def v0_11 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ain, .Jim, .Ba, .Ta],
    [.Waw, .Ya, .Seen, .Kha, .Ra, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 13 ∧ verseTotal .Arabic v0_11 = 1439 := ⟨rfl, rfl⟩

/-- 37:13 (Pym 17, 2652). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 17 ∧ verseTotal .Arabic v0_12 = 2652 := ⟨rfl, rfl⟩

/-- 37:14 (Pym 19, 2318). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Alif, .Ya, .Ha],
    [.Ya, .Seen, .Ta, .Seen, .Kha, .Ra, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 19 ∧ verseTotal .Arabic v0_13 = 2318 := ⟨rfl, rfl⟩

/-- 37:15 (Pym 21, 1303). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 21 ∧ verseTotal .Arabic v0_14 = 1303 := ⟨rfl, rfl⟩

/-- 37:16 (Pym 35, 3650). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Alif, .Dhal, .Alif],
    [.Mim, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Waw, .Ain, .Zah, .Alif, .Mim, .Alif],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Ba, .Ain, .Waw, .Tha, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 35 ∧ verseTotal .Arabic v0_15 = 3650 := ⟨rfl, rfl⟩

/-- 37:17 (Pym 15, 192). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Waw, .Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 15 ∧ verseTotal .Arabic v0_16 = 192 := ⟨rfl, rfl⟩

/-- 37:18 (Pym 16, 1648). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Nun, .Ain, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Dal, .Alif, .Kha, .Ra, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 16 ∧ verseTotal .Arabic v0_17 = 1648 := ⟨rfl, rfl⟩

/-- 37:19 (Pym 28, 2469). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ha, .Ya],
    [.Zay, .Jim, .Ra, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 28 ∧ verseTotal .Arabic v0_18 = 2469 := ⟨rfl, rfl⟩

/-- 37:20 (Pym 24, 1109). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 24 ∧ verseTotal .Arabic v0_19 = 1109 := ⟨rfl, rfl⟩

/-- 37:21 (Pym 27, 3429). -/
def v0_20 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 27 ∧ verseTotal .Arabic v0_20 = 3429 := ⟨rfl, rfl⟩

/-- 37:22 (Pym 38, 2620). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Hha, .Shin, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 38 ∧ verseTotal .Arabic v0_21 = 2620 := ⟨rfl, rfl⟩

/-- 37:23 (Pym 29, 790). -/
def v0_22 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Ha, .Dal, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 29 ∧ verseTotal .Arabic v0_22 = 790 := ⟨rfl, rfl⟩

/-- 37:24 (Pym 17, 535). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Fa, .Waw, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Seen, .Ya, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 17 ∧ verseTotal .Arabic v0_23 = 535 := ⟨rfl, rfl⟩

/-- 37:25 (Pym 14, 959). -/
def v0_24 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Nun, .Alif, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 14 ∧ verseTotal .Arabic v0_24 = 959 := ⟨rfl, rfl⟩

/-- 37:26 (Pym 17, 850). -/
def v0_25 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Mim, .Seen, .Ta, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 17 ∧ verseTotal .Arabic v0_25 = 850 := ⟨rfl, rfl⟩

/-- 37:27 (Pym 24, 2596). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ba, .Lam],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 24 ∧ verseTotal .Arabic v0_26 = 2596 := ⟨rfl, rfl⟩

/-- 37:28 (Pym 28, 1928). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Alif, .Ta, .Waw, .Nun, .Nun, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 28 ∧ verseTotal .Arabic v0_27 = 1928 := ⟨rfl, rfl⟩

/-- 37:29 (Pym 21, 919). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 21 ∧ verseTotal .Arabic v0_28 = 919 := ⟨rfl, rfl⟩

/-- 37:30 (Pym 36, 2368). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Ba, .Lam],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Tta, .Alif, .Ghain, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 36 ∧ verseTotal .Arabic v0_29 = 2368 := ⟨rfl, rfl⟩

/-- 37:31 (Pym 25, 1687). -/
def v0_30 : VerseOf .Arabic := [
    [.Fa, .Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Qaf, .Waw, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Lam, .Dhal, .Alif, .Ya, .Qaf, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 25 ∧ verseTotal .Arabic v0_30 = 1687 := ⟨rfl, rfl⟩

/-- 37:32 (Pym 20, 2398). -/
def v0_31 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ghain, .Waw, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ghain, .Alif, .Waw, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 20 ∧ verseTotal .Arabic v0_31 = 2398 := ⟨rfl, rfl⟩

/-- 37:33 (Pym 25, 2852). -/
def v0_32 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Shin, .Ta, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 25 ∧ verseTotal .Arabic v0_32 = 2852 := ⟨rfl, rfl⟩

/-- 37:34 (Pym 20, 1428). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Fa, .Ain, .Lam],
    [.Ba, .Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 20 ∧ verseTotal .Arabic v0_33 = 1428 := ⟨rfl, rfl⟩

/-- 37:35 (Pym 38, 2004). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 38 ∧ verseTotal .Arabic v0_34 = 2004 := ⟨rfl, rfl⟩

/-- 37:36 (Pym 33, 2164). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Ya, .Nun, .Alif],
    [.Lam, .Ta, .Alif, .Ra, .Kaf, .Waw],
    [.Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Lam, .Shin, .Alif, .Ain, .Ra],
    [.Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 33 ∧ verseTotal .Arabic v0_35 = 2164 := ⟨rfl, rfl⟩

/-- 37:37 (Pym 22, 799). -/
def v0_36 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Sad, .Dal, .Qaf],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 22 ∧ verseTotal .Arabic v0_36 = 799 := ⟨rfl, rfl⟩

/-- 37:38 (Pym 22, 1874). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Dhal, .Alif, .Ya, .Qaf, .Waw],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 22 ∧ verseTotal .Arabic v0_37 = 1874 := ⟨rfl, rfl⟩

/-- 37:39 (Pym 23, 1692). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 23 ∧ verseTotal .Arabic v0_38 = 1692 := ⟨rfl, rfl⟩

/-- 37:40 (Pym 19, 1026). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 19 ∧ verseTotal .Arabic v0_39 = 1026 := ⟨rfl, rfl⟩

/-- 37:41 (Pym 16, 635). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ra, .Zay, .Qaf],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 16 ∧ verseTotal .Arabic v0_40 = 635 := ⟨rfl, rfl⟩

/-- 37:42 (Pym 14, 519). -/
def v0_41 : VerseOf .Arabic := [
    [.Fa, .Waw, .Alif, .Kaf, .Ha],
    [.Waw, .Ha, .Mim],
    [.Mim, .Kaf, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 14 ∧ verseTotal .Arabic v0_41 = 519 := ⟨rfl, rfl⟩

/-- 37:43 (Pym 12, 745). -/
def v0_42 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 12 ∧ verseTotal .Arabic v0_42 = 745 := ⟨rfl, rfl⟩

/-- 37:44 (Pym 14, 1203). -/
def v0_43 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Seen, .Ra, .Ra],
    [.Mim, .Ta, .Qaf, .Alif, .Ba, .Lam, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 14 ∧ verseTotal .Arabic v0_43 = 1203 := ⟨rfl, rfl⟩

/-- 37:45 (Pym 19, 598). -/
def v0_44 : VerseOf .Arabic := [
    [.Ya, .Tta, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Kaf, .Alif, .Seen],
    [.Mim, .Nun],
    [.Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 19 ∧ verseTotal .Arabic v0_44 = 598 := ⟨rfl, rfl⟩

/-- 37:46 (Pym 16, 2172). -/
def v0_45 : VerseOf .Arabic := [
    [.Ba, .Ya, .Dad, .Alif, .Alif],
    [.Lam, .Dhal, .Ha],
    [.Lam, .Lam, .Shin, .Alif, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 16 ∧ verseTotal .Arabic v0_45 = 2172 := ⟨rfl, rfl⟩

/-- 37:47 (Pym 24, 1574). -/
def v0_46 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ghain, .Waw, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ain, .Nun, .Ha, .Alif],
    [.Ya, .Nun, .Zay, .Fa, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 24 ∧ verseTotal .Arabic v0_46 = 1574 := ⟨rfl, rfl⟩

/-- 37:48 (Pym 20, 1417). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Ain, .Nun, .Dal, .Ha, .Mim],
    [.Qaf, .Alif, .Sad, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Tta, .Ra, .Fa],
    [.Ain, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 20 ∧ verseTotal .Arabic v0_47 = 1417 := ⟨rfl, rfl⟩

/-- 37:49 (Pym 13, 1104). -/
def v0_48 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun, .Ha, .Nun],
    [.Ba, .Ya, .Dad],
    [.Mim, .Kaf, .Nun, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 13 ∧ verseTotal .Arabic v0_48 = 1104 := ⟨rfl, rfl⟩

/-- 37:50 (Pym 24, 2670). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Alif, .Qaf, .Ba, .Lam],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 24 ∧ verseTotal .Arabic v0_49 = 2670 := ⟨rfl, rfl⟩

/-- 37:51 (Pym 23, 939). -/
def v0_50 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Alif, .Ya, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Ya],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ya],
    [.Qaf, .Ra, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 23 ∧ verseTotal .Arabic v0_50 = 939 := ⟨rfl, rfl⟩

/-- 37:52 (Pym 19, 663). -/
def v0_51 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Alif, .Nun, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Sad, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 19 ∧ verseTotal .Arabic v0_51 = 663 := ⟨rfl, rfl⟩

/-- 37:53 (Pym 34, 3136). -/
def v0_52 : VerseOf .Arabic := [
    [.Alif, .Alif, .Dhal, .Alif],
    [.Mim, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Waw, .Ain, .Zah, .Alif, .Mim, .Alif],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Dal, .Ya, .Nun, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 34 ∧ verseTotal .Arabic v0_52 = 3136 := ⟨rfl, rfl⟩

/-- 37:54 (Pym 15, 862). -/
def v0_53 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Tta, .Lam, .Ain, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 15 ∧ verseTotal .Arabic v0_53 = 862 := ⟨rfl, rfl⟩

/-- 37:55 (Pym 21, 726). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Alif, .Tta, .Lam, .Ain],
    [.Fa, .Ra, .Alif, .Ha],
    [.Fa, .Ya],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 21 ∧ verseTotal .Arabic v0_54 = 726 := ⟨rfl, rfl⟩

/-- 37:56 (Pym 19, 1766). -/
def v0_55 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Dal, .Ta],
    [.Lam, .Ta, .Ra, .Dal, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 19 ∧ verseTotal .Arabic v0_55 = 1766 := ⟨rfl, rfl⟩

/-- 37:57 (Pym 26, 2179). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Ra, .Ba, .Ya],
    [.Lam, .Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Dad, .Ra, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 26 ∧ verseTotal .Arabic v0_56 = 2179 := ⟨rfl, rfl⟩

/-- 37:58 (Pym 13, 742). -/
def v0_57 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Ya, .Ta, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 13 ∧ verseTotal .Arabic v0_57 = 742 := ⟨rfl, rfl⟩

/-- 37:59 (Pym 28, 2036). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Waw, .Ta, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Ain, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 28 ∧ verseTotal .Arabic v0_58 = 2036 := ⟨rfl, rfl⟩

/-- 37:60 (Pym 19, 1973). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 19 ∧ verseTotal .Arabic v0_59 = 1973 := ⟨rfl, rfl⟩

/-- 37:61 (Pym 21, 1794). -/
def v0_60 : VerseOf .Arabic := [
    [.Lam, .Mim, .Tha, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Lam, .Ya, .Ain, .Mim, .Lam],
    [.Alif, .Lam, .Ain, .Alif, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 21 ∧ verseTotal .Arabic v0_60 = 1794 := ⟨rfl, rfl⟩

/-- 37:62 (Pym 23, 2382). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Lam, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Nun, .Zay, .Lam, .Alif],
    [.Alif, .Mim],
    [.Shin, .Jim, .Ra, .Ha],
    [.Alif, .Lam, .Zay, .Qaf, .Waw, .Mim]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 23 ∧ verseTotal .Arabic v0_61 = 2382 := ⟨rfl, rfl⟩

/-- 37:63 (Pym 22, 1838). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 22 ∧ verseTotal .Arabic v0_62 = 1838 := ⟨rfl, rfl⟩

/-- 37:64 (Pym 23, 2071). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Alif],
    [.Shin, .Jim, .Ra, .Ha],
    [.Ta, .Kha, .Ra, .Jim],
    [.Fa, .Ya],
    [.Alif, .Sad, .Lam],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 23 ∧ verseTotal .Arabic v0_63 = 2071 := ⟨rfl, rfl⟩

/-- 37:65 (Pym 21, 869). -/
def v0_64 : VerseOf .Arabic := [
    [.Tta, .Lam, .Ain, .Ha, .Alif],
    [.Kaf, .Alif, .Nun, .Ha],
    [.Ra, .Alif, .Waw, .Seen],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 21 ∧ verseTotal .Arabic v0_64 = 869 := ⟨rfl, rfl⟩

/-- 37:66 (Pym 32, 820). -/
def v0_65 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Mim, .Alif, .Lam, .Ya, .Waw, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Lam, .Ba, .Tta, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 32 ∧ verseTotal .Arabic v0_65 = 820 := ⟨rfl, rfl⟩

/-- 37:67 (Pym 23, 1309). -/
def v0_66 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Lam, .Shin, .Waw, .Ba, .Alif],
    [.Mim, .Nun],
    [.Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 23 ∧ verseTotal .Arabic v0_66 = 1309 := ⟨rfl, rfl⟩

/-- 37:68 (Pym 20, 1112). -/
def v0_67 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun],
    [.Mim, .Ra, .Jim, .Ain, .Ha, .Mim],
    [.Lam, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 20 ∧ verseTotal .Arabic v0_67 = 1112 := ⟨rfl, rfl⟩

/-- 37:69 (Pym 20, 1155). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Fa, .Waw, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Ha, .Mim],
    [.Dad, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 20 ∧ verseTotal .Arabic v0_68 = 1155 := ⟨rfl, rfl⟩

/-- 37:70 (Pym 18, 1323). -/
def v0_69 : VerseOf .Arabic := [
    [.Fa, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra, .Ha, .Mim],
    [.Ya, .Ha, .Ra, .Ain, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 18 ∧ verseTotal .Arabic v0_69 = 1323 := ⟨rfl, rfl⟩

/-- 37:71 (Pym 22, 1996). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Dad, .Lam],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 22 ∧ verseTotal .Arabic v0_70 = 1996 := ⟨rfl, rfl⟩

/-- 37:72 (Pym 20, 1667). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Mim],
    [.Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 20 ∧ verseTotal .Arabic v0_71 = 1667 := ⟨rfl, rfl⟩

/-- 37:73 (Pym 24, 2671). -/
def v0_72 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 24 ∧ verseTotal .Arabic v0_72 = 2671 := ⟨rfl, rfl⟩

/-- 37:74 (Pym 19, 1026). -/
def v0_73 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 19 ∧ verseTotal .Arabic v0_73 = 1026 := ⟨rfl, rfl⟩

/-- 37:75 (Pym 26, 723). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Nun, .Alif, .Dal, .Alif, .Nun, .Alif],
    [.Nun, .Waw, .Hha],
    [.Fa, .Lam, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Ya, .Ba, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 26 ∧ verseTotal .Arabic v0_74 = 723 := ⟨rfl, rfl⟩

/-- 37:76 (Pym 25, 1566). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 25 ∧ verseTotal .Arabic v0_75 = 1566 := ⟨rfl, rfl⟩

/-- 37:77 (Pym 20, 1714). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Dhal, .Ra, .Ya, .Ta, .Ha],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ba, .Alif, .Qaf, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 20 ∧ verseTotal .Arabic v0_76 = 1714 := ⟨rfl, rfl⟩

/-- 37:78 (Pym 19, 1774). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 19 ∧ verseTotal .Arabic v0_77 = 1774 := ⟨rfl, rfl⟩

/-- 37:79 (Pym 20, 627). -/
def v0_78 : VerseOf .Arabic := [
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Nun, .Waw, .Hha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 20 ∧ verseTotal .Arabic v0_78 = 627 := ⟨rfl, rfl⟩

/-- 37:80 (Pym 19, 1141). -/
def v0_79 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 19 ∧ verseTotal .Arabic v0_79 = 1141 := ⟨rfl, rfl⟩

/-- 37:81 (Pym 19, 501). -/
def v0_80 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 19 ∧ verseTotal .Arabic v0_80 = 501 := ⟨rfl, rfl⟩

/-- 37:82 (Pym 15, 2784). -/
def v0_81 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 15 ∧ verseTotal .Arabic v0_81 = 2784 := ⟨rfl, rfl⟩

/-- 37:83 (Pym 18, 1221). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Shin, .Ya, .Ain, .Ta, .Ha],
    [.Lam, .Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 18 ∧ verseTotal .Arabic v0_82 = 1221 := ⟨rfl, rfl⟩

/-- 37:84 (Pym 16, 1187). -/
def v0_83 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif],
    [.Ra, .Ba, .Ha],
    [.Ba, .Qaf, .Lam, .Ba],
    [.Seen, .Lam, .Ya, .Mim]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 16 ∧ verseTotal .Arabic v0_83 = 1187 := ⟨rfl, rfl⟩

/-- 37:85 (Pym 25, 2311). -/
def v0_84 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Waw, .Qaf, .Waw, .Mim, .Ha],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 25 ∧ verseTotal .Arabic v0_84 = 2311 := ⟨rfl, rfl⟩

/-- 37:86 (Pym 22, 949). -/
def v0_85 : VerseOf .Arabic := [
    [.Alif, .Ya, .Fa, .Kaf, .Alif],
    [.Alif, .Lam, .Ha, .Ha],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ra, .Ya, .Dal, .Waw, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 22 ∧ verseTotal .Arabic v0_85 = 949 := ⟨rfl, rfl⟩

/-- 37:87 (Pym 18, 1567). -/
def v0_86 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Zah, .Nun, .Kaf, .Mim],
    [.Ba, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 18 ∧ verseTotal .Arabic v0_86 = 1567 := ⟨rfl, rfl⟩

/-- 37:88 (Pym 16, 2605). -/
def v0_87 : VerseOf .Arabic := [
    [.Fa, .Nun, .Zah, .Ra],
    [.Nun, .Zah, .Ra, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Mim]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 16 ∧ verseTotal .Arabic v0_87 = 2605 := ⟨rfl, rfl⟩

/-- 37:89 (Pym 11, 482). -/
def v0_88 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Seen, .Qaf, .Ya, .Mim]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 11 ∧ verseTotal .Arabic v0_88 = 482 := ⟨rfl, rfl⟩

/-- 37:90 (Pym 15, 954). -/
def v0_89 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Mim, .Dal, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 15 ∧ verseTotal .Arabic v0_89 = 954 := ⟨rfl, rfl⟩

/-- 37:91 (Pym 26, 2553). -/
def v0_90 : VerseOf .Arabic := [
    [.Fa, .Ra, .Alif, .Ghain],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Ta, .Ha, .Mim],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 26 ∧ verseTotal .Arabic v0_90 = 2553 := ⟨rfl, rfl⟩

/-- 37:92 (Pym 13, 777). -/
def v0_91 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Nun, .Tta, .Qaf, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 13 ∧ verseTotal .Arabic v0_91 = 777 := ⟨rfl, rfl⟩

/-- 37:93 (Pym 20, 2582). -/
def v0_92 : VerseOf .Arabic := [
    [.Fa, .Ra, .Alif, .Ghain],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Dad, .Ra, .Ba, .Alif],
    [.Ba, .Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 20 ∧ verseTotal .Arabic v0_92 = 2582 := ⟨rfl, rfl⟩

/-- 37:94 (Pym 16, 419). -/
def v0_93 : VerseOf .Arabic := [
    [.Fa, .Alif, .Qaf, .Ba, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ya, .Zay, .Fa, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 16 ∧ verseTotal .Arabic v0_93 = 419 := ⟨rfl, rfl⟩

/-- 37:95 (Pym 18, 1619). -/
def v0_94 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ta, .Nun, .Hha, .Ta, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 18 ∧ verseTotal .Arabic v0_94 = 1619 := ⟨rfl, rfl⟩

/-- 37:96 (Pym 19, 1505). -/
def v0_95 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 19 ∧ verseTotal .Arabic v0_95 = 1505 := ⟨rfl, rfl⟩

/-- 37:97 (Pym 32, 751). -/
def v0_96 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Nun, .Waw, .Alif],
    [.Lam, .Ha],
    [.Ba, .Nun, .Ya, .Alif, .Nun, .Alif],
    [.Fa, .Alif, .Lam, .Qaf, .Waw, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 32 ∧ verseTotal .Arabic v0_96 = 751 := ⟨rfl, rfl⟩

/-- 37:98 (Pym 29, 876). -/
def v0_97 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Alif, .Dal, .Waw, .Alif],
    [.Ba, .Ha],
    [.Kaf, .Ya, .Dal, .Alif],
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Seen, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 29 ∧ verseTotal .Arabic v0_97 = 876 := ⟨rfl, rfl⟩

/-- 37:99 (Pym 23, 1298). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Dhal, .Alif, .Ha, .Ba],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Seen, .Ya, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 23 ∧ verseTotal .Arabic v0_98 = 1298 := ⟨rfl, rfl⟩

/-- 37:100 (Pym 16, 559). -/
def v0_99 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Ha, .Ba],
    [.Lam, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 16 ∧ verseTotal .Arabic v0_99 = 559 := ⟨rfl, rfl⟩

/-- 37:101 (Pym 16, 1799). -/
def v0_100 : VerseOf .Arabic := [
    [.Fa, .Ba, .Shin, .Ra, .Nun, .Alif, .Ha],
    [.Ba, .Ghain, .Lam, .Alif, .Mim],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 16 ∧ verseTotal .Arabic v0_100 = 1799 := ⟨rfl, rfl⟩

/-- 37:102 (Pym 100, 8405). -/
def v0_101 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Mim, .Ain, .Ha],
    [.Alif, .Lam, .Seen, .Ain, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Dhal, .Ba, .Hha, .Kaf],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ta, .Ra, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Alif, .Fa, .Ain, .Lam],
    [.Mim, .Alif],
    [.Ta, .Waw, .Mim, .Ra],
    [.Seen, .Ta, .Jim, .Dal, .Nun, .Ya],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 100 ∧ verseTotal .Arabic v0_101 = 8405 := ⟨rfl, rfl⟩

/-- 37:103 (Pym 19, 849). -/
def v0_102 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Seen, .Lam, .Mim, .Alif],
    [.Waw, .Ta, .Lam, .Ha],
    [.Lam, .Lam, .Jim, .Ba, .Ya, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 19 ∧ verseTotal .Arabic v0_102 = 849 := ⟨rfl, rfl⟩

/-- 37:104 (Pym 19, 448). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Nun],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 19 ∧ verseTotal .Arabic v0_103 = 448 := ⟨rfl, rfl⟩

/-- 37:105 (Pym 31, 2087). -/
def v0_104 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Sad, .Dal, .Qaf, .Ta],
    [.Alif, .Lam, .Ra, .Waw, .Ya, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 31 ∧ verseTotal .Arabic v0_104 = 2087 := ⟨rfl, rfl⟩

/-- 37:106 (Pym 20, 996). -/
def v0_105 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 20 ∧ verseTotal .Arabic v0_105 = 996 := ⟨rfl, rfl⟩

/-- 37:107 (Pym 15, 1888). -/
def v0_106 : VerseOf .Arabic := [
    [.Waw, .Fa, .Dal, .Ya, .Nun, .Alif, .Ha],
    [.Ba, .Dhal, .Ba, .Hha],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 15 ∧ verseTotal .Arabic v0_106 = 1888 := ⟨rfl, rfl⟩

/-- 37:108 (Pym 19, 1774). -/
def v0_107 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 19 ∧ verseTotal .Arabic v0_107 = 1774 := ⟨rfl, rfl⟩

/-- 37:109 (Pym 14, 500). -/
def v0_108 : VerseOf .Arabic := [
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 14 ∧ verseTotal .Arabic v0_108 = 500 := ⟨rfl, rfl⟩

/-- 37:110 (Pym 16, 1089). -/
def v0_109 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 16 ∧ verseTotal .Arabic v0_109 = 1089 := ⟨rfl, rfl⟩

/-- 37:111 (Pym 19, 501). -/
def v0_110 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 19 ∧ verseTotal .Arabic v0_110 = 501 := ⟨rfl, rfl⟩

/-- 37:112 (Pym 27, 1109). -/
def v0_111 : VerseOf .Arabic := [
    [.Waw, .Ba, .Shin, .Ra, .Nun, .Alif, .Ha],
    [.Ba, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Nun, .Ba, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 27 ∧ verseTotal .Arabic v0_111 = 1109 := ⟨rfl, rfl⟩

/-- 37:113 (Pym 48, 3595). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Ba, .Alif, .Ra, .Kaf, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ta, .Ha, .Mim, .Alif],
    [.Mim, .Hha, .Seen, .Nun],
    [.Waw, .Zah, .Alif, .Lam, .Mim],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 48 ∧ verseTotal .Arabic v0_112 = 3595 := ⟨rfl, rfl⟩

/-- 37:114 (Pym 21, 775). -/
def v0_113 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Mim, .Nun, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 21 ∧ verseTotal .Arabic v0_113 = 775 := ⟨rfl, rfl⟩

/-- 37:115 (Pym 29, 1758). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha, .Mim, .Alif],
    [.Waw, .Qaf, .Waw, .Mim, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 29 ∧ verseTotal .Arabic v0_114 = 1758 := ⟨rfl, rfl⟩

/-- 37:116 (Pym 24, 1769). -/
def v0_115 : VerseOf .Arabic := [
    [.Waw, .Nun, .Sad, .Ra, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Ya, .Nun]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 24 ∧ verseTotal .Arabic v0_115 = 1769 := ⟨rfl, rfl⟩

/-- 37:117 (Pym 23, 1561). -/
def v0_116 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Ba, .Ya, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 23 ∧ verseTotal .Arabic v0_116 = 1561 := ⟨rfl, rfl⟩

/-- 37:118 (Pym 23, 1134). -/
def v0_117 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dal, .Ya, .Nun, .Alif, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Sad, .Ra, .Alif, .Tta],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 23 ∧ verseTotal .Arabic v0_117 = 1134 := ⟨rfl, rfl⟩

/-- 37:119 (Pym 21, 1815). -/
def v0_118 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 21 ∧ verseTotal .Arabic v0_118 = 1815 := ⟨rfl, rfl⟩

/-- 37:120 (Pym 17, 625). -/
def v0_119 : VerseOf .Arabic := [
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 17 ∧ verseTotal .Arabic v0_119 = 625 := ⟨rfl, rfl⟩

/-- 37:121 (Pym 19, 1141). -/
def v0_120 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 19 ∧ verseTotal .Arabic v0_120 = 1141 := ⟨rfl, rfl⟩

/-- 37:122 (Pym 21, 542). -/
def v0_121 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 21 ∧ verseTotal .Arabic v0_121 = 542 := ⟨rfl, rfl⟩

/-- 37:123 (Pym 19, 700). -/
def v0_122 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Ya, .Alif, .Seen],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 19 ∧ verseTotal .Arabic v0_122 = 700 := ⟨rfl, rfl⟩

/-- 37:124 (Pym 18, 2001). -/
def v0_123 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 18 ∧ verseTotal .Arabic v0_123 = 2001 := ⟨rfl, rfl⟩

/-- 37:125 (Pym 28, 2937). -/
def v0_124 : VerseOf .Arabic := [
    [.Alif, .Ta, .Dal, .Ain, .Waw, .Nun],
    [.Ba, .Ain, .Lam, .Alif],
    [.Waw, .Ta, .Dhal, .Ra, .Waw, .Nun],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Qaf, .Ya, .Nun]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 28 ∧ verseTotal .Arabic v0_124 = 2937 := ⟨rfl, rfl⟩

/-- 37:126 (Pym 24, 738). -/
def v0_125 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ra, .Ba],
    [.Alif, .Ba, .Alif, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 24 ∧ verseTotal .Arabic v0_125 = 738 := ⟨rfl, rfl⟩

/-- 37:127 (Pym 18, 2123). -/
def v0_126 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Mim, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 18 ∧ verseTotal .Arabic v0_126 = 2123 := ⟨rfl, rfl⟩

/-- 37:128 (Pym 19, 1026). -/
def v0_127 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 19 ∧ verseTotal .Arabic v0_127 = 1026 := ⟨rfl, rfl⟩

/-- 37:129 (Pym 19, 1774). -/
def v0_128 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 19 ∧ verseTotal .Arabic v0_128 = 1774 := ⟨rfl, rfl⟩

/-- 37:130 (Pym 14, 403). -/
def v0_129 : VerseOf .Arabic := [
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam],
    [.Ya, .Alif, .Seen, .Ya, .Nun]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 14 ∧ verseTotal .Arabic v0_129 = 403 := ⟨rfl, rfl⟩

/-- 37:131 (Pym 19, 1141). -/
def v0_130 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 19 ∧ verseTotal .Arabic v0_130 = 1141 := ⟨rfl, rfl⟩

/-- 37:132 (Pym 19, 501). -/
def v0_131 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 19 ∧ verseTotal .Arabic v0_131 = 501 := ⟨rfl, rfl⟩

/-- 37:133 (Pym 18, 644). -/
def v0_132 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Waw, .Tta, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 18 ∧ verseTotal .Arabic v0_132 = 644 := ⟨rfl, rfl⟩

/-- 37:134 (Pym 19, 1041). -/
def v0_133 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 19 ∧ verseTotal .Arabic v0_133 = 1041 := ⟨rfl, rfl⟩

/-- 37:135 (Pym 18, 1503). -/
def v0_134 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Jim, .Waw, .Zay, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ghain, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 18 ∧ verseTotal .Arabic v0_134 = 1503 := ⟨rfl, rfl⟩

/-- 37:136 (Pym 14, 1727). -/
def v0_135 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Dal, .Mim, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_135_pair : verseCount .Arabic v0_135 = 14 ∧ verseTotal .Arabic v0_135 = 1727 := ⟨rfl, rfl⟩

/-- 37:137 (Pym 22, 1198). -/
def v0_136 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Mim, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Sad, .Ba, .Hha, .Ya, .Nun]
  ]
theorem v0_136_pair : verseCount .Arabic v0_136 = 22 ∧ verseTotal .Arabic v0_136 = 1198 := ⟨rfl, rfl⟩

/-- 37:138 (Pym 17, 877). -/
def v0_137 : VerseOf .Arabic := [
    [.Waw, .Ba, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_137_pair : verseCount .Arabic v0_137 = 17 ∧ verseTotal .Arabic v0_137 = 877 := ⟨rfl, rfl⟩

/-- 37:139 (Pym 18, 724). -/
def v0_138 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Waw, .Nun, .Seen],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_138_pair : verseCount .Arabic v0_138 = 18 ∧ verseTotal .Arabic v0_138 = 724 := ⟨rfl, rfl⟩

/-- 37:140 (Pym 20, 1441). -/
def v0_139 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Alif, .Ba, .Qaf],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Shin, .Hha, .Waw, .Nun]
  ]
theorem v0_139_pair : verseCount .Arabic v0_139 = 20 ∧ verseTotal .Arabic v0_139 = 1441 := ⟨rfl, rfl⟩

/-- 37:141 (Pym 19, 1370). -/
def v0_140 : VerseOf .Arabic := [
    [.Fa, .Seen, .Alif, .Ha, .Mim],
    [.Fa, .Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Dal, .Hha, .Dad, .Ya, .Nun]
  ]
theorem v0_140_pair : verseCount .Arabic v0_140 = 19 ∧ verseTotal .Arabic v0_140 = 1370 := ⟨rfl, rfl⟩

/-- 37:142 (Pym 19, 1238). -/
def v0_141 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ta, .Qaf, .Mim, .Ha],
    [.Alif, .Lam, .Hha, .Waw, .Ta],
    [.Waw, .Ha, .Waw],
    [.Mim, .Lam, .Ya, .Mim]
  ]
theorem v0_141_pair : verseCount .Arabic v0_141 = 19 ∧ verseTotal .Arabic v0_141 = 1238 := ⟨rfl, rfl⟩

/-- 37:143 (Pym 21, 565). -/
def v0_142 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Ba, .Hha, .Ya, .Nun]
  ]
theorem v0_142_pair : verseCount .Arabic v0_142 = 21 ∧ verseTotal .Arabic v0_142 = 565 := ⟨rfl, rfl⟩

/-- 37:144 (Pym 22, 1453). -/
def v0_143 : VerseOf .Arabic := [
    [.Lam, .Lam, .Ba, .Tha],
    [.Fa, .Ya],
    [.Ba, .Tta, .Nun, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_143_pair : verseCount .Arabic v0_143 = 22 ∧ verseTotal .Arabic v0_143 = 1453 := ⟨rfl, rfl⟩

/-- 37:145 (Pym 21, 1420). -/
def v0_144 : VerseOf .Arabic := [
    [.Fa, .Nun, .Ba, .Dhal, .Nun, .Alif, .Ha],
    [.Ba, .Alif, .Lam, .Ain, .Ra, .Alif, .Alif],
    [.Waw, .Ha, .Waw],
    [.Seen, .Qaf, .Ya, .Mim]
  ]
theorem v0_144_pair : verseCount .Arabic v0_144 = 21 ∧ verseTotal .Arabic v0_144 = 1420 := ⟨rfl, rfl⟩

/-- 37:146 (Pym 22, 1402). -/
def v0_145 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Shin, .Jim, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ya, .Qaf, .Tta, .Ya, .Nun]
  ]
theorem v0_145_pair : verseCount .Arabic v0_145 = 22 ∧ verseTotal .Arabic v0_145 = 1402 := ⟨rfl, rfl⟩

/-- 37:147 (Pym 26, 655). -/
def v0_146 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif, .Ya, .Ha],
    [.Alif, .Lam, .Fa],
    [.Alif, .Waw],
    [.Ya, .Zay, .Ya, .Dal, .Waw, .Nun]
  ]
theorem v0_146_pair : verseCount .Arabic v0_146 = 26 ∧ verseTotal .Arabic v0_146 = 655 := ⟨rfl, rfl⟩

/-- 37:148 (Pym 20, 973). -/
def v0_147 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Mim, .Ta, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_147_pair : verseCount .Arabic v0_147 = 20 ∧ verseTotal .Arabic v0_147 = 973 := ⟨rfl, rfl⟩

/-- 37:149 (Pym 29, 2023). -/
def v0_148 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Fa, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ba, .Nun, .Alif, .Ta],
    [.Waw, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Nun, .Waw, .Nun]
  ]
theorem v0_148_pair : verseCount .Arabic v0_148 = 29 ∧ verseTotal .Arabic v0_148 = 2023 := ⟨rfl, rfl⟩

/-- 37:150 (Pym 29, 1929). -/
def v0_149 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun, .Alif, .Tha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Shin, .Alif, .Ha, .Dal, .Waw, .Nun]
  ]
theorem v0_149_pair : verseCount .Arabic v0_149 = 29 ∧ verseTotal .Arabic v0_149 = 1929 := ⟨rfl, rfl⟩

/-- 37:151 (Pym 21, 596). -/
def v0_150 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Fa, .Kaf, .Ha, .Mim],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_150_pair : verseCount .Arabic v0_150 = 21 ∧ verseTotal .Arabic v0_150 = 596 := ⟨rfl, rfl⟩

/-- 37:152 (Pym 19, 1017). -/
def v0_151 : VerseOf .Arabic := [
    [.Waw, .Lam, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_151_pair : verseCount .Arabic v0_151 = 19 ∧ verseTotal .Arabic v0_151 = 1017 := ⟨rfl, rfl⟩

/-- 37:153 (Pym 20, 927). -/
def v0_152 : VerseOf .Arabic := [
    [.Alif, .Sad, .Tta, .Fa, .Ya],
    [.Alif, .Lam, .Ba, .Nun, .Alif, .Ta],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ba, .Nun, .Ya, .Nun]
  ]
theorem v0_152_pair : verseCount .Arabic v0_152 = 20 ∧ verseTotal .Arabic v0_152 = 927 := ⟨rfl, rfl⟩

/-- 37:154 (Pym 14, 765). -/
def v0_153 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Kaf, .Ya, .Fa],
    [.Ta, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_153_pair : verseCount .Arabic v0_153 = 14 ∧ verseTotal .Arabic v0_153 = 765 := ⟨rfl, rfl⟩

/-- 37:155 (Pym 10, 1488). -/
def v0_154 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_154_pair : verseCount .Arabic v0_154 = 10 ∧ verseTotal .Arabic v0_154 = 1488 := ⟨rfl, rfl⟩

/-- 37:156 (Pym 14, 383). -/
def v0_155 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Kaf, .Mim],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_155_pair : verseCount .Arabic v0_155 = 14 ∧ verseTotal .Arabic v0_155 = 383 := ⟨rfl, rfl⟩

/-- 37:157 (Pym 24, 1789). -/
def v0_156 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Kaf, .Ta, .Alif, .Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_156_pair : verseCount .Arabic v0_156 = 24 ∧ verseTotal .Arabic v0_156 = 1789 := ⟨rfl, rfl⟩

/-- 37:158 (Pym 47, 2452). -/
def v0_157 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Ba, .Ya, .Nun, .Ha],
    [.Waw, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Nun, .Seen, .Ba, .Alif],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Mim, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_157_pair : verseCount .Arabic v0_157 = 47 ∧ verseTotal .Arabic v0_157 = 2452 := ⟨rfl, rfl⟩

/-- 37:159 (Pym 17, 534). -/
def v0_158 : VerseOf .Arabic := [
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_158_pair : verseCount .Arabic v0_158 = 17 ∧ verseTotal .Arabic v0_158 = 534 := ⟨rfl, rfl⟩

/-- 37:160 (Pym 19, 1026). -/
def v0_159 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_159_pair : verseCount .Arabic v0_159 = 19 ∧ verseTotal .Arabic v0_159 = 1026 := ⟨rfl, rfl⟩

/-- 37:161 (Pym 14, 770). -/
def v0_160 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_160_pair : verseCount .Arabic v0_160 = 14 ∧ verseTotal .Arabic v0_160 = 770 := ⟨rfl, rfl⟩

/-- 37:162 (Pym 17, 1240). -/
def v0_161 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ba, .Fa, .Alif, .Ta, .Nun, .Ya, .Nun]
  ]
theorem v0_161_pair : verseCount .Arabic v0_161 = 17 ∧ verseTotal .Arabic v0_161 = 1240 := ⟨rfl, rfl⟩

/-- 37:163 (Pym 16, 346). -/
def v0_162 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ha, .Waw],
    [.Sad, .Alif, .Lam],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_162_pair : verseCount .Arabic v0_162 = 16 ∧ verseTotal .Arabic v0_162 = 346 := ⟨rfl, rfl⟩

/-- 37:164 (Pym 20, 572). -/
def v0_163 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ha],
    [.Mim, .Qaf, .Alif, .Mim],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_163_pair : verseCount .Arabic v0_163 = 20 ∧ verseTotal .Arabic v0_163 = 572 := ⟨rfl, rfl⟩

/-- 37:165 (Pym 15, 454). -/
def v0_164 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Nun, .Hha, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Fa, .Waw, .Nun]
  ]
theorem v0_164_pair : verseCount .Arabic v0_164 = 15 ∧ verseTotal .Arabic v0_164 = 454 := ⟨rfl, rfl⟩

/-- 37:166 (Pym 16, 393). -/
def v0_165 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Nun, .Hha, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Ba, .Hha, .Waw, .Nun]
  ]
theorem v0_165_pair : verseCount .Arabic v0_165 = 16 ∧ verseTotal .Arabic v0_165 = 393 := ⟨rfl, rfl⟩

/-- 37:167 (Pym 15, 367). -/
def v0_166 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_166_pair : verseCount .Arabic v0_166 = 15 ∧ verseTotal .Arabic v0_166 = 367 := ⟨rfl, rfl⟩

/-- 37:168 (Pym 22, 1401). -/
def v0_167 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Dhal, .Kaf, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_167_pair : verseCount .Arabic v0_167 = 22 ∧ verseTotal .Arabic v0_167 = 1401 := ⟨rfl, rfl⟩

/-- 37:169 (Pym 20, 1095). -/
def v0_168 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Nun, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_168_pair : verseCount .Arabic v0_168 = 20 ∧ verseTotal .Arabic v0_168 = 1095 := ⟨rfl, rfl⟩

/-- 37:170 (Pym 18, 826). -/
def v0_169 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_169_pair : verseCount .Arabic v0_169 = 18 ∧ verseTotal .Arabic v0_169 = 826 := ⟨rfl, rfl⟩

/-- 37:171 (Pym 29, 1822). -/
def v0_170 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Seen, .Ba, .Qaf, .Ta],
    [.Kaf, .Lam, .Mim, .Ta, .Nun, .Alif],
    [.Lam, .Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_170_pair : verseCount .Arabic v0_170 = 29 ∧ verseTotal .Arabic v0_170 = 1822 := ⟨rfl, rfl⟩

/-- 37:172 (Pym 16, 644). -/
def v0_171 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Nun, .Sad, .Waw, .Ra, .Waw, .Nun]
  ]
theorem v0_171_pair : verseCount .Arabic v0_171 = 16 ∧ verseTotal .Arabic v0_171 = 644 := ⟨rfl, rfl⟩

/-- 37:173 (Pym 19, 1360). -/
def v0_172 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Jim, .Nun, .Dal, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_172_pair : verseCount .Arabic v0_172 = 19 ∧ verseTotal .Arabic v0_172 = 1360 := ⟨rfl, rfl⟩

/-- 37:174 (Pym 14, 1167). -/
def v0_173 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_173_pair : verseCount .Arabic v0_173 = 14 ∧ verseTotal .Arabic v0_173 = 1167 := ⟨rfl, rfl⟩

/-- 37:175 (Pym 17, 928). -/
def v0_174 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ba, .Sad, .Ra, .Ha, .Mim],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_174_pair : verseCount .Arabic v0_174 = 17 ∧ verseTotal .Arabic v0_174 = 928 := ⟨rfl, rfl⟩

/-- 37:176 (Pym 17, 1536). -/
def v0_175 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ba, .Ain, .Dhal, .Alif, .Ba, .Nun, .Alif],
    [.Ya, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_175_pair : verseCount .Arabic v0_175 = 17 ∧ verseTotal .Arabic v0_175 = 1536 := ⟨rfl, rfl⟩

/-- 37:177 (Pym 30, 2709). -/
def v0_176 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Nun, .Zay, .Lam],
    [.Ba, .Seen, .Alif, .Hha, .Ta, .Ha, .Mim],
    [.Fa, .Seen, .Alif, .Alif],
    [.Sad, .Ba, .Alif, .Hha],
    [.Alif, .Lam, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_176_pair : verseCount .Arabic v0_176 = 30 ∧ verseTotal .Arabic v0_176 = 2709 := ⟨rfl, rfl⟩

/-- 37:178 (Pym 14, 1093). -/
def v0_177 : VerseOf .Arabic := [
    [.Waw, .Ta, .Waw, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_177_pair : verseCount .Arabic v0_177 = 14 ∧ verseTotal .Arabic v0_177 = 1093 := ⟨rfl, rfl⟩

/-- 37:179 (Pym 15, 883). -/
def v0_178 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ba, .Sad, .Ra],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_178_pair : verseCount .Arabic v0_178 = 15 ∧ verseTotal .Arabic v0_178 = 883 := ⟨rfl, rfl⟩

/-- 37:180 (Pym 23, 1005). -/
def v0_179 : VerseOf .Arabic := [
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_179_pair : verseCount .Arabic v0_179 = 23 ∧ verseTotal .Arabic v0_179 = 1005 := ⟨rfl, rfl⟩

/-- 37:181 (Pym 16, 668). -/
def v0_180 : VerseOf .Arabic := [
    [.Waw, .Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_180_pair : verseCount .Arabic v0_180 = 16 ∧ verseTotal .Arabic v0_180 = 668 := ⟨rfl, rfl⟩

/-- 37:182 (Pym 19, 588). -/
def v0_181 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_181_pair : verseCount .Arabic v0_181 = 19 ∧ verseTotal .Arabic v0_181 = 588 := ⟨rfl, rfl⟩
