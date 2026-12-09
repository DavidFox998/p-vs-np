/-!
# The Tapestry — Quran 023, part 1 of 1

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


/-- 23:1 (Pym 33, 1232). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Qaf, .Dal],
    [.Alif, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 33 ∧ verseTotal .Arabic v0_0 = 1232 := ⟨rfl, rfl⟩

/-- 23:2 (Pym 21, 2519). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Sad, .Lam, .Alif, .Ta, .Ha, .Mim],
    [.Kha, .Alif, .Shin, .Ain, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 21 ∧ verseTotal .Arabic v0_1 = 2519 := ⟨rfl, rfl⟩

/-- 23:3 (Pym 21, 3195). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Lam, .Ghain, .Waw],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 21 ∧ verseTotal .Arabic v0_2 = 3195 := ⟨rfl, rfl⟩

/-- 23:4 (Pym 20, 1172). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Lam, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Fa, .Alif, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 20 ∧ verseTotal .Arabic v0_3 = 1172 := ⟨rfl, rfl⟩

/-- 23:5 (Pym 21, 2251). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Lam, .Fa, .Ra, .Waw, .Jim, .Ha, .Mim],
    [.Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 21 ∧ verseTotal .Arabic v0_4 = 2251 := ⟨rfl, rfl⟩

/-- 23:6 (Pym 42, 2452). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Alif, .Waw],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Lam, .Waw, .Mim, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 42 ∧ verseTotal .Arabic v0_5 = 2452 := ⟨rfl, rfl⟩

/-- 23:7 (Pym 30, 2895). -/
def v0_6 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Alif, .Ba, .Ta, .Ghain, .Ya],
    [.Waw, .Ra, .Alif, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ain, .Alif, .Dal, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 30 ∧ verseTotal .Arabic v0_6 = 2895 := ⟨rfl, rfl⟩

/-- 23:8 (Pym 28, 1867). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Lam, .Alif, .Mim, .Alif, .Nun, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Ain, .Ha, .Dal, .Ha, .Mim],
    [.Ra, .Alif, .Ain, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 28 ∧ verseTotal .Arabic v0_7 = 1867 := ⟨rfl, rfl⟩

/-- 23:9 (Pym 25, 2579). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Sad, .Lam, .Waw, .Alif, .Ta, .Ha, .Mim],
    [.Ya, .Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 25 ∧ verseTotal .Arabic v0_8 = 2579 := ⟨rfl, rfl⟩

/-- 23:10 (Pym 15, 906). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Waw, .Alif, .Ra, .Tha, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 15 ∧ verseTotal .Arabic v0_9 = 906 := ⟨rfl, rfl⟩

/-- 23:11 (Pym 29, 2770). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ra, .Tha, .Waw, .Nun],
    [.Alif, .Lam, .Fa, .Ra, .Dal, .Waw, .Seen],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 29 ∧ verseTotal .Arabic v0_10 = 2770 := ⟨rfl, rfl⟩

/-- 23:12 (Pym 28, 1489). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Seen, .Lam, .Alif, .Lam, .Ha],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 28 ∧ verseTotal .Arabic v0_11 = 1489 := ⟨rfl, rfl⟩

/-- 23:13 (Pym 22, 1554). -/
def v0_12 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Nun, .Tta, .Fa, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Ra, .Alif, .Ra],
    [.Mim, .Kaf, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 22 ∧ verseTotal .Arabic v0_12 = 1554 := ⟨rfl, rfl⟩

/-- 23:14 (Pym 104, 13920). -/
def v0_13 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Nun, .Tta, .Fa, .Ha],
    [.Ain, .Lam, .Qaf, .Ha],
    [.Fa, .Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Qaf, .Ha],
    [.Mim, .Dad, .Ghain, .Ha],
    [.Fa, .Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Dad, .Ghain, .Ha],
    [.Ain, .Zah, .Alif, .Mim, .Alif],
    [.Fa, .Kaf, .Seen, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Ain, .Zah, .Alif, .Mim],
    [.Lam, .Hha, .Mim, .Alif],
    [.Tha, .Mim],
    [.Alif, .Nun, .Shin, .Alif, .Nun, .Alif, .Ha],
    [.Kha, .Lam, .Qaf, .Alif],
    [.Alif, .Kha, .Ra],
    [.Fa, .Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Qaf, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 104 ∧ verseTotal .Arabic v0_13 = 13920 := ⟨rfl, rfl⟩

/-- 23:15 (Pym 18, 2013). -/
def v0_14 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Ya, .Ta, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 18 ∧ verseTotal .Arabic v0_14 = 2013 := ⟨rfl, rfl⟩

/-- 23:16 (Pym 22, 1922). -/
def v0_15 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ta, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 22 ∧ verseTotal .Arabic v0_15 = 1922 := ⟨rfl, rfl⟩

/-- 23:17 (Pym 41, 3789). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Fa, .Waw, .Qaf, .Kaf, .Mim],
    [.Seen, .Ba, .Ain],
    [.Tta, .Ra, .Alif, .Ya, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 41 ∧ verseTotal .Arabic v0_16 = 3789 := ⟨rfl, rfl⟩

/-- 23:18 (Pym 56, 3329). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Ba, .Qaf, .Dal, .Ra],
    [.Fa, .Alif, .Seen, .Kaf, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Dhal, .Ha, .Alif, .Ba],
    [.Ba, .Ha],
    [.Lam, .Qaf, .Alif, .Dal, .Ra, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 56 ∧ verseTotal .Arabic v0_17 = 3329 := ⟨rfl, rfl⟩

/-- 23:19 (Pym 56, 3586). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Shin, .Alif, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Jim, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Nun, .Kha, .Ya, .Lam],
    [.Waw, .Alif, .Ain, .Nun, .Alif, .Ba],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Waw, .Alif, .Kaf, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 56 ∧ verseTotal .Arabic v0_18 = 3586 := ⟨rfl, rfl⟩

/-- 23:20 (Pym 40, 4357). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Shin, .Jim, .Ra, .Ha],
    [.Ta, .Kha, .Ra, .Jim],
    [.Mim, .Nun],
    [.Tta, .Waw, .Ra],
    [.Seen, .Ya, .Nun, .Alif, .Alif],
    [.Ta, .Nun, .Ba, .Ta],
    [.Ba, .Alif, .Lam, .Dal, .Ha, .Nun],
    [.Waw, .Sad, .Ba, .Ghain],
    [.Lam, .Lam, .Alif, .Kaf, .Lam, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 40 ∧ verseTotal .Arabic v0_19 = 4357 := ⟨rfl, rfl⟩

/-- 23:21 (Pym 66, 3038). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Lam, .Ain, .Ba, .Ra, .Ha],
    [.Nun, .Seen, .Qaf, .Ya, .Kaf, .Mim],
    [.Mim, .Mim, .Alif],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun, .Alif, .Fa, .Ain],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 66 ∧ verseTotal .Arabic v0_20 = 3038 := ⟨rfl, rfl⟩

/-- 23:22 (Pym 21, 933). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Ta, .Hha, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 21 ∧ verseTotal .Arabic v0_21 = 933 := ⟨rfl, rfl⟩

/-- 23:23 (Pym 63, 3797). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Nun, .Waw, .Hha, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 63 ∧ verseTotal .Arabic v0_22 = 3797 := ⟨rfl, rfl⟩

/-- 23:24 (Pym 104, 7215). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Kaf, .Mim],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Ta, .Fa, .Dad, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif, .Nun, .Zay, .Lam],
    [.Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Mim, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ba, .Alif, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 104 ∧ verseTotal .Arabic v0_23 = 7215 := ⟨rfl, rfl⟩

/-- 23:25 (Pym 30, 1664). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Lam],
    [.Ba, .Ha],
    [.Jim, .Nun, .Ha],
    [.Fa, .Ta, .Ra, .Ba, .Sad, .Waw, .Alif],
    [.Ba, .Ha],
    [.Hha, .Ta, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 30 ∧ verseTotal .Arabic v0_24 = 1664 := ⟨rfl, rfl⟩

/-- 23:26 (Pym 19, 1555). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Sad, .Ra, .Nun, .Ya],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 19 ∧ verseTotal .Arabic v0_25 = 1555 := ⟨rfl, rfl⟩

/-- 23:27 (Pym 138, 9279). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Alif, .Sad, .Nun, .Ain],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Ba, .Alif, .Ain, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Waw, .Fa, .Alif, .Ra],
    [.Alif, .Lam, .Ta, .Nun, .Waw, .Ra],
    [.Fa, .Alif, .Seen, .Lam, .Kaf],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Zay, .Waw, .Jim, .Ya, .Nun],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Seen, .Ba, .Qaf],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Alif, .Tta, .Ba, .Nun, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Ghain, .Ra, .Qaf, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 138 ∧ verseTotal .Arabic v0_26 = 9279 := ⟨rfl, rfl⟩

/-- 23:28 (Pym 62, 5140). -/
def v0_27 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Seen, .Ta, .Waw, .Ya, .Ta],
    [.Alif, .Nun, .Ta],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Jim, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 62 ∧ verseTotal .Arabic v0_27 = 5140 := ⟨rfl, rfl⟩

/-- 23:29 (Pym 37, 2363). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Ya],
    [.Mim, .Nun, .Zay, .Lam, .Alif],
    [.Mim, .Ba, .Alif, .Ra, .Kaf, .Alif],
    [.Waw, .Alif, .Nun, .Ta],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Mim, .Nun, .Zay, .Lam, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 37 ∧ verseTotal .Arabic v0_28 = 2363 := ⟨rfl, rfl⟩

/-- 23:30 (Pym 25, 2023). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Lam, .Mim, .Ba, .Ta, .Lam, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 25 ∧ verseTotal .Arabic v0_29 = 2023 := ⟨rfl, rfl⟩

/-- 23:31 (Pym 24, 2366). -/
def v0_30 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Shin, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Qaf, .Ra, .Nun, .Alif],
    [.Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 24 ∧ verseTotal .Arabic v0_30 = 2366 := ⟨rfl, rfl⟩

/-- 23:32 (Pym 55, 3730). -/
def v0_31 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 55 ∧ verseTotal .Arabic v0_31 = 3730 := ⟨rfl, rfl⟩

/-- 23:33 (Pym 111, 8520). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Lam, .Qaf, .Alif, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Ta, .Ra, .Fa, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Kaf, .Mim],
    [.Ya, .Alif, .Kaf, .Lam],
    [.Mim, .Mim, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Mim, .Nun, .Ha],
    [.Waw, .Ya, .Shin, .Ra, .Ba],
    [.Mim, .Mim, .Alif],
    [.Ta, .Shin, .Ra, .Ba, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 111 ∧ verseTotal .Arabic v0_32 = 8520 := ⟨rfl, rfl⟩

/-- 23:34 (Pym 32, 3509). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Tta, .Ain, .Ta, .Mim],
    [.Ba, .Shin, .Ra, .Alif],
    [.Mim, .Tha, .Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 32 ∧ verseTotal .Arabic v0_33 = 3509 := ⟨rfl, rfl⟩

/-- 23:35 (Pym 42, 4586). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Ya, .Ain, .Dal, .Kaf, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Ta, .Mim],
    [.Waw, .Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Waw, .Ain, .Zah, .Alif, .Mim, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Kha, .Ra, .Jim, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 42 ∧ verseTotal .Arabic v0_34 = 4586 := ⟨rfl, rfl⟩

/-- 23:36 (Pym 19, 1449). -/
def v0_35 : VerseOf .Arabic := [
    [.Ha, .Ya, .Ha, .Alif, .Ta],
    [.Ha, .Ya, .Ha, .Alif, .Ta],
    [.Lam, .Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 19 ∧ verseTotal .Arabic v0_35 = 1449 := ⟨rfl, rfl⟩

/-- 23:37 (Pym 42, 2070). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Ya],
    [.Alif, .Lam, .Alif],
    [.Hha, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Nun, .Mim, .Waw, .Ta],
    [.Waw, .Nun, .Hha, .Ya, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Ba, .Ain, .Waw, .Tha, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 42 ∧ verseTotal .Arabic v0_36 = 2070 := ⟨rfl, rfl⟩

/-- 23:38 (Pym 41, 2305). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Lam],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Lam, .Ha],
    [.Ba, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 41 ∧ verseTotal .Arabic v0_37 = 2305 := ⟨rfl, rfl⟩

/-- 23:39 (Pym 19, 1555). -/
def v0_38 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Sad, .Ra, .Nun, .Ya],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 19 ∧ verseTotal .Arabic v0_38 = 1555 := ⟨rfl, rfl⟩

/-- 23:40 (Pym 22, 757). -/
def v0_39 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ain, .Mim, .Alif],
    [.Qaf, .Lam, .Ya, .Lam],
    [.Lam, .Ya, .Sad, .Ba, .Hha, .Nun],
    [.Nun, .Alif, .Dal, .Mim, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 22 ∧ verseTotal .Arabic v0_39 = 757 := ⟨rfl, rfl⟩

/-- 23:41 (Pym 48, 5317). -/
def v0_40 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Sad, .Ya, .Hha, .Ha],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Ghain, .Tha, .Alif, .Alif],
    [.Fa, .Ba, .Ain, .Dal, .Alif],
    [.Lam, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 48 ∧ verseTotal .Arabic v0_40 = 5317 := ⟨rfl, rfl⟩

/-- 23:42 (Pym 25, 2372). -/
def v0_41 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Shin, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Qaf, .Ra, .Waw, .Nun, .Alif],
    [.Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 25 ∧ verseTotal .Arabic v0_41 = 2372 := ⟨rfl, rfl⟩

/-- 23:43 (Pym 27, 2153). -/
def v0_42 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ta, .Seen, .Ba, .Qaf],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ha],
    [.Alif, .Jim, .Lam, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Alif, .Kha, .Ra, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 27 ∧ verseTotal .Arabic v0_42 = 2153 := ⟨rfl, rfl⟩

/-- 23:44 (Pym 85, 7059). -/
def v0_43 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ta, .Ta, .Ra, .Ya],
    [.Kaf, .Lam],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ha],
    [.Ra, .Seen, .Waw, .Lam, .Ha, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Nun, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ba, .Ain, .Dad, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Hha, .Alif, .Dal, .Ya, .Tha],
    [.Fa, .Ba, .Ain, .Dal, .Alif],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 85 ∧ verseTotal .Arabic v0_43 = 7059 := ⟨rfl, rfl⟩

/-- 23:45 (Pym 39, 2596). -/
def v0_44 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Alif, .Kha, .Alif, .Ha],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 39 ∧ verseTotal .Arabic v0_44 = 2596 := ⟨rfl, rfl⟩

/-- 23:46 (Pym 37, 1700). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Ya, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ain, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 37 ∧ verseTotal .Arabic v0_45 = 1700 := ⟨rfl, rfl⟩

/-- 23:47 (Pym 38, 1990). -/
def v0_46 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Waw, .Mim, .Nun],
    [.Lam, .Ba, .Shin, .Ra, .Ya, .Nun],
    [.Mim, .Tha, .Lam, .Nun, .Alif],
    [.Waw, .Qaf, .Waw, .Mim, .Ha, .Mim, .Alif],
    [.Lam, .Nun, .Alif],
    [.Ain, .Alif, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 38 ∧ verseTotal .Arabic v0_46 = 1990 := ⟨rfl, rfl⟩

/-- 23:48 (Pym 24, 1288). -/
def v0_47 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha, .Mim, .Alif],
    [.Fa, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ha, .Lam, .Kaf, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 24 ∧ verseTotal .Arabic v0_47 = 1288 := ⟨rfl, rfl⟩

/-- 23:49 (Pym 30, 1822). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 30 ∧ verseTotal .Arabic v0_48 = 1822 := ⟨rfl, rfl⟩

/-- 23:50 (Pym 48, 2723). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Alif, .Mim, .Ha],
    [.Alif, .Ya, .Ha],
    [.Waw, .Alif, .Waw, .Ya, .Nun, .Alif, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Waw, .Ha],
    [.Dhal, .Alif, .Ta],
    [.Qaf, .Ra, .Alif, .Ra],
    [.Waw, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 48 ∧ verseTotal .Arabic v0_49 = 2723 := ⟨rfl, rfl⟩

/-- 23:51 (Pym 52, 2083). -/
def v0_50 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Waw, .Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Alif, .Nun, .Ya],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 52 ∧ verseTotal .Arabic v0_50 = 2083 := ⟨rfl, rfl⟩

/-- 23:52 (Pym 33, 2295). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Mim, .Ta, .Kaf, .Mim],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 33 ∧ verseTotal .Arabic v0_51 = 2295 := ⟨rfl, rfl⟩

/-- 23:53 (Pym 39, 1812). -/
def v0_52 : VerseOf .Arabic := [
    [.Fa, .Ta, .Qaf, .Tta, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Zay, .Ba, .Ra, .Alif],
    [.Kaf, .Lam],
    [.Hha, .Zay, .Ba],
    [.Ba, .Mim, .Alif],
    [.Lam, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Ra, .Hha, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 39 ∧ verseTotal .Arabic v0_52 = 1812 := ⟨rfl, rfl⟩

/-- 23:54 (Pym 19, 3286). -/
def v0_53 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Ra, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ghain, .Mim, .Ra, .Ta, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 19 ∧ verseTotal .Arabic v0_53 = 3286 := ⟨rfl, rfl⟩

/-- 23:55 (Pym 28, 654). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Nun, .Mim, .Alif],
    [.Nun, .Mim, .Dal, .Ha, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Mim, .Alif, .Lam],
    [.Waw, .Ba, .Nun, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 28 ∧ verseTotal .Arabic v0_54 = 654 := ⟨rfl, rfl⟩

/-- 23:56 (Pym 27, 2487). -/
def v0_55 : VerseOf .Arabic := [
    [.Nun, .Seen, .Alif, .Ra, .Ain],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Ba, .Lam],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 27 ∧ verseTotal .Arabic v0_55 = 2487 := ⟨rfl, rfl⟩

/-- 23:57 (Pym 25, 2715). -/
def v0_56 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Shin, .Ya, .Ha],
    [.Ra, .Ba, .Ha, .Mim],
    [.Mim, .Shin, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 25 ∧ verseTotal .Arabic v0_56 = 2715 := ⟨rfl, rfl⟩

/-- 23:58 (Pym 23, 1665). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 23 ∧ verseTotal .Arabic v0_57 = 1665 := ⟨rfl, rfl⟩

/-- 23:59 (Pym 21, 1708). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 21 ∧ verseTotal .Arabic v0_58 = 1708 := ⟨rfl, rfl⟩

/-- 23:60 (Pym 45, 2665). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Ta, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Ta, .Waw, .Alif],
    [.Waw, .Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Jim, .Lam, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ra, .Alif, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 45 ∧ verseTotal .Arabic v0_59 = 2665 := ⟨rfl, rfl⟩

/-- 23:61 (Pym 33, 2102). -/
def v0_60 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Seen, .Alif, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Ha, .Alif],
    [.Seen, .Alif, .Ba, .Qaf, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 33 ∧ verseTotal .Arabic v0_60 = 2102 := ⟨rfl, rfl⟩

/-- 23:62 (Pym 49, 2534). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Nun, .Kaf, .Lam, .Fa],
    [.Nun, .Fa, .Seen, .Alif],
    [.Alif, .Lam, .Alif],
    [.Waw, .Seen, .Ain, .Ha, .Alif],
    [.Waw, .Lam, .Dal, .Ya, .Nun, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Nun, .Tta, .Qaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 49 ∧ verseTotal .Arabic v0_61 = 2534 := ⟨rfl, rfl⟩

/-- 23:63 (Pym 47, 3747). -/
def v0_62 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ghain, .Mim, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Mim],
    [.Lam, .Ha, .Alif],
    [.Ain, .Alif, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 47 ∧ verseTotal .Arabic v0_62 = 3747 := ⟨rfl, rfl⟩

/-- 23:64 (Pym 36, 5070). -/
def v0_63 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Ta, .Ra, .Fa, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Jim, .Alif, .Ra, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 36 ∧ verseTotal .Arabic v0_63 = 5070 := ⟨rfl, rfl⟩

/-- 23:65 (Pym 28, 1758). -/
def v0_64 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Jim, .Alif, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 28 ∧ verseTotal .Arabic v0_64 = 1758 := ⟨rfl, rfl⟩

/-- 23:66 (Pym 41, 3557). -/
def v0_65 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Kaf, .Nun, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ain, .Qaf, .Alif, .Ba, .Kaf, .Mim],
    [.Ta, .Nun, .Kaf, .Sad, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 41 ∧ verseTotal .Arabic v0_65 = 3557 := ⟨rfl, rfl⟩

/-- 23:67 (Pym 21, 1755). -/
def v0_66 : VerseOf .Arabic := [
    [.Mim, .Seen, .Ta, .Kaf, .Ba, .Ra, .Ya, .Nun],
    [.Ba, .Ha],
    [.Seen, .Alif, .Mim, .Ra, .Alif],
    [.Ta, .Ha, .Jim, .Ra, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 21 ∧ verseTotal .Arabic v0_66 = 1755 := ⟨rfl, rfl⟩

/-- 23:68 (Pym 42, 1332). -/
def v0_67 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Dal, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Alif, .Mim],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Alif, .Ta],
    [.Alif, .Ba, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 42 ∧ verseTotal .Arabic v0_67 = 1332 := ⟨rfl, rfl⟩

/-- 23:69 (Pym 27, 1345). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Mim],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Ha],
    [.Mim, .Nun, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 27 ∧ verseTotal .Arabic v0_68 = 1345 := ⟨rfl, rfl⟩

/-- 23:70 (Pym 42, 1753). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ba, .Ha],
    [.Jim, .Nun, .Ha],
    [.Ba, .Lam],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Lam, .Hha, .Qaf],
    [.Kaf, .Alif, .Ra, .Ha, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 42 ∧ verseTotal .Arabic v0_69 = 1753 := ⟨rfl, rfl⟩

/-- 23:71 (Pym 75, 6987). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Lam, .Fa, .Seen, .Dal, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya, .Ha, .Nun],
    [.Ba, .Lam],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Dhal, .Kaf, .Ra, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 75 ∧ verseTotal .Arabic v0_70 = 6987 := ⟨rfl, rfl⟩

/-- 23:72 (Pym 37, 4523). -/
def v0_71 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ta, .Seen, .Alif, .Lam, .Ha, .Mim],
    [.Kha, .Ra, .Jim, .Alif],
    [.Fa, .Kha, .Ra, .Alif, .Jim],
    [.Ra, .Ba, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ra, .Alif, .Zay, .Qaf, .Ya, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 37 ∧ verseTotal .Arabic v0_71 = 4523 := ⟨rfl, rfl⟩

/-- 23:73 (Pym 24, 1623). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Kaf],
    [.Lam, .Ta, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 24 ∧ verseTotal .Arabic v0_72 = 1623 := ⟨rfl, rfl⟩

/-- 23:74 (Pym 38, 2490). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Sad, .Ra, .Alif, .Tta],
    [.Lam, .Nun, .Alif, .Kaf, .Ba, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 38 ∧ verseTotal .Arabic v0_73 = 2490 := ⟨rfl, rfl⟩

/-- 23:75 (Pym 45, 3477). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ra, .Hha, .Mim, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Kaf, .Shin, .Fa, .Nun, .Alif],
    [.Mim, .Alif],
    [.Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dad, .Ra],
    [.Lam, .Lam, .Jim, .Waw, .Alif],
    [.Fa, .Ya],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Ain, .Mim, .Ha, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 45 ∧ verseTotal .Arabic v0_74 = 3477 := ⟨rfl, rfl⟩

/-- 23:76 (Pym 44, 4863). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Fa, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Ra, .Ba, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ta, .Dad, .Ra, .Ain, .Waw, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 44 ∧ verseTotal .Arabic v0_75 = 4863 := ⟨rfl, rfl⟩

/-- 23:77 (Pym 44, 4642). -/
def v0_76 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Ta, .Hha, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Ba, .Alif],
    [.Dhal, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Mim, .Ba, .Lam, .Seen, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 44 ∧ verseTotal .Arabic v0_76 = 4642 := ⟨rfl, rfl⟩

/-- 23:78 (Pym 48, 3057). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Shin, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Fa, .Ya, .Dal, .Ha],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 48 ∧ verseTotal .Arabic v0_77 = 3057 := ⟨rfl, rfl⟩

/-- 23:79 (Pym 30, 3857). -/
def v0_78 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Dhal, .Ra, .Alif, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 30 ∧ verseTotal .Arabic v0_78 = 3857 := ⟨rfl, rfl⟩

/-- 23:80 (Pym 47, 3577). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Waw, .Lam, .Ha],
    [.Alif, .Kha, .Ta, .Lam, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 47 ∧ verseTotal .Arabic v0_79 = 3577 := ⟨rfl, rfl⟩

/-- 23:81 (Pym 22, 1036). -/
def v0_80 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 22 ∧ verseTotal .Arabic v0_80 = 1036 := ⟨rfl, rfl⟩

/-- 23:82 (Pym 40, 3788). -/
def v0_81 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Alif, .Dhal, .Alif],
    [.Mim, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Waw, .Ain, .Zah, .Alif, .Mim, .Alif],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Ba, .Ain, .Waw, .Tha, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 40 ∧ verseTotal .Arabic v0_81 = 3788 := ⟨rfl, rfl⟩

/-- 23:83 (Pym 47, 2566). -/
def v0_82 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Waw, .Ain, .Dal, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 47 ∧ verseTotal .Arabic v0_82 = 2566 := ⟨rfl, rfl⟩

/-- 23:84 (Pym 29, 2631). -/
def v0_83 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 29 ∧ verseTotal .Arabic v0_83 = 2631 := ⟨rfl, rfl⟩

/-- 23:85 (Pym 22, 1945). -/
def v0_84 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 22 ∧ verseTotal .Arabic v0_84 = 1945 := ⟨rfl, rfl⟩

/-- 23:86 (Pym 33, 2984). -/
def v0_85 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Seen, .Ba, .Ain],
    [.Waw, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 33 ∧ verseTotal .Arabic v0_85 = 2984 := ⟨rfl, rfl⟩

/-- 23:87 (Pym 21, 1525). -/
def v0_86 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 21 ∧ verseTotal .Arabic v0_86 = 1525 := ⟨rfl, rfl⟩

/-- 23:88 (Pym 48, 2861). -/
def v0_87 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ya, .Dal, .Ha],
    [.Mim, .Lam, .Kaf, .Waw, .Ta],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Ya, .Jim, .Ya, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Jim, .Alif, .Ra],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 48 ∧ verseTotal .Arabic v0_87 = 2861 := ⟨rfl, rfl⟩

/-- 23:89 (Pym 22, 1322). -/
def v0_88 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ta, .Seen, .Hha, .Ra, .Waw, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 22 ∧ verseTotal .Arabic v0_88 = 1322 := ⟨rfl, rfl⟩

/-- 23:90 (Pym 26, 1591). -/
def v0_89 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 26 ∧ verseTotal .Arabic v0_89 = 1591 := ⟨rfl, rfl⟩

/-- 23:91 (Pym 80, 7165). -/
def v0_90 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Dal],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Ain, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Dhal, .Ha, .Ba],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Waw, .Lam, .Ain, .Lam, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 80 ∧ verseTotal .Arabic v0_90 = 7165 := ⟨rfl, rfl⟩

/-- 23:92 (Pym 32, 2824). -/
def v0_91 : VerseOf .Arabic := [
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Fa, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 32 ∧ verseTotal .Arabic v0_91 = 2824 := ⟨rfl, rfl⟩

/-- 23:93 (Pym 20, 1231). -/
def v0_92 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ra, .Ba],
    [.Alif, .Mim, .Alif],
    [.Ta, .Ra, .Ya, .Nun, .Ya],
    [.Mim, .Alif],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 20 ∧ verseTotal .Arabic v0_92 = 1231 := ⟨rfl, rfl⟩

/-- 23:94 (Pym 26, 2205). -/
def v0_93 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Fa, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 26 ∧ verseTotal .Arabic v0_93 = 2205 := ⟨rfl, rfl⟩

/-- 23:95 (Pym 27, 1100). -/
def v0_94 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Nun, .Ra, .Ya, .Kaf],
    [.Mim, .Alif],
    [.Nun, .Ain, .Dal, .Ha, .Mim],
    [.Lam, .Qaf, .Alif, .Dal, .Ra, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 27 ∧ verseTotal .Arabic v0_94 = 1100 := ⟨rfl, rfl⟩

/-- 23:96 (Pym 36, 1376). -/
def v0_95 : VerseOf .Arabic := [
    [.Alif, .Dal, .Fa, .Ain],
    [.Ba, .Alif, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Nun, .Hha, .Nun],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 36 ∧ verseTotal .Arabic v0_95 = 1376 := ⟨rfl, rfl⟩

/-- 23:97 (Pym 26, 2091). -/
def v0_96 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Ra, .Ba],
    [.Alif, .Ain, .Waw, .Dhal],
    [.Ba, .Kaf],
    [.Mim, .Nun],
    [.Ha, .Mim, .Zay, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 26 ∧ verseTotal .Arabic v0_96 = 2091 := ⟨rfl, rfl⟩

/-- 23:98 (Pym 17, 2132). -/
def v0_97 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Waw, .Dhal],
    [.Ba, .Kaf],
    [.Ra, .Ba],
    [.Alif, .Nun],
    [.Ya, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 17 ∧ verseTotal .Arabic v0_97 = 2132 := ⟨rfl, rfl⟩

/-- 23:99 (Pym 30, 2323). -/
def v0_98 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Hha, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 30 ∧ verseTotal .Arabic v0_98 = 2323 := ⟨rfl, rfl⟩

/-- 23:100 (Pym 65, 3825). -/
def v0_99 : VerseOf .Arabic := [
    [.Lam, .Ain, .Lam, .Ya],
    [.Alif, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Ya, .Mim, .Alif],
    [.Ta, .Ra, .Kaf, .Ta],
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Ha, .Waw],
    [.Qaf, .Alif, .Ya, .Lam, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Waw, .Ra, .Alif, .Ya, .Ha, .Mim],
    [.Ba, .Ra, .Zay, .Kha],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 65 ∧ verseTotal .Arabic v0_99 = 3825 := ⟨rfl, rfl⟩

/-- 23:101 (Pym 43, 3622). -/
def v0_100 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Fa, .Lam, .Alif],
    [.Alif, .Nun, .Seen, .Alif, .Ba],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 43 ∧ verseTotal .Arabic v0_100 = 3622 := ⟨rfl, rfl⟩

/-- 23:102 (Pym 30, 1756). -/
def v0_101 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Tha, .Qaf, .Lam, .Ta],
    [.Mim, .Waw, .Alif, .Zay, .Ya, .Nun, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 30 ∧ verseTotal .Arabic v0_101 = 1756 := ⟨rfl, rfl⟩

/-- 23:103 (Pym 47, 4215). -/
def v0_102 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Kha, .Fa, .Ta],
    [.Mim, .Waw, .Alif, .Zay, .Ya, .Nun, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 47 ∧ verseTotal .Arabic v0_102 = 4215 := ⟨rfl, rfl⟩

/-- 23:104 (Pym 28, 1127). -/
def v0_103 : VerseOf .Arabic := [
    [.Ta, .Lam, .Fa, .Hha],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kaf, .Alif, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 28 ∧ verseTotal .Arabic v0_103 = 1127 := ⟨rfl, rfl⟩

/-- 23:105 (Pym 34, 3749). -/
def v0_104 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 34 ∧ verseTotal .Arabic v0_104 = 3749 := ⟨rfl, rfl⟩

/-- 23:106 (Pym 37, 3956). -/
def v0_105 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ghain, .Lam, .Ba, .Ta],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Shin, .Qaf, .Waw, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Dad, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 37 ∧ verseTotal .Arabic v0_105 = 3956 := ⟨rfl, rfl⟩

/-- 23:107 (Pym 31, 2619). -/
def v0_106 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Alif, .Nun],
    [.Ain, .Dal, .Nun, .Alif],
    [.Fa, .Alif, .Nun, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 31 ∧ verseTotal .Arabic v0_106 = 2619 := ⟨rfl, rfl⟩

/-- 23:108 (Pym 22, 1488). -/
def v0_107 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Kha, .Seen, .Ya, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 22 ∧ verseTotal .Arabic v0_107 = 1488 := ⟨rfl, rfl⟩

/-- 23:109 (Pym 61, 4596). -/
def v0_108 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Fa, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Waw, .Alif, .Ra, .Hha, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Ta],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ra, .Alif, .Hha, .Mim, .Ya, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 61 ∧ verseTotal .Arabic v0_108 = 4596 := ⟨rfl, rfl⟩

/-- 23:110 (Pym 43, 6603). -/
def v0_109 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Kha, .Dhal, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Seen, .Kha, .Ra, .Ya, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Nun, .Seen, .Waw, .Kaf, .Mim],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Waw, .Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ta, .Dad, .Hha, .Kaf, .Waw, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 43 ∧ verseTotal .Arabic v0_109 = 6603 := ⟨rfl, rfl⟩

/-- 23:111 (Pym 36, 1281). -/
def v0_110 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Jim, .Zay, .Ya, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ba, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Ya, .Zay, .Waw, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 36 ∧ verseTotal .Arabic v0_110 = 1281 := ⟨rfl, rfl⟩

/-- 23:112 (Pym 24, 2533). -/
def v0_111 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Mim],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ain, .Dal, .Dal],
    [.Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 24 ∧ verseTotal .Arabic v0_111 = 2533 := ⟨rfl, rfl⟩

/-- 23:113 (Pym 34, 2051). -/
def v0_112 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ba, .Tha, .Nun, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Alif, .Waw],
    [.Ba, .Ain, .Dad],
    [.Ya, .Waw, .Mim],
    [.Fa, .Alif, .Seen, .Alif, .Lam],
    [.Alif, .Lam, .Ain, .Alif, .Dal, .Ya, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 34 ∧ verseTotal .Arabic v0_112 = 2051 := ⟨rfl, rfl⟩

/-- 23:114 (Pym 34, 2610). -/
def v0_113 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Lam, .Waw],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 34 ∧ verseTotal .Arabic v0_113 = 2610 := ⟨rfl, rfl⟩

/-- 23:115 (Pym 40, 3066). -/
def v0_114 : VerseOf .Arabic := [
    [.Alif, .Fa, .Hha, .Seen, .Ba, .Ta, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Ain, .Ba, .Tha, .Alif],
    [.Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 40 ∧ verseTotal .Arabic v0_114 = 3066 := ⟨rfl, rfl⟩

/-- 23:116 (Pym 42, 2131). -/
def v0_115 : VerseOf .Arabic := [
    [.Fa, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Alif, .Lam, .Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 42 ∧ verseTotal .Arabic v0_115 = 2131 := ⟨rfl, rfl⟩

/-- 23:117 (Pym 63, 2707). -/
def v0_116 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Dal, .Ain],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Lam, .Alif],
    [.Ba, .Ra, .Ha, .Alif, .Nun],
    [.Lam, .Ha],
    [.Ba, .Ha],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Hha, .Seen, .Alif, .Ba, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 63 ∧ verseTotal .Arabic v0_116 = 2707 := ⟨rfl, rfl⟩

/-- 23:118 (Pym 29, 3481). -/
def v0_117 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Ra, .Ba],
    [.Alif, .Ghain, .Fa, .Ra],
    [.Waw, .Alif, .Ra, .Hha, .Mim],
    [.Waw, .Alif, .Nun, .Ta],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ra, .Alif, .Hha, .Mim, .Ya, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 29 ∧ verseTotal .Arabic v0_117 = 3481 := ⟨rfl, rfl⟩
