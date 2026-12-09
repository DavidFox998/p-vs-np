/-!
# The Tapestry — Quran 026, part 1 of 1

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


/-- 26:1 (Pym 22, 895). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Tta, .Seen, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 895 := ⟨rfl, rfl⟩

/-- 26:2 (Pym 19, 1449). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 19 ∧ verseTotal .Arabic v0_1 = 1449 := ⟨rfl, rfl⟩

/-- 26:3 (Pym 27, 1354). -/
def v0_2 : VerseOf .Arabic := [
    [.Lam, .Ain, .Lam, .Kaf],
    [.Ba, .Alif, .Kha, .Ain],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 27 ∧ verseTotal .Arabic v0_2 = 1354 := ⟨rfl, rfl⟩

/-- 26:4 (Pym 45, 4177). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Nun, .Shin, .Alif],
    [.Nun, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Ya, .Ha],
    [.Fa, .Zah, .Lam, .Ta],
    [.Alif, .Ain, .Nun, .Alif, .Qaf, .Ha, .Mim],
    [.Lam, .Ha, .Alif],
    [.Kha, .Alif, .Dad, .Ain, .Ya, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 45 ∧ verseTotal .Arabic v0_3 = 4177 := ⟨rfl, rfl⟩

/-- 26:5 (Pym 43, 3899). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Mim, .Hha, .Dal, .Tha],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Mim, .Ain, .Ra, .Dad, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 43 ∧ verseTotal .Arabic v0_4 = 3899 := ⟨rfl, rfl⟩

/-- 26:6 (Pym 38, 2248). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Fa, .Seen, .Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 38 ∧ verseTotal .Arabic v0_5 = 2248 := ⟨rfl, rfl⟩

/-- 26:7 (Pym 39, 2453). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Mim],
    [.Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Zay, .Waw, .Jim],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 39 ∧ verseTotal .Arabic v0_6 = 2453 := ⟨rfl, rfl⟩

/-- 26:8 (Pym 29, 2017). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 29 ∧ verseTotal .Arabic v0_7 = 2017 := ⟨rfl, rfl⟩

/-- 26:9 (Pym 21, 734). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 21 ∧ verseTotal .Arabic v0_8 = 734 := ⟨rfl, rfl⟩

/-- 26:10 (Pym 32, 2811). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Ya, .Ta],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 32 ∧ verseTotal .Arabic v0_9 = 2811 := ⟨rfl, rfl⟩

/-- 26:11 (Pym 16, 1150). -/
def v0_10 : VerseOf .Arabic := [
    [.Qaf, .Waw, .Mim],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 16 ∧ verseTotal .Arabic v0_10 = 1150 := ⟨rfl, rfl⟩

/-- 26:12 (Pym 20, 1915). -/
def v0_11 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 20 ∧ verseTotal .Arabic v0_11 = 1915 := ⟨rfl, rfl⟩

/-- 26:13 (Pym 35, 2291). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Ya, .Dad, .Ya, .Qaf],
    [.Sad, .Dal, .Ra, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Tta, .Lam, .Qaf],
    [.Lam, .Seen, .Alif, .Nun, .Ya],
    [.Fa, .Alif, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ya],
    [.Ha, .Alif, .Ra, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 35 ∧ verseTotal .Arabic v0_12 = 2291 := ⟨rfl, rfl⟩

/-- 26:14 (Pym 23, 2352). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Dhal, .Nun, .Ba],
    [.Fa, .Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 23 ∧ verseTotal .Arabic v0_13 = 2352 := ⟨rfl, rfl⟩

/-- 26:15 (Pym 33, 2324). -/
def v0_14 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Lam, .Alif],
    [.Fa, .Alif, .Dhal, .Ha, .Ba, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 33 ∧ verseTotal .Arabic v0_14 = 2324 := ⟨rfl, rfl⟩

/-- 26:16 (Pym 32, 1897). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Ya, .Alif],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Qaf, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ra, .Seen, .Waw, .Lam],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 32 ∧ verseTotal .Arabic v0_15 = 1897 := ⟨rfl, rfl⟩

/-- 26:17 (Pym 20, 877). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Ra, .Seen, .Lam],
    [.Mim, .Ain, .Nun, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 20 ∧ verseTotal .Arabic v0_16 = 877 := ⟨rfl, rfl⟩

/-- 26:18 (Pym 38, 2335). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim],
    [.Nun, .Ra, .Ba, .Kaf],
    [.Fa, .Ya, .Nun, .Alif],
    [.Waw, .Lam, .Ya, .Dal, .Alif],
    [.Waw, .Lam, .Ba, .Tha, .Ta],
    [.Fa, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ain, .Mim, .Ra, .Kaf],
    [.Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 38 ∧ verseTotal .Arabic v0_17 = 2335 := ⟨rfl, rfl⟩

/-- 26:19 (Pym 32, 3146). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ain, .Lam, .Ta],
    [.Fa, .Ain, .Lam, .Ta, .Kaf],
    [.Alif, .Lam, .Ta, .Ya],
    [.Fa, .Ain, .Lam, .Ta],
    [.Waw, .Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 32 ∧ verseTotal .Arabic v0_18 = 3146 := ⟨rfl, rfl⟩

/-- 26:20 (Pym 25, 2489). -/
def v0_19 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Ain, .Lam, .Ta, .Ha, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Waw, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 25 ∧ verseTotal .Arabic v0_19 = 2489 := ⟨rfl, rfl⟩

/-- 26:21 (Pym 46, 3415). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Fa, .Ra, .Ra, .Ta],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Lam, .Mim, .Alif],
    [.Kha, .Fa, .Ta, .Kaf, .Mim],
    [.Fa, .Waw, .Ha, .Ba],
    [.Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 46 ∧ verseTotal .Arabic v0_20 = 3415 := ⟨rfl, rfl⟩

/-- 26:22 (Pym 32, 2128). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Ta, .Lam, .Kaf],
    [.Nun, .Ain, .Mim, .Ha],
    [.Ta, .Mim, .Nun, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ain, .Ba, .Dal, .Ta],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 32 ∧ verseTotal .Arabic v0_21 = 2128 := ⟨rfl, rfl⟩

/-- 26:23 (Pym 21, 1018). -/
def v0_22 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 21 ∧ verseTotal .Arabic v0_22 = 1018 := ⟨rfl, rfl⟩

/-- 26:24 (Pym 40, 2882). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Qaf, .Nun, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 40 ∧ verseTotal .Arabic v0_23 = 2882 := ⟨rfl, rfl⟩

/-- 26:25 (Pym 20, 1358). -/
def v0_24 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Mim, .Nun],
    [.Hha, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 20 ∧ verseTotal .Arabic v0_24 = 1358 := ⟨rfl, rfl⟩

/-- 26:26 (Pym 23, 803). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ra, .Ba],
    [.Alif, .Ba, .Alif, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 23 ∧ verseTotal .Arabic v0_25 = 803 := ⟨rfl, rfl⟩

/-- 26:27 (Pym 30, 1850). -/
def v0_26 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Ra, .Seen, .Waw, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 30 ∧ verseTotal .Arabic v0_26 = 1850 := ⟨rfl, rfl⟩

/-- 26:28 (Pym 39, 3655). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf],
    [.Waw, .Alif, .Lam, .Mim, .Ghain, .Ra, .Ba],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 39 ∧ verseTotal .Arabic v0_27 = 3655 := ⟨rfl, rfl⟩

/-- 26:29 (Pym 37, 4123). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Ta],
    [.Alif, .Lam, .Ha, .Alif],
    [.Ghain, .Ya, .Ra, .Ya],
    [.Lam, .Alif, .Jim, .Ain, .Lam, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Waw, .Nun, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 37 ∧ verseTotal .Arabic v0_28 = 4123 := ⟨rfl, rfl⟩

/-- 26:30 (Pym 19, 1022). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Waw, .Lam, .Waw],
    [.Jim, .Ya, .Ta, .Kaf],
    [.Ba, .Shin, .Ya, .Alif],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 19 ∧ verseTotal .Arabic v0_29 = 1022 := ⟨rfl, rfl⟩

/-- 26:31 (Pym 23, 1516). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Ta],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 23 ∧ verseTotal .Arabic v0_30 = 1516 := ⟨rfl, rfl⟩

/-- 26:32 (Pym 24, 1909). -/
def v0_31 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf, .Ya],
    [.Ain, .Sad, .Alif, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Tha, .Ain, .Ba, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 24 ∧ verseTotal .Arabic v0_31 = 1909 := ⟨rfl, rfl⟩

/-- 26:33 (Pym 26, 3034). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Nun, .Zay, .Ain],
    [.Ya, .Dal, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Ba, .Ya, .Dad, .Alif, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 26 ∧ verseTotal .Arabic v0_32 = 3034 := ⟨rfl, rfl⟩

/-- 26:34 (Pym 26, 1517). -/
def v0_33 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Lam, .Mim, .Lam, .Alif],
    [.Hha, .Waw, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Seen, .Alif, .Hha, .Ra],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 26 ∧ verseTotal .Arabic v0_33 = 1517 := ⟨rfl, rfl⟩

/-- 26:35 (Pym 35, 4093). -/
def v0_34 : VerseOf .Arabic := [
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ra, .Dad, .Kaf, .Mim],
    [.Ba, .Seen, .Hha, .Ra, .Ha],
    [.Fa, .Mim, .Alif, .Dhal, .Alif],
    [.Ta, .Alif, .Mim, .Ra, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 35 ∧ verseTotal .Arabic v0_34 = 4093 := ⟨rfl, rfl⟩

/-- 26:36 (Pym 34, 2334). -/
def v0_35 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ra, .Jim, .Ha],
    [.Waw, .Alif, .Kha, .Alif, .Ha],
    [.Waw, .Alif, .Ba, .Ain, .Tha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Alif, .Ya, .Nun],
    [.Hha, .Alif, .Shin, .Ra, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 34 ∧ verseTotal .Arabic v0_35 = 2334 := ⟨rfl, rfl⟩

/-- 26:37 (Pym 16, 908). -/
def v0_36 : VerseOf .Arabic := [
    [.Ya, .Alif, .Ta, .Waw, .Kaf],
    [.Ba, .Kaf, .Lam],
    [.Seen, .Hha, .Alif, .Ra],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 16 ∧ verseTotal .Arabic v0_36 = 908 := ⟨rfl, rfl⟩

/-- 26:38 (Pym 24, 1320). -/
def v0_37 : VerseOf .Arabic := [
    [.Fa, .Jim, .Mim, .Ain],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Lam, .Mim, .Ya, .Qaf, .Alif, .Ta],
    [.Ya, .Waw, .Mim],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 24 ∧ verseTotal .Arabic v0_37 = 1320 := ⟨rfl, rfl⟩

/-- 26:39 (Pym 22, 1452). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ha, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Jim, .Ta, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 22 ∧ verseTotal .Arabic v0_38 = 1452 := ⟨rfl, rfl⟩

/-- 26:40 (Pym 32, 2305). -/
def v0_39 : VerseOf .Arabic := [
    [.Lam, .Ain, .Lam, .Nun, .Alif],
    [.Nun, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 32 ∧ verseTotal .Arabic v0_39 = 2305 := ⟨rfl, rfl⟩

/-- 26:41 (Pym 51, 2765). -/
def v0_40 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Ya, .Nun],
    [.Lam, .Nun, .Alif],
    [.Lam, .Alif, .Jim, .Ra, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Ya, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 51 ∧ verseTotal .Arabic v0_40 = 2765 := ⟨rfl, rfl⟩

/-- 26:42 (Pym 25, 1663). -/
def v0_41 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Nun, .Ain, .Mim],
    [.Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 25 ∧ verseTotal .Arabic v0_41 = 1663 := ⟨rfl, rfl⟩

/-- 26:43 (Pym 26, 1218). -/
def v0_42 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Lam, .Qaf, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 26 ∧ verseTotal .Arabic v0_42 = 1218 := ⟨rfl, rfl⟩

/-- 26:44 (Pym 48, 2469). -/
def v0_43 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Hha, .Ba, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Ain, .Sad, .Ya, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Ain, .Zay, .Ha],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun, .Alif],
    [.Lam, .Nun, .Hha, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 48 ∧ verseTotal .Arabic v0_43 = 2469 := ⟨rfl, rfl⟩

/-- 26:45 (Pym 31, 2118). -/
def v0_44 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ain, .Sad, .Alif, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Ta, .Lam, .Qaf, .Fa],
    [.Mim, .Alif],
    [.Ya, .Alif, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 31 ∧ verseTotal .Arabic v0_44 = 2118 := ⟨rfl, rfl⟩

/-- 26:46 (Pym 17, 653). -/
def v0_45 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 17 ∧ verseTotal .Arabic v0_45 = 653 := ⟨rfl, rfl⟩

/-- 26:47 (Pym 20, 666). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 20 ∧ verseTotal .Arabic v0_46 = 666 := ⟨rfl, rfl⟩

/-- 26:48 (Pym 12, 586). -/
def v0_47 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 12 ∧ verseTotal .Arabic v0_47 = 586 := ⟨rfl, rfl⟩

/-- 26:49 (Pym 96, 6080). -/
def v0_48 : VerseOf .Arabic := [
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
    [.Fa, .Lam, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Lam, .Alif, .Qaf, .Tta, .Ain, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Ra, .Jim, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Alif, .Fa],
    [.Waw, .Lam, .Alif, .Sad, .Lam, .Ba, .Nun, .Kaf, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 96 ∧ verseTotal .Arabic v0_48 = 6080 := ⟨rfl, rfl⟩

/-- 26:50 (Pym 27, 1803). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Dad, .Ya, .Ra],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Nun, .Qaf, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 27 ∧ verseTotal .Arabic v0_49 = 1803 := ⟨rfl, rfl⟩

/-- 26:51 (Pym 43, 2954). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Nun, .Tta, .Mim, .Ain],
    [.Alif, .Nun],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Kha, .Tta, .Alif, .Ya, .Alif, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Alif, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 43 ∧ verseTotal .Arabic v0_50 = 2954 := ⟨rfl, rfl⟩

/-- 26:52 (Pym 35, 1319). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Seen, .Ra],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ya],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Ta, .Ba, .Ain, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 35 ∧ verseTotal .Arabic v0_51 = 1319 := ⟨rfl, rfl⟩

/-- 26:53 (Pym 25, 1572). -/
def v0_52 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Seen, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Alif, .Ya, .Nun],
    [.Hha, .Alif, .Shin, .Ra, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 25 ∧ verseTotal .Arabic v0_52 = 1572 := ⟨rfl, rfl⟩

/-- 26:54 (Pym 19, 1595). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Lam, .Shin, .Ra, .Dhal, .Mim, .Ha],
    [.Qaf, .Lam, .Ya, .Lam, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 19 ∧ verseTotal .Arabic v0_53 = 1595 := ⟨rfl, rfl⟩

/-- 26:55 (Pym 15, 2180). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Nun, .Alif],
    [.Lam, .Ghain, .Alif, .Ya, .Zah, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 15 ∧ verseTotal .Arabic v0_54 = 2180 := ⟨rfl, rfl⟩

/-- 26:56 (Pym 15, 1176). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Jim, .Mim, .Ya, .Ain],
    [.Hha, .Alif, .Dhal, .Ra, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 15 ∧ verseTotal .Arabic v0_55 = 1176 := ⟨rfl, rfl⟩

/-- 26:57 (Pym 20, 1666). -/
def v0_56 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 20 ∧ verseTotal .Arabic v0_56 = 1666 := ⟨rfl, rfl⟩

/-- 26:58 (Pym 14, 546). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Nun, .Waw, .Zay],
    [.Waw, .Mim, .Qaf, .Alif, .Mim],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 14 ∧ verseTotal .Arabic v0_57 = 546 := ⟨rfl, rfl⟩

/-- 26:59 (Pym 23, 1914). -/
def v0_58 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Waw, .Alif, .Waw, .Ra, .Tha, .Nun, .Alif, .Ha, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 23 ∧ verseTotal .Arabic v0_58 = 1914 := ⟨rfl, rfl⟩

/-- 26:60 (Pym 14, 1304). -/
def v0_59 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Ha, .Mim],
    [.Mim, .Shin, .Ra, .Qaf, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 14 ∧ verseTotal .Arabic v0_59 = 1304 := ⟨rfl, rfl⟩

/-- 26:61 (Pym 38, 1709). -/
def v0_60 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ta, .Ra, .Alif, .Alif, .Ya],
    [.Alif, .Lam, .Jim, .Mim, .Ain, .Alif, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Alif],
    [.Lam, .Mim, .Dal, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 38 ∧ verseTotal .Arabic v0_60 = 1709 := ⟨rfl, rfl⟩

/-- 26:62 (Pym 20, 704). -/
def v0_61 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun],
    [.Mim, .Ain, .Ya],
    [.Ra, .Ba, .Ya],
    [.Seen, .Ya, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 20 ∧ verseTotal .Arabic v0_61 = 704 := ⟨rfl, rfl⟩

/-- 26:63 (Pym 57, 3834). -/
def v0_62 : VerseOf .Arabic := [
    [.Fa, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Dad, .Ra, .Ba],
    [.Ba, .Ain, .Sad, .Alif, .Kaf],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Fa, .Alif, .Nun, .Fa, .Lam, .Qaf],
    [.Fa, .Kaf, .Alif, .Nun],
    [.Kaf, .Lam],
    [.Fa, .Ra, .Qaf],
    [.Kaf, .Alif, .Lam, .Tta, .Waw, .Dal],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 57 ∧ verseTotal .Arabic v0_62 = 3834 := ⟨rfl, rfl⟩

/-- 26:64 (Pym 16, 1607). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Alif, .Zay, .Lam, .Fa, .Nun, .Alif],
    [.Tha, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 16 ∧ verseTotal .Arabic v0_63 = 1607 := ⟨rfl, rfl⟩

/-- 26:65 (Pym 23, 622). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Ha],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 23 ∧ verseTotal .Arabic v0_64 = 622 := ⟨rfl, rfl⟩

/-- 26:66 (Pym 15, 2784). -/
def v0_65 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 15 ∧ verseTotal .Arabic v0_65 = 2784 := ⟨rfl, rfl⟩

/-- 26:67 (Pym 29, 2017). -/
def v0_66 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 29 ∧ verseTotal .Arabic v0_66 = 2017 := ⟨rfl, rfl⟩

/-- 26:68 (Pym 21, 734). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 21 ∧ verseTotal .Arabic v0_67 = 734 := ⟨rfl, rfl⟩

/-- 26:69 (Pym 19, 904). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Nun, .Ba, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 19 ∧ verseTotal .Arabic v0_68 = 904 := ⟨rfl, rfl⟩

/-- 26:70 (Pym 23, 1610). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Waw, .Qaf, .Waw, .Mim, .Ha],
    [.Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 23 ∧ verseTotal .Arabic v0_69 = 1610 := ⟨rfl, rfl⟩

/-- 26:71 (Pym 28, 1774). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Ain, .Ba, .Dal],
    [.Alif, .Sad, .Nun, .Alif, .Mim, .Alif],
    [.Fa, .Nun, .Zah, .Lam],
    [.Lam, .Ha, .Alif],
    [.Ain, .Alif, .Kaf, .Fa, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 28 ∧ verseTotal .Arabic v0_70 = 1774 := ⟨rfl, rfl⟩

/-- 26:72 (Pym 20, 1693). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Lam],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Ta, .Dal, .Ain, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 20 ∧ verseTotal .Arabic v0_71 = 1693 := ⟨rfl, rfl⟩

/-- 26:73 (Pym 17, 1406). -/
def v0_72 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Nun, .Fa, .Ain, .Waw, .Nun, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Ya, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 17 ∧ verseTotal .Arabic v0_72 = 1406 := ⟨rfl, rfl⟩

/-- 26:74 (Pym 28, 1306). -/
def v0_73 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 28 ∧ verseTotal .Arabic v0_73 = 1306 := ⟨rfl, rfl⟩

/-- 26:75 (Pym 22, 1946). -/
def v0_74 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 22 ∧ verseTotal .Arabic v0_74 = 1946 := ⟨rfl, rfl⟩

/-- 26:76 (Pym 19, 799). -/
def v0_75 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Qaf, .Dal, .Mim, .Waw, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 19 ∧ verseTotal .Arabic v0_75 = 799 := ⟨rfl, rfl⟩

/-- 26:77 (Pym 23, 762). -/
def v0_76 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Ain, .Dal, .Waw],
    [.Lam, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 23 ∧ verseTotal .Arabic v0_76 = 762 := ⟨rfl, rfl⟩

/-- 26:78 (Pym 17, 1701). -/
def v0_77 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Nun, .Ya],
    [.Fa, .Ha, .Waw],
    [.Ya, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 17 ∧ verseTotal .Arabic v0_77 = 1701 := ⟨rfl, rfl⟩

/-- 26:79 (Pym 19, 1183). -/
def v0_78 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Ha, .Waw],
    [.Ya, .Tta, .Ain, .Mim, .Nun, .Ya],
    [.Waw, .Ya, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 19 ∧ verseTotal .Arabic v0_78 = 1183 := ⟨rfl, rfl⟩

/-- 26:80 (Pym 16, 2689). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Ra, .Dad, .Ta],
    [.Fa, .Ha, .Waw],
    [.Ya, .Shin, .Fa, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 16 ∧ verseTotal .Arabic v0_79 = 2689 := ⟨rfl, rfl⟩

/-- 26:81 (Pym 18, 1895). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Mim, .Ya, .Ta, .Nun, .Ya],
    [.Tha, .Mim],
    [.Ya, .Hha, .Ya, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 18 ∧ verseTotal .Arabic v0_80 = 1895 := ⟨rfl, rfl⟩

/-- 26:82 (Pym 31, 3438). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Tta, .Mim, .Ain],
    [.Alif, .Nun],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Kha, .Tta, .Ya, .Ya, .Ta, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 31 ∧ verseTotal .Arabic v0_81 = 3438 := ⟨rfl, rfl⟩

/-- 26:83 (Pym 26, 745). -/
def v0_82 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Ha, .Ba],
    [.Lam, .Ya],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Waw, .Alif, .Lam, .Hha, .Qaf, .Nun, .Ya],
    [.Ba, .Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 26 ∧ verseTotal .Arabic v0_82 = 745 := ⟨rfl, rfl⟩

/-- 26:84 (Pym 23, 1467). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Alif, .Jim, .Ain, .Lam],
    [.Lam, .Ya],
    [.Lam, .Seen, .Alif, .Nun],
    [.Sad, .Dal, .Qaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 23 ∧ verseTotal .Arabic v0_83 = 1467 := ⟨rfl, rfl⟩

/-- 26:85 (Pym 22, 1230). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Alif, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Mim, .Nun],
    [.Waw, .Ra, .Tha, .Ha],
    [.Jim, .Nun, .Ha],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 22 ∧ verseTotal .Arabic v0_84 = 1230 := ⟨rfl, rfl⟩

/-- 26:86 (Pym 24, 2469). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Alif, .Ba, .Ya],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 24 ∧ verseTotal .Arabic v0_85 = 2469 := ⟨rfl, rfl⟩

/-- 26:87 (Pym 17, 1798). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Zay, .Nun, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 17 ∧ verseTotal .Arabic v0_86 = 1798 := ⟨rfl, rfl⟩

/-- 26:88 (Pym 19, 513). -/
def v0_87 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain],
    [.Mim, .Alif, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ba, .Nun, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 19 ∧ verseTotal .Arabic v0_87 = 513 := ⟨rfl, rfl⟩

/-- 26:89 (Pym 20, 873). -/
def v0_88 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ta, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Qaf, .Lam, .Ba],
    [.Seen, .Lam, .Ya, .Mim]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 20 ∧ verseTotal .Arabic v0_88 = 873 := ⟨rfl, rfl⟩

/-- 26:90 (Pym 18, 1273). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Alif, .Zay, .Lam, .Fa, .Ta],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 18 ∧ verseTotal .Arabic v0_89 = 1273 := ⟨rfl, rfl⟩

/-- 26:91 (Pym 18, 1834). -/
def v0_90 : VerseOf .Arabic := [
    [.Waw, .Ba, .Ra, .Zay, .Ta],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim],
    [.Lam, .Lam, .Ghain, .Alif, .Waw, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 18 ∧ verseTotal .Arabic v0_90 = 1834 := ⟨rfl, rfl⟩

/-- 26:92 (Pym 22, 1365). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 22 ∧ verseTotal .Arabic v0_91 = 1365 := ⟨rfl, rfl⟩

/-- 26:93 (Pym 28, 1530). -/
def v0_92 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Lam],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Ya, .Nun, .Ta, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 28 ∧ verseTotal .Arabic v0_92 = 1530 := ⟨rfl, rfl⟩

/-- 26:94 (Pym 21, 1372). -/
def v0_93 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ba, .Kaf, .Ba, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ha, .Mim],
    [.Waw, .Alif, .Lam, .Ghain, .Alif, .Waw, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 21 ∧ verseTotal .Arabic v0_93 = 1372 := ⟨rfl, rfl⟩

/-- 26:95 (Pym 16, 342). -/
def v0_94 : VerseOf .Arabic := [
    [.Waw, .Jim, .Nun, .Waw, .Dal],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Alif, .Jim, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 16 ∧ verseTotal .Arabic v0_94 = 342 := ⟨rfl, rfl⟩

/-- 26:96 (Pym 19, 1481). -/
def v0_95 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ya, .Kha, .Ta, .Sad, .Mim, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 19 ∧ verseTotal .Arabic v0_95 = 1481 := ⟨rfl, rfl⟩

/-- 26:97 (Pym 21, 1671). -/
def v0_96 : VerseOf .Arabic := [
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 21 ∧ verseTotal .Arabic v0_96 = 1671 := ⟨rfl, rfl⟩

/-- 26:98 (Pym 19, 1323). -/
def v0_97 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Nun, .Seen, .Waw, .Ya, .Kaf, .Mim],
    [.Ba, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 19 ∧ verseTotal .Arabic v0_97 = 1323 := ⟨rfl, rfl⟩

/-- 26:99 (Pym 19, 1331). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dad, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 19 ∧ verseTotal .Arabic v0_98 = 1331 := ⟨rfl, rfl⟩

/-- 26:100 (Pym 14, 803). -/
def v0_99 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Shin, .Alif, .Fa, .Ain, .Ya, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 14 ∧ verseTotal .Arabic v0_99 = 803 := ⟨rfl, rfl⟩

/-- 26:101 (Pym 11, 339). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Sad, .Dal, .Ya, .Qaf],
    [.Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 11 ∧ verseTotal .Arabic v0_100 = 339 := ⟨rfl, rfl⟩

/-- 26:102 (Pym 26, 996). -/
def v0_101 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Nun, .Alif],
    [.Kaf, .Ra, .Ha],
    [.Fa, .Nun, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 26 ∧ verseTotal .Arabic v0_101 = 996 := ⟨rfl, rfl⟩

/-- 26:103 (Pym 29, 2017). -/
def v0_102 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 29 ∧ verseTotal .Arabic v0_102 = 2017 := ⟨rfl, rfl⟩

/-- 26:104 (Pym 21, 734). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 21 ∧ verseTotal .Arabic v0_103 = 734 := ⟨rfl, rfl⟩

/-- 26:105 (Pym 18, 1753). -/
def v0_104 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 18 ∧ verseTotal .Arabic v0_104 = 1753 := ⟨rfl, rfl⟩

/-- 26:106 (Pym 24, 2611). -/
def v0_105 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Kha, .Waw, .Ha, .Mim],
    [.Nun, .Waw, .Hha],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 24 ∧ verseTotal .Arabic v0_105 = 2611 := ⟨rfl, rfl⟩

/-- 26:107 (Pym 14, 548). -/
def v0_106 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 14 ∧ verseTotal .Arabic v0_106 = 548 := ⟨rfl, rfl⟩

/-- 26:108 (Pym 17, 806). -/
def v0_107 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 17 ∧ verseTotal .Arabic v0_107 = 806 := ⟨rfl, rfl⟩

/-- 26:109 (Pym 40, 1449). -/
def v0_108 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 40 ∧ verseTotal .Arabic v0_108 = 1449 := ⟨rfl, rfl⟩

/-- 26:110 (Pym 17, 806). -/
def v0_109 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 17 ∧ verseTotal .Arabic v0_109 = 806 := ⟨rfl, rfl⟩

/-- 26:111 (Pym 26, 1852). -/
def v0_110 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Waw, .Mim, .Nun],
    [.Lam, .Kaf],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Kaf],
    [.Alif, .Lam, .Alif, .Ra, .Dhal, .Lam, .Waw, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 26 ∧ verseTotal .Arabic v0_110 = 1852 := ⟨rfl, rfl⟩

/-- 26:112 (Pym 24, 655). -/
def v0_111 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ya],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 24 ∧ verseTotal .Arabic v0_111 = 655 := ⟨rfl, rfl⟩

/-- 26:113 (Pym 25, 1583). -/
def v0_112 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Hha, .Seen, .Alif, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Lam, .Waw],
    [.Ta, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 25 ∧ verseTotal .Arabic v0_112 = 1583 := ⟨rfl, rfl⟩

/-- 26:114 (Pym 19, 542). -/
def v0_113 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Tta, .Alif, .Ra, .Dal],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 19 ∧ verseTotal .Arabic v0_113 = 542 := ⟨rfl, rfl⟩

/-- 26:115 (Pym 16, 1197). -/
def v0_114 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 16 ∧ verseTotal .Arabic v0_114 = 1197 := ⟨rfl, rfl⟩

/-- 26:116 (Pym 36, 2254). -/
def v0_115 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ta, .Nun, .Ta, .Ha],
    [.Ya, .Alif],
    [.Nun, .Waw, .Hha],
    [.Lam, .Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Jim, .Waw, .Mim, .Ya, .Nun]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 36 ∧ verseTotal .Arabic v0_115 = 2254 := ⟨rfl, rfl⟩

/-- 26:117 (Pym 16, 1318). -/
def v0_116 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun],
    [.Qaf, .Waw, .Mim, .Ya],
    [.Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 16 ∧ verseTotal .Arabic v0_116 = 1318 := ⟨rfl, rfl⟩

/-- 26:118 (Pym 40, 1895). -/
def v0_117 : VerseOf .Arabic := [
    [.Fa, .Alif, .Fa, .Ta, .Hha],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Ta, .Hha, .Alif],
    [.Waw, .Nun, .Jim, .Nun, .Ya],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 40 ∧ verseTotal .Arabic v0_117 = 1895 := ⟨rfl, rfl⟩

/-- 26:119 (Pym 28, 1097). -/
def v0_118 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Shin, .Hha, .Waw, .Nun]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 28 ∧ verseTotal .Arabic v0_118 = 1097 := ⟨rfl, rfl⟩

/-- 26:120 (Pym 18, 2162). -/
def v0_119 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Ba, .Alif, .Qaf, .Ya, .Nun]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 18 ∧ verseTotal .Arabic v0_119 = 2162 := ⟨rfl, rfl⟩

/-- 26:121 (Pym 29, 2017). -/
def v0_120 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 29 ∧ verseTotal .Arabic v0_120 = 2017 := ⟨rfl, rfl⟩

/-- 26:122 (Pym 21, 734). -/
def v0_121 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 21 ∧ verseTotal .Arabic v0_121 = 734 := ⟨rfl, rfl⟩

/-- 26:123 (Pym 15, 1618). -/
def v0_122 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Ain, .Alif, .Dal],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 15 ∧ verseTotal .Arabic v0_122 = 1618 := ⟨rfl, rfl⟩

/-- 26:124 (Pym 24, 2562). -/
def v0_123 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Kha, .Waw, .Ha, .Mim],
    [.Ha, .Waw, .Dal],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 24 ∧ verseTotal .Arabic v0_123 = 2562 := ⟨rfl, rfl⟩

/-- 26:125 (Pym 14, 548). -/
def v0_124 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 14 ∧ verseTotal .Arabic v0_124 = 548 := ⟨rfl, rfl⟩

/-- 26:126 (Pym 17, 806). -/
def v0_125 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 17 ∧ verseTotal .Arabic v0_125 = 806 := ⟨rfl, rfl⟩

/-- 26:127 (Pym 40, 1449). -/
def v0_126 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 40 ∧ verseTotal .Arabic v0_126 = 1449 := ⟨rfl, rfl⟩

/-- 26:128 (Pym 21, 1885). -/
def v0_127 : VerseOf .Arabic := [
    [.Alif, .Ta, .Ba, .Nun, .Waw, .Nun],
    [.Ba, .Kaf, .Lam],
    [.Ra, .Ya, .Ain],
    [.Alif, .Ya, .Ha],
    [.Ta, .Ain, .Ba, .Tha, .Waw, .Nun]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 21 ∧ verseTotal .Arabic v0_127 = 1885 := ⟨rfl, rfl⟩

/-- 26:129 (Pym 23, 3693). -/
def v0_128 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ta, .Kha, .Dhal, .Waw, .Nun],
    [.Mim, .Sad, .Alif, .Nun, .Ain],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Kha, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 23 ∧ verseTotal .Arabic v0_128 = 3693 := ⟨rfl, rfl⟩

/-- 26:130 (Pym 20, 2476). -/
def v0_129 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ba, .Tta, .Shin, .Ta, .Mim],
    [.Ba, .Tta, .Shin, .Ta, .Mim],
    [.Jim, .Ba, .Alif, .Ra, .Ya, .Nun]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 20 ∧ verseTotal .Arabic v0_129 = 2476 := ⟨rfl, rfl⟩

/-- 26:131 (Pym 17, 806). -/
def v0_130 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 17 ∧ verseTotal .Arabic v0_130 = 806 := ⟨rfl, rfl⟩

/-- 26:132 (Pym 24, 1999). -/
def v0_131 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Mim, .Dal, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 24 ∧ verseTotal .Arabic v0_131 = 1999 := ⟨rfl, rfl⟩

/-- 26:133 (Pym 16, 387). -/
def v0_132 : VerseOf .Arabic := [
    [.Alif, .Mim, .Dal, .Kaf, .Mim],
    [.Ba, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Waw, .Ba, .Nun, .Ya, .Nun]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 16 ∧ verseTotal .Arabic v0_132 = 387 := ⟨rfl, rfl⟩

/-- 26:134 (Pym 10, 602). -/
def v0_133 : VerseOf .Arabic := [
    [.Waw, .Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 10 ∧ verseTotal .Arabic v0_133 = 602 := ⟨rfl, rfl⟩

/-- 26:135 (Pym 23, 2762). -/
def v0_134 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 23 ∧ verseTotal .Arabic v0_134 = 2762 := ⟨rfl, rfl⟩

/-- 26:136 (Pym 36, 3483). -/
def v0_135 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Waw, .Ain, .Zah, .Ta],
    [.Alif, .Mim],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Waw, .Alif, .Ain, .Zah, .Ya, .Nun]
  ]
theorem v0_135_pair : verseCount .Arabic v0_135 = 36 ∧ verseTotal .Arabic v0_135 = 3483 := ⟨rfl, rfl⟩

/-- 26:137 (Pym 18, 1647). -/
def v0_136 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_136_pair : verseCount .Arabic v0_136 = 18 ∧ verseTotal .Arabic v0_136 = 1647 := ⟨rfl, rfl⟩

/-- 26:138 (Pym 13, 1029). -/
def v0_137 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Ain, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_137_pair : verseCount .Arabic v0_137 = 13 ∧ verseTotal .Arabic v0_137 = 1029 := ⟨rfl, rfl⟩

/-- 26:139 (Pym 44, 3062). -/
def v0_138 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_138_pair : verseCount .Arabic v0_138 = 44 ∧ verseTotal .Arabic v0_138 = 3062 := ⟨rfl, rfl⟩

/-- 26:140 (Pym 21, 734). -/
def v0_139 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_139_pair : verseCount .Arabic v0_139 = 21 ∧ verseTotal .Arabic v0_139 = 734 := ⟨rfl, rfl⟩

/-- 26:141 (Pym 16, 2093). -/
def v0_140 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Tha, .Mim, .Waw, .Dal],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_140_pair : verseCount .Arabic v0_140 = 16 ∧ verseTotal .Arabic v0_140 = 2093 := ⟨rfl, rfl⟩

/-- 26:142 (Pym 25, 2676). -/
def v0_141 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Kha, .Waw, .Ha, .Mim],
    [.Sad, .Alif, .Lam, .Hha],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_141_pair : verseCount .Arabic v0_141 = 25 ∧ verseTotal .Arabic v0_141 = 2676 := ⟨rfl, rfl⟩

/-- 26:143 (Pym 14, 548). -/
def v0_142 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_142_pair : verseCount .Arabic v0_142 = 14 ∧ verseTotal .Arabic v0_142 = 548 := ⟨rfl, rfl⟩

/-- 26:144 (Pym 17, 806). -/
def v0_143 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_143_pair : verseCount .Arabic v0_143 = 17 ∧ verseTotal .Arabic v0_143 = 806 := ⟨rfl, rfl⟩

/-- 26:145 (Pym 40, 1449). -/
def v0_144 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_144_pair : verseCount .Arabic v0_144 = 40 ∧ verseTotal .Arabic v0_144 = 1449 := ⟨rfl, rfl⟩

/-- 26:146 (Pym 21, 1421). -/
def v0_145 : VerseOf .Arabic := [
    [.Alif, .Ta, .Ta, .Ra, .Kaf, .Waw, .Nun],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Ha, .Alif, .Ha, .Nun, .Alif],
    [.Alif, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_145_pair : verseCount .Arabic v0_145 = 21 ∧ verseTotal .Arabic v0_145 = 1421 := ⟨rfl, rfl⟩

/-- 26:147 (Pym 11, 686). -/
def v0_146 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_146_pair : verseCount .Arabic v0_146 = 11 ∧ verseTotal .Arabic v0_146 = 686 := ⟨rfl, rfl⟩

/-- 26:148 (Pym 18, 1945). -/
def v0_147 : VerseOf .Arabic := [
    [.Waw, .Zay, .Ra, .Waw, .Ain],
    [.Waw, .Nun, .Kha, .Lam],
    [.Tta, .Lam, .Ain, .Ha, .Alif],
    [.Ha, .Dad, .Ya, .Mim]
  ]
theorem v0_147_pair : verseCount .Arabic v0_147 = 18 ∧ verseTotal .Arabic v0_147 = 1945 := ⟨rfl, rfl⟩

/-- 26:149 (Pym 26, 1842). -/
def v0_148 : VerseOf .Arabic := [
    [.Waw, .Ta, .Nun, .Hha, .Ta, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Fa, .Alif, .Ra, .Ha, .Ya, .Nun]
  ]
theorem v0_148_pair : verseCount .Arabic v0_148 = 26 ∧ verseTotal .Arabic v0_148 = 1842 := ⟨rfl, rfl⟩

/-- 26:150 (Pym 17, 806). -/
def v0_149 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_149_pair : verseCount .Arabic v0_149 = 17 ∧ verseTotal .Arabic v0_149 = 806 := ⟨rfl, rfl⟩

/-- 26:151 (Pym 20, 1245). -/
def v0_150 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_150_pair : verseCount .Arabic v0_150 = 20 ∧ verseTotal .Arabic v0_150 = 1245 := ⟨rfl, rfl⟩

/-- 26:152 (Pym 27, 2354). -/
def v0_151 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Fa, .Seen, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ya, .Sad, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_151_pair : verseCount .Arabic v0_151 = 27 ∧ verseTotal .Arabic v0_151 = 2354 := ⟨rfl, rfl⟩

/-- 26:153 (Pym 22, 1170). -/
def v0_152 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Hha, .Ra, .Ya, .Nun]
  ]
theorem v0_152_pair : verseCount .Arabic v0_152 = 22 ∧ verseTotal .Arabic v0_152 = 1170 := ⟨rfl, rfl⟩

/-- 26:154 (Pym 38, 3043). -/
def v0_153 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Nun, .Alif],
    [.Fa, .Alif, .Ta],
    [.Ba, .Alif, .Ya, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_153_pair : verseCount .Arabic v0_153 = 38 ∧ verseTotal .Arabic v0_153 = 3043 := ⟨rfl, rfl⟩

/-- 26:155 (Pym 31, 2375). -/
def v0_154 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Ha],
    [.Nun, .Alif, .Qaf, .Ha],
    [.Lam, .Ha, .Alif],
    [.Shin, .Ra, .Ba],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Shin, .Ra, .Ba],
    [.Ya, .Waw, .Mim],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_154_pair : verseCount .Arabic v0_154 = 31 ∧ verseTotal .Arabic v0_154 = 2375 := ⟨rfl, rfl⟩

/-- 26:156 (Pym 31, 3918). -/
def v0_155 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Seen, .Waw, .Ha, .Alif],
    [.Ba, .Seen, .Waw, .Alif],
    [.Fa, .Ya, .Alif, .Kha, .Dhal, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_155_pair : verseCount .Arabic v0_155 = 31 ∧ verseTotal .Arabic v0_155 = 3918 := ⟨rfl, rfl⟩

/-- 26:157 (Pym 20, 805). -/
def v0_156 : VerseOf .Arabic := [
    [.Fa, .Ain, .Qaf, .Ra, .Waw, .Ha, .Alif],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Nun, .Alif, .Dal, .Mim, .Ya, .Nun]
  ]
theorem v0_156_pair : verseCount .Arabic v0_156 = 20 ∧ verseTotal .Arabic v0_156 = 805 := ⟨rfl, rfl⟩

/-- 26:158 (Pym 41, 4247). -/
def v0_157 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_157_pair : verseCount .Arabic v0_157 = 41 ∧ verseTotal .Arabic v0_157 = 4247 := ⟨rfl, rfl⟩

/-- 26:159 (Pym 21, 734). -/
def v0_158 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_158_pair : verseCount .Arabic v0_158 = 21 ∧ verseTotal .Arabic v0_158 = 734 := ⟨rfl, rfl⟩

/-- 26:160 (Pym 18, 1734). -/
def v0_159 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Waw, .Tta],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_159_pair : verseCount .Arabic v0_159 = 18 ∧ verseTotal .Arabic v0_159 = 1734 := ⟨rfl, rfl⟩

/-- 26:161 (Pym 24, 2592). -/
def v0_160 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Kha, .Waw, .Ha, .Mim],
    [.Lam, .Waw, .Tta],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_160_pair : verseCount .Arabic v0_160 = 24 ∧ verseTotal .Arabic v0_160 = 2592 := ⟨rfl, rfl⟩

/-- 26:162 (Pym 14, 548). -/
def v0_161 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_161_pair : verseCount .Arabic v0_161 = 14 ∧ verseTotal .Arabic v0_161 = 548 := ⟨rfl, rfl⟩

/-- 26:163 (Pym 17, 806). -/
def v0_162 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_162_pair : verseCount .Arabic v0_162 = 17 ∧ verseTotal .Arabic v0_162 = 806 := ⟨rfl, rfl⟩

/-- 26:164 (Pym 40, 1449). -/
def v0_163 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_163_pair : verseCount .Arabic v0_163 = 40 ∧ verseTotal .Arabic v0_163 = 1449 := ⟨rfl, rfl⟩

/-- 26:165 (Pym 23, 2182). -/
def v0_164 : VerseOf .Arabic := [
    [.Alif, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_164_pair : verseCount .Arabic v0_164 = 23 ∧ verseTotal .Arabic v0_164 = 2182 := ⟨rfl, rfl⟩

/-- 26:166 (Pym 41, 3453). -/
def v0_165 : VerseOf .Arabic := [
    [.Waw, .Ta, .Dhal, .Ra, .Waw, .Nun],
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Ain, .Alif, .Dal, .Waw, .Nun]
  ]
theorem v0_165_pair : verseCount .Arabic v0_165 = 41 ∧ verseTotal .Arabic v0_165 = 3453 := ⟨rfl, rfl⟩

/-- 26:167 (Pym 35, 2789). -/
def v0_166 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ta, .Nun, .Ta, .Ha],
    [.Ya, .Alif],
    [.Lam, .Waw, .Tta],
    [.Lam, .Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Kha, .Ra, .Jim, .Ya, .Nun]
  ]
theorem v0_166_pair : verseCount .Arabic v0_166 = 35 ∧ verseTotal .Arabic v0_166 = 2789 := ⟨rfl, rfl⟩

/-- 26:168 (Pym 21, 734). -/
def v0_167 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Lam, .Ain, .Mim, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_167_pair : verseCount .Arabic v0_167 = 21 ∧ verseTotal .Arabic v0_167 = 734 := ⟨rfl, rfl⟩

/-- 26:169 (Pym 20, 654). -/
def v0_168 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Nun, .Jim, .Nun, .Ya],
    [.Waw, .Alif, .Ha, .Lam, .Ya],
    [.Mim, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_168_pair : verseCount .Arabic v0_168 = 20 ∧ verseTotal .Arabic v0_168 = 654 := ⟨rfl, rfl⟩

/-- 26:170 (Pym 18, 420). -/
def v0_169 : VerseOf .Arabic := [
    [.Fa, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_169_pair : verseCount .Arabic v0_169 = 18 ∧ verseTotal .Arabic v0_169 = 420 := ⟨rfl, rfl⟩

/-- 26:171 (Pym 18, 1503). -/
def v0_170 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Jim, .Waw, .Zay, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ghain, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_170_pair : verseCount .Arabic v0_170 = 18 ∧ verseTotal .Arabic v0_170 = 1503 := ⟨rfl, rfl⟩

/-- 26:172 (Pym 14, 1727). -/
def v0_171 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Dal, .Mim, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_171_pair : verseCount .Arabic v0_171 = 14 ∧ verseTotal .Arabic v0_171 = 1727 := ⟨rfl, rfl⟩

/-- 26:173 (Pym 31, 2184). -/
def v0_172 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Tta, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Tta, .Ra, .Alif],
    [.Fa, .Seen, .Alif, .Alif],
    [.Mim, .Tta, .Ra],
    [.Alif, .Lam, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_172_pair : verseCount .Arabic v0_172 = 31 ∧ verseTotal .Arabic v0_172 = 2184 := ⟨rfl, rfl⟩

/-- 26:174 (Pym 29, 2017). -/
def v0_173 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_173_pair : verseCount .Arabic v0_173 = 29 ∧ verseTotal .Arabic v0_173 = 2017 := ⟨rfl, rfl⟩

/-- 26:175 (Pym 21, 734). -/
def v0_174 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_174_pair : verseCount .Arabic v0_174 = 21 ∧ verseTotal .Arabic v0_174 = 734 := ⟨rfl, rfl⟩

/-- 26:176 (Pym 22, 1312). -/
def v0_175 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_175_pair : verseCount .Arabic v0_175 = 22 ∧ verseTotal .Arabic v0_175 = 1312 := ⟨rfl, rfl⟩

/-- 26:177 (Pym 20, 2277). -/
def v0_176 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ain, .Ya, .Ba],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_176_pair : verseCount .Arabic v0_176 = 20 ∧ verseTotal .Arabic v0_176 = 2277 := ⟨rfl, rfl⟩

/-- 26:178 (Pym 14, 548). -/
def v0_177 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_177_pair : verseCount .Arabic v0_177 = 14 ∧ verseTotal .Arabic v0_177 = 548 := ⟨rfl, rfl⟩

/-- 26:179 (Pym 17, 806). -/
def v0_178 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_178_pair : verseCount .Arabic v0_178 = 17 ∧ verseTotal .Arabic v0_178 = 806 := ⟨rfl, rfl⟩

/-- 26:180 (Pym 40, 1449). -/
def v0_179 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_179_pair : verseCount .Arabic v0_179 = 40 ∧ verseTotal .Arabic v0_179 = 1449 := ⟨rfl, rfl⟩

/-- 26:181 (Pym 29, 1786). -/
def v0_180 : VerseOf .Arabic := [
    [.Alif, .Waw, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ya, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Kha, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_180_pair : verseCount .Arabic v0_180 = 29 ∧ verseTotal .Arabic v0_180 = 1786 := ⟨rfl, rfl⟩

/-- 26:182 (Pym 21, 1014). -/
def v0_181 : VerseOf .Arabic := [
    [.Waw, .Zay, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta, .Alif, .Seen],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_181_pair : verseCount .Arabic v0_181 = 21 ∧ verseTotal .Arabic v0_181 = 1014 := ⟨rfl, rfl⟩

/-- 26:183 (Pym 42, 3986). -/
def v0_182 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Kha, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Shin, .Ya, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Tha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_182_pair : verseCount .Arabic v0_182 = 42 ∧ verseTotal .Arabic v0_182 = 3986 := ⟨rfl, rfl⟩

/-- 26:184 (Pym 29, 2250). -/
def v0_183 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Jim, .Ba, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_183_pair : verseCount .Arabic v0_183 = 29 ∧ verseTotal .Arabic v0_183 = 2250 := ⟨rfl, rfl⟩

/-- 26:185 (Pym 22, 1170). -/
def v0_184 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Hha, .Ra, .Ya, .Nun]
  ]
theorem v0_184_pair : verseCount .Arabic v0_184 = 22 ∧ verseTotal .Arabic v0_184 = 1170 := ⟨rfl, rfl⟩

/-- 26:186 (Pym 35, 3664). -/
def v0_185 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Nun, .Zah, .Nun, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_185_pair : verseCount .Arabic v0_185 = 35 ∧ verseTotal .Arabic v0_185 = 3664 := ⟨rfl, rfl⟩

/-- 26:187 (Pym 37, 1692). -/
def v0_186 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Qaf, .Tta],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Kaf, .Seen, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_186_pair : verseCount .Arabic v0_186 = 37 ∧ verseTotal .Arabic v0_186 = 1692 := ⟨rfl, rfl⟩

/-- 26:188 (Pym 19, 1123). -/
def v0_187 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Ya],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_187_pair : verseCount .Arabic v0_187 = 19 ∧ verseTotal .Arabic v0_187 = 1123 := ⟨rfl, rfl⟩

/-- 26:189 (Pym 41, 6010). -/
def v0_188 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_188_pair : verseCount .Arabic v0_188 = 41 ∧ verseTotal .Arabic v0_188 = 6010 := ⟨rfl, rfl⟩

/-- 26:190 (Pym 29, 2017). -/
def v0_189 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_189_pair : verseCount .Arabic v0_189 = 29 ∧ verseTotal .Arabic v0_189 = 2017 := ⟨rfl, rfl⟩

/-- 26:191 (Pym 21, 734). -/
def v0_190 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_190_pair : verseCount .Arabic v0_190 = 21 ∧ verseTotal .Arabic v0_190 = 734 := ⟨rfl, rfl⟩

/-- 26:192 (Pym 20, 1023). -/
def v0_191 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Ta, .Nun, .Zay, .Ya, .Lam],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_191_pair : verseCount .Arabic v0_191 = 20 ∧ verseTotal .Arabic v0_191 = 1023 := ⟨rfl, rfl⟩

/-- 26:193 (Pym 16, 471). -/
def v0_192 : VerseOf .Arabic := [
    [.Nun, .Zay, .Lam],
    [.Ba, .Ha],
    [.Alif, .Lam, .Ra, .Waw, .Hha],
    [.Alif, .Lam, .Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_192_pair : verseCount .Arabic v0_192 = 16 ∧ verseTotal .Arabic v0_192 = 471 := ⟨rfl, rfl⟩

/-- 26:194 (Pym 22, 1939). -/
def v0_193 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Ba, .Kaf],
    [.Lam, .Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_193_pair : verseCount .Arabic v0_193 = 22 ∧ verseTotal .Arabic v0_193 = 1939 := ⟨rfl, rfl⟩

/-- 26:195 (Pym 13, 527). -/
def v0_194 : VerseOf .Arabic := [
    [.Ba, .Lam, .Seen, .Alif, .Nun],
    [.Ain, .Ra, .Ba, .Ya],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_194_pair : verseCount .Arabic v0_194 = 13 ∧ verseTotal .Arabic v0_194 = 527 := ⟨rfl, rfl⟩

/-- 26:196 (Pym 17, 519). -/
def v0_195 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Fa, .Ya],
    [.Zay, .Ba, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_195_pair : verseCount .Arabic v0_195 = 17 ∧ verseTotal .Arabic v0_195 = 519 := ⟨rfl, rfl⟩

/-- 26:197 (Pym 35, 970). -/
def v0_196 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ya, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ain, .Lam, .Mim, .Ha],
    [.Ain, .Lam, .Mim, .Alif, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_196_pair : verseCount .Arabic v0_196 = 35 ∧ verseTotal .Arabic v0_196 = 970 := ⟨rfl, rfl⟩

/-- 26:198 (Pym 23, 1372). -/
def v0_197 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Alif, .Ain, .Jim, .Mim, .Ya, .Nun]
  ]
theorem v0_197_pair : verseCount .Arabic v0_197 = 23 ∧ verseTotal .Arabic v0_197 = 1372 := ⟨rfl, rfl⟩

/-- 26:199 (Pym 25, 863). -/
def v0_198 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Ra, .Alif, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_198_pair : verseCount .Arabic v0_198 = 25 ∧ verseTotal .Arabic v0_198 = 863 := ⟨rfl, rfl⟩

/-- 26:200 (Pym 24, 1538). -/
def v0_199 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Seen, .Lam, .Kaf, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_199_pair : verseCount .Arabic v0_199 = 24 ∧ verseTotal .Arabic v0_199 = 1538 := ⟨rfl, rfl⟩

/-- 26:201 (Pym 29, 1751). -/
def v0_200 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_200_pair : verseCount .Arabic v0_200 = 29 ∧ verseTotal .Arabic v0_200 = 1751 := ⟨rfl, rfl⟩

/-- 26:202 (Pym 22, 2671). -/
def v0_201 : VerseOf .Arabic := [
    [.Fa, .Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_201_pair : verseCount .Arabic v0_201 = 22 ∧ verseTotal .Arabic v0_201 = 2671 := ⟨rfl, rfl⟩

/-- 26:203 (Pym 18, 1622). -/
def v0_202 : VerseOf .Arabic := [
    [.Fa, .Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ha, .Lam],
    [.Nun, .Hha, .Nun],
    [.Mim, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_202_pair : verseCount .Arabic v0_202 = 18 ∧ verseTotal .Arabic v0_202 = 1622 := ⟨rfl, rfl⟩

/-- 26:204 (Pym 17, 1536). -/
def v0_203 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ba, .Ain, .Dhal, .Alif, .Ba, .Nun, .Alif],
    [.Ya, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_203_pair : verseCount .Arabic v0_203 = 17 ∧ verseTotal .Arabic v0_203 = 1536 := ⟨rfl, rfl⟩

/-- 26:205 (Pym 19, 1519). -/
def v0_204 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta],
    [.Alif, .Nun],
    [.Mim, .Ta, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_204_pair : verseCount .Arabic v0_204 = 19 ∧ verseTotal .Arabic v0_204 = 1519 := ⟨rfl, rfl⟩

/-- 26:206 (Pym 20, 855). -/
def v0_205 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_205_pair : verseCount .Arabic v0_205 = 20 ∧ verseTotal .Arabic v0_205 = 855 := ⟨rfl, rfl⟩

/-- 26:207 (Pym 23, 1962). -/
def v0_206 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Mim, .Ta, .Ain, .Waw, .Nun]
  ]
theorem v0_206_pair : verseCount .Arabic v0_206 = 23 ∧ verseTotal .Arabic v0_206 = 1962 := ⟨rfl, rfl⟩

/-- 26:208 (Pym 27, 1673). -/
def v0_207 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ha, .Alif],
    [.Mim, .Nun, .Dhal, .Ra, .Waw, .Nun]
  ]
theorem v0_207_pair : verseCount .Arabic v0_207 = 27 ∧ verseTotal .Arabic v0_207 = 1673 := ⟨rfl, rfl⟩

/-- 26:209 (Pym 16, 2079). -/
def v0_208 : VerseOf .Arabic := [
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_208_pair : verseCount .Arabic v0_208 = 16 ∧ verseTotal .Arabic v0_208 = 2079 := ⟨rfl, rfl⟩

/-- 26:210 (Pym 18, 1352). -/
def v0_209 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Zay, .Lam, .Ta],
    [.Ba, .Ha],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun]
  ]
theorem v0_209_pair : verseCount .Arabic v0_209 = 18 ∧ verseTotal .Arabic v0_209 = 1352 := ⟨rfl, rfl⟩

/-- 26:211 (Pym 22, 1856). -/
def v0_210 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Nun, .Ba, .Ghain, .Ya],
    [.Lam, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_210_pair : verseCount .Arabic v0_210 = 22 ∧ verseTotal .Arabic v0_210 = 1856 := ⟨rfl, rfl⟩

/-- 26:212 (Pym 19, 656). -/
def v0_211 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Lam, .Mim, .Ain, .Zay, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_211_pair : verseCount .Arabic v0_211 = 19 ∧ verseTotal .Arabic v0_211 = 656 := ⟨rfl, rfl⟩

/-- 26:213 (Pym 34, 3148). -/
def v0_212 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Dal, .Ain],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Fa, .Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ain, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_212_pair : verseCount .Arabic v0_212 = 34 ∧ verseTotal .Arabic v0_212 = 3148 := ⟨rfl, rfl⟩

/-- 26:214 (Pym 19, 2351). -/
def v0_213 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Dhal, .Ra],
    [.Ain, .Shin, .Ya, .Ra, .Ta, .Kaf],
    [.Alif, .Lam, .Alif, .Qaf, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_213_pair : verseCount .Arabic v0_213 = 19 ∧ verseTotal .Arabic v0_213 = 2351 := ⟨rfl, rfl⟩

/-- 26:215 (Pym 28, 2499). -/
def v0_214 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Fa, .Dad],
    [.Jim, .Nun, .Alif, .Hha, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_214_pair : verseCount .Arabic v0_214 = 28 ∧ verseTotal .Arabic v0_214 = 2499 := ⟨rfl, rfl⟩

/-- 26:216 (Pym 26, 1478). -/
def v0_215 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ain, .Sad, .Waw, .Kaf],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_215_pair : verseCount .Arabic v0_215 = 26 ∧ verseTotal .Arabic v0_215 = 1478 := ⟨rfl, rfl⟩

/-- 26:217 (Pym 20, 986). -/
def v0_216 : VerseOf .Arabic := [
    [.Waw, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_216_pair : verseCount .Arabic v0_216 = 20 ∧ verseTotal .Arabic v0_216 = 986 := ⟨rfl, rfl⟩

/-- 26:218 (Pym 15, 1586). -/
def v0_217 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ra, .Alif, .Kaf],
    [.Hha, .Ya, .Nun],
    [.Ta, .Qaf, .Waw, .Mim]
  ]
theorem v0_217_pair : verseCount .Arabic v0_217 = 15 ∧ verseTotal .Arabic v0_217 = 1586 := ⟨rfl, rfl⟩

/-- 26:219 (Pym 16, 807). -/
def v0_218 : VerseOf .Arabic := [
    [.Waw, .Ta, .Qaf, .Lam, .Ba, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_218_pair : verseCount .Arabic v0_218 = 16 ∧ verseTotal .Arabic v0_218 = 807 := ⟨rfl, rfl⟩

/-- 26:220 (Pym 17, 459). -/
def v0_219 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_219_pair : verseCount .Arabic v0_219 = 17 ∧ verseTotal .Arabic v0_219 = 459 := ⟨rfl, rfl⟩

/-- 26:221 (Pym 25, 1256). -/
def v0_220 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Alif, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ta, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun]
  ]
theorem v0_220_pair : verseCount .Arabic v0_220 = 25 ∧ verseTotal .Arabic v0_220 = 1256 := ⟨rfl, rfl⟩

/-- 26:222 (Pym 17, 1300). -/
def v0_221 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Alif, .Fa, .Alif, .Kaf],
    [.Alif, .Tha, .Ya, .Mim]
  ]
theorem v0_221_pair : verseCount .Arabic v0_221 = 17 ∧ verseTotal .Arabic v0_221 = 1300 := ⟨rfl, rfl⟩

/-- 26:223 (Pym 23, 1948). -/
def v0_222 : VerseOf .Arabic := [
    [.Ya, .Lam, .Qaf, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_222_pair : verseCount .Arabic v0_222 = 23 ∧ verseTotal .Arabic v0_222 = 1948 := ⟨rfl, rfl⟩

/-- 26:224 (Pym 21, 2230). -/
def v0_223 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Shin, .Ain, .Ra, .Alif, .Alif],
    [.Ya, .Ta, .Ba, .Ain, .Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Waw, .Waw, .Nun]
  ]
theorem v0_223_pair : verseCount .Arabic v0_223 = 21 ∧ verseTotal .Arabic v0_223 = 2230 := ⟨rfl, rfl⟩

/-- 26:225 (Pym 22, 1039). -/
def v0_224 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Waw, .Alif, .Dal],
    [.Ya, .Ha, .Ya, .Mim, .Waw, .Nun]
  ]
theorem v0_224_pair : verseCount .Arabic v0_224 = 22 ∧ verseTotal .Arabic v0_224 = 1039 := ⟨rfl, rfl⟩

/-- 26:226 (Pym 21, 622). -/
def v0_225 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_225_pair : verseCount .Arabic v0_225 = 21 ∧ verseTotal .Arabic v0_225 = 622 := ⟨rfl, rfl⟩

/-- 26:227 (Pym 92, 7768). -/
def v0_226 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Alif, .Nun, .Ta, .Sad, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Seen, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Ya],
    [.Mim, .Nun, .Qaf, .Lam, .Ba],
    [.Ya, .Nun, .Qaf, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_226_pair : verseCount .Arabic v0_226 = 92 ∧ verseTotal .Arabic v0_226 = 7768 := ⟨rfl, rfl⟩
