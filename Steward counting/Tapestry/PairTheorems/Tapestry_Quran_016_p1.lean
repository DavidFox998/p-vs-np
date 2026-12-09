/-!
# The Tapestry — Quran 016, part 1 of 1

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


/-- 16:1 (Pym 61, 3929). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Ta, .Ya],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Ha],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Waw, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 61 ∧ verseTotal .Arabic v0_0 = 3929 := ⟨rfl, rfl⟩

/-- 16:2 (Pym 68, 3354). -/
def v0_1 : VerseOf .Arabic := [
    [.Ya, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ba, .Alif, .Lam, .Ra, .Waw, .Hha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Alif, .Nun],
    [.Alif, .Nun, .Dhal, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 68 ∧ verseTotal .Arabic v0_1 = 3354 := ⟨rfl, rfl⟩

/-- 16:3 (Pym 36, 3656). -/
def v0_2 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 36 ∧ verseTotal .Arabic v0_2 = 3656 := ⟨rfl, rfl⟩

/-- 16:4 (Pym 30, 2792). -/
def v0_3 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Waw],
    [.Kha, .Sad, .Ya, .Mim],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 30 ∧ verseTotal .Arabic v0_3 = 2792 := ⟨rfl, rfl⟩

/-- 16:5 (Pym 40, 2062). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Kha, .Lam, .Qaf, .Ha, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Dal, .Fa, .Alif],
    [.Waw, .Mim, .Nun, .Alif, .Fa, .Ain],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 40 ∧ verseTotal .Arabic v0_4 = 2062 := ⟨rfl, rfl⟩

/-- 16:6 (Pym 31, 1806). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Jim, .Mim, .Alif, .Lam],
    [.Hha, .Ya, .Nun],
    [.Ta, .Ra, .Ya, .Hha, .Waw, .Nun],
    [.Waw, .Hha, .Ya, .Nun],
    [.Ta, .Seen, .Ra, .Hha, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 31 ∧ verseTotal .Arabic v0_5 = 1806 := ⟨rfl, rfl⟩

/-- 16:7 (Pym 59, 4398). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Ta, .Hha, .Mim, .Lam],
    [.Alif, .Tha, .Qaf, .Alif, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ba, .Lam, .Dal],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Seen],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 59 ∧ verseTotal .Arabic v0_6 = 4398 := ⟨rfl, rfl⟩

/-- 16:8 (Pym 48, 4198). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Kha, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Ba, .Ghain, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Hha, .Mim, .Ya, .Ra],
    [.Lam, .Ta, .Ra, .Kaf, .Ba, .Waw, .Ha, .Alif],
    [.Waw, .Zay, .Ya, .Nun, .Ha],
    [.Waw, .Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 48 ∧ verseTotal .Arabic v0_7 = 4198 := ⟨rfl, rfl⟩

/-- 16:9 (Pym 44, 1443). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Sad, .Dal],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Jim, .Alif, .Ya, .Ra],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Lam, .Ha, .Dal, .Alif, .Kaf, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 44 ∧ verseTotal .Arabic v0_8 = 1443 := ⟨rfl, rfl⟩

/-- 16:10 (Pym 47, 3058). -/
def v0_9 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun, .Ha],
    [.Shin, .Ra, .Alif, .Ba],
    [.Waw, .Mim, .Nun, .Ha],
    [.Shin, .Jim, .Ra],
    [.Fa, .Ya, .Ha],
    [.Ta, .Seen, .Ya, .Mim, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 47 ∧ verseTotal .Arabic v0_9 = 3058 := ⟨rfl, rfl⟩

/-- 16:11 (Pym 71, 5462). -/
def v0_10 : VerseOf .Arabic := [
    [.Ya, .Nun, .Ba, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Alif, .Lam, .Zay, .Ra, .Ain],
    [.Waw, .Alif, .Lam, .Zay, .Ya, .Ta, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Nun, .Kha, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Ain, .Nun, .Alif, .Ba],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 71 ∧ verseTotal .Arabic v0_10 = 5462 := ⟨rfl, rfl⟩

/-- 16:12 (Pym 71, 5624). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Nun, .Jim, .Waw, .Mim],
    [.Mim, .Seen, .Kha, .Ra, .Alif, .Ta],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 71 ∧ verseTotal .Arabic v0_11 = 5624 := ⟨rfl, rfl⟩

/-- 16:13 (Pym 49, 5503). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Dhal, .Ra, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Kha, .Ta, .Lam, .Fa, .Alif],
    [.Alif, .Lam, .Waw, .Alif, .Nun, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 49 ∧ verseTotal .Arabic v0_12 = 5503 := ⟨rfl, rfl⟩

/-- 16:14 (Pym 100, 10860). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Seen, .Kha, .Ra],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Lam, .Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun, .Ha],
    [.Lam, .Hha, .Mim, .Alif],
    [.Tta, .Ra, .Ya, .Alif],
    [.Waw, .Ta, .Seen, .Ta, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun, .Ha],
    [.Hha, .Lam, .Ya, .Ha],
    [.Ta, .Lam, .Ba, .Seen, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Mim, .Waw, .Alif, .Kha, .Ra],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 100 ∧ verseTotal .Arabic v0_13 = 10860 := ⟨rfl, rfl⟩

/-- 16:15 (Pym 49, 3531). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ta, .Mim, .Ya, .Dal],
    [.Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ha, .Alif, .Ra, .Alif],
    [.Waw, .Seen, .Ba, .Lam, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 49 ∧ verseTotal .Arabic v0_14 = 3531 := ⟨rfl, rfl⟩

/-- 16:16 (Pym 22, 1200). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Alif, .Mim, .Alif, .Ta],
    [.Waw, .Ba, .Alif, .Lam, .Nun, .Jim, .Mim],
    [.Ha, .Mim],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 22 ∧ verseTotal .Arabic v0_15 = 1200 := ⟨rfl, rfl⟩

/-- 16:17 (Pym 27, 3280). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Kaf, .Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 27 ∧ verseTotal .Arabic v0_16 = 3280 := ⟨rfl, rfl⟩

/-- 16:18 (Pym 39, 3001). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Dal, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ta, .Hha, .Sad, .Waw, .Ha, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 39 ∧ verseTotal .Arabic v0_17 = 3001 := ⟨rfl, rfl⟩

/-- 16:19 (Pym 25, 1632). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Seen, .Ra, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ain, .Lam, .Nun, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 25 ∧ verseTotal .Arabic v0_18 = 1632 := ⟨rfl, rfl⟩

/-- 16:20 (Pym 41, 3148). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Qaf, .Waw, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Kha, .Lam, .Qaf, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 41 ∧ verseTotal .Arabic v0_19 = 3148 := ⟨rfl, rfl⟩

/-- 16:21 (Pym 32, 3062). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Mim, .Waw, .Alif, .Ta],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Hha, .Ya, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun],
    [.Alif, .Ya, .Alif, .Nun],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 32 ∧ verseTotal .Arabic v0_20 = 3062 := ⟨rfl, rfl⟩

/-- 16:22 (Pym 55, 3381). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Nun, .Kaf, .Ra, .Ha],
    [.Waw, .Ha, .Mim],
    [.Mim, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 55 ∧ verseTotal .Arabic v0_21 = 3381 := ⟨rfl, rfl⟩

/-- 16:23 (Pym 49, 2091). -/
def v0_22 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Jim, .Ra, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ya, .Seen, .Ra, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Nun, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Kaf, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 49 ∧ verseTotal .Arabic v0_22 = 2091 := ⟨rfl, rfl⟩

/-- 16:24 (Pym 40, 2562). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 40 ∧ verseTotal .Arabic v0_23 = 2562 := ⟨rfl, rfl⟩

/-- 16:25 (Pym 69, 4527). -/
def v0_24 : VerseOf .Arabic := [
    [.Lam, .Ya, .Hha, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Zay, .Alif, .Ra, .Ha, .Mim],
    [.Kaf, .Alif, .Mim, .Lam, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Waw, .Zay, .Alif, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dad, .Lam, .Waw, .Nun, .Ha, .Mim],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Alif],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Zay, .Ra, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 69 ∧ verseTotal .Arabic v0_24 = 4527 := ⟨rfl, rfl⟩

/-- 16:26 (Pym 86, 6598). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Nun, .Ya, .Alif, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Alif, .Ain, .Dal],
    [.Fa, .Kha, .Ra],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Qaf, .Fa],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Waw, .Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 86 ∧ verseTotal .Arabic v0_25 = 6598 := ⟨rfl, rfl⟩

/-- 16:27 (Pym 98, 7401). -/
def v0_26 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ya, .Kha, .Zay, .Ya, .Ha, .Mim],
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Ya, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Shin, .Alif, .Qaf, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Kha, .Zay, .Ya],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Waw, .Alif, .Lam, .Seen, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 98 ∧ verseTotal .Arabic v0_26 = 7401 := ⟨rfl, rfl⟩

/-- 16:28 (Pym 82, 5373). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Ta, .Waw, .Fa, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Zah, .Alif, .Lam, .Mim, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Lam, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Ain, .Mim, .Lam],
    [.Mim, .Nun],
    [.Seen, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 82 ∧ verseTotal .Arabic v0_27 = 5373 := ⟨rfl, rfl⟩

/-- 16:29 (Pym 44, 3114). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Lam, .Ba, .Ya, .Seen],
    [.Mim, .Tha, .Waw, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Kaf, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 44 ∧ verseTotal .Arabic v0_28 = 3114 := ⟨rfl, rfl⟩

/-- 16:30 (Pym 90, 8400). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Hha, .Seen, .Nun, .Ha],
    [.Waw, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kha, .Ya, .Ra],
    [.Waw, .Lam, .Nun, .Ain, .Mim],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 90 ∧ verseTotal .Arabic v0_29 = 8400 := ⟨rfl, rfl⟩

/-- 16:31 (Pym 67, 5166). -/
def v0_30 : VerseOf .Arabic := [
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun, .Ha, .Alif],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif, .Waw, .Nun],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 67 ∧ verseTotal .Arabic v0_30 = 5166 := ⟨rfl, rfl⟩

/-- 16:32 (Pym 64, 4324). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Ta, .Waw, .Fa, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Tta, .Ya, .Ba, .Ya, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 64 ∧ verseTotal .Arabic v0_31 = 4324 := ⟨rfl, rfl⟩

/-- 16:33 (Pym 91, 7810). -/
def v0_32 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Waw],
    [.Ya, .Alif, .Ta, .Ya],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Kaf],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Fa, .Ain, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 91 ∧ verseTotal .Arabic v0_32 = 7810 := ⟨rfl, rfl⟩

/-- 16:34 (Pym 43, 1724). -/
def v0_33 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Alif, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Hha, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 43 ∧ verseTotal .Arabic v0_33 = 1724 := ⟨rfl, rfl⟩

/-- 16:35 (Pym 118, 7465). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ain, .Ba, .Dal, .Nun, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Nun, .Hha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Hha, .Ra, .Mim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Fa, .Ain, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Ha, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 118 ∧ verseTotal .Arabic v0_34 = 7465 := ⟨rfl, rfl⟩

/-- 16:36 (Pym 122, 9433). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ba, .Ain, .Tha, .Nun, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Jim, .Ta, .Nun, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Hha, .Qaf, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam, .Ha],
    [.Fa, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 122 ∧ verseTotal .Arabic v0_35 = 9433 := ⟨rfl, rfl⟩

/-- 16:37 (Pym 46, 2714). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Hha, .Ra, .Sad],
    [.Ain, .Lam, .Ya],
    [.Ha, .Dal, .Alif, .Ha, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Dad, .Lam],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 46 ∧ verseTotal .Arabic v0_36 = 2714 := ⟨rfl, rfl⟩

/-- 16:38 (Pym 73, 3219). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Seen, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ha, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ba, .Ain, .Tha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ya, .Mim, .Waw, .Ta],
    [.Ba, .Lam, .Ya],
    [.Waw, .Ain, .Dal, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Hha, .Qaf, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 73 ∧ verseTotal .Arabic v0_37 = 3219 := ⟨rfl, rfl⟩

/-- 16:39 (Pym 53, 4430). -/
def v0_38 : VerseOf .Arabic := [
    [.Lam, .Ya, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 53 ∧ verseTotal .Arabic v0_38 = 4430 := ⟨rfl, rfl⟩

/-- 16:40 (Pym 37, 2091). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Qaf, .Waw, .Lam, .Nun, .Alif],
    [.Lam, .Shin, .Ya, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ra, .Dal, .Nun, .Alif, .Ha],
    [.Alif, .Nun],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Lam, .Ha],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 37 ∧ verseTotal .Arabic v0_39 = 2091 := ⟨rfl, rfl⟩

/-- 16:41 (Pym 78, 4475). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Lam, .Nun, .Ba, .Waw, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Hha, .Seen, .Nun, .Ha],
    [.Waw, .Lam, .Alif, .Jim, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 78 ∧ verseTotal .Arabic v0_40 = 4475 := ⟨rfl, rfl⟩

/-- 16:42 (Pym 25, 1975). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 25 ∧ verseTotal .Arabic v0_41 = 1975 := ⟨rfl, rfl⟩

/-- 16:43 (Pym 61, 3412). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Nun, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 61 ∧ verseTotal .Arabic v0_42 = 3412 := ⟨rfl, rfl⟩

/-- 16:44 (Pym 63, 3723). -/
def v0_43 : VerseOf .Arabic := [
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Zay, .Ba, .Ra],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Lam, .Ta, .Ba, .Ya, .Nun],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Alif],
    [.Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 63 ∧ verseTotal .Arabic v0_43 = 3723 := ⟨rfl, rfl⟩

/-- 16:45 (Pym 67, 6240). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Fa, .Alif, .Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Alif, .Nun],
    [.Ya, .Kha, .Seen, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Waw],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 67 ∧ verseTotal .Arabic v0_44 = 6240 := ⟨rfl, rfl⟩

/-- 16:46 (Pym 28, 2378). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ta, .Qaf, .Lam, .Ba, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Mim, .Ain, .Jim, .Zay, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 28 ∧ verseTotal .Arabic v0_45 = 2378 := ⟨rfl, rfl⟩

/-- 16:47 (Pym 31, 3527). -/
def v0_46 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ta, .Kha, .Waw, .Fa],
    [.Fa, .Alif, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 31 ∧ verseTotal .Arabic v0_46 = 3527 := ⟨rfl, rfl⟩

/-- 16:48 (Pym 67, 4764). -/
def v0_47 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Ya, .Ta, .Fa, .Ya, .Alif],
    [.Zah, .Lam, .Alif, .Lam, .Ha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Alif, .Ya, .Lam],
    [.Seen, .Jim, .Dal, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Ha, .Mim],
    [.Dal, .Alif, .Kha, .Ra, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 67 ∧ verseTotal .Arabic v0_47 = 4764 := ⟨rfl, rfl⟩

/-- 16:49 (Pym 58, 3062). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Jim, .Dal],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 58 ∧ verseTotal .Arabic v0_48 = 3062 := ⟨rfl, rfl⟩

/-- 16:50 (Pym 32, 1920). -/
def v0_49 : VerseOf .Arabic := [
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Waw, .Ya, .Fa, .Ain, .Lam, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ya, .Waw, .Mim, .Ra, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 32 ∧ verseTotal .Arabic v0_49 = 1920 := ⟨rfl, rfl⟩

/-- 16:51 (Pym 51, 3652). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Ha, .Ya, .Nun],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Fa, .Alif, .Ya, .Alif, .Ya],
    [.Fa, .Alif, .Ra, .Ha, .Ba, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 51 ∧ verseTotal .Arabic v0_50 = 3652 := ⟨rfl, rfl⟩

/-- 16:52 (Pym 48, 4298). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Alif, .Sad, .Ba, .Alif],
    [.Alif, .Fa, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 48 ∧ verseTotal .Arabic v0_51 = 4298 := ⟨rfl, rfl⟩

/-- 16:53 (Pym 43, 3819). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Ain, .Mim, .Ha],
    [.Fa, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Seen, .Kaf, .Mim],
    [.Alif, .Lam, .Dad, .Ra],
    [.Fa, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Jim, .Alif, .Ra, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 43 ∧ verseTotal .Arabic v0_52 = 3819 := ⟨rfl, rfl⟩

/-- 16:54 (Pym 38, 4930). -/
def v0_53 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Kaf, .Shin, .Fa],
    [.Alif, .Lam, .Dad, .Ra],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 38 ∧ verseTotal .Arabic v0_53 = 4930 := ⟨rfl, rfl⟩

/-- 16:55 (Pym 34, 2716). -/
def v0_54 : VerseOf .Arabic := [
    [.Lam, .Ya, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 34 ∧ verseTotal .Arabic v0_54 = 2716 := ⟨rfl, rfl⟩

/-- 16:56 (Pym 57, 3914). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Ya, .Jim, .Ain, .Lam, .Waw, .Nun],
    [.Lam, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ta, .Seen, .Alif, .Lam, .Nun],
    [.Ain, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 57 ∧ verseTotal .Arabic v0_55 = 3914 := ⟨rfl, rfl⟩

/-- 16:57 (Pym 34, 1743). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Ya, .Jim, .Ain, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ba, .Nun, .Alif, .Ta],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Shin, .Ta, .Ha, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 34 ∧ verseTotal .Arabic v0_56 = 1743 := ⟨rfl, rfl⟩

/-- 16:58 (Pym 37, 3909). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ba, .Shin, .Ra],
    [.Alif, .Hha, .Dal, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Alif, .Nun, .Tha, .Ya],
    [.Zah, .Lam],
    [.Waw, .Jim, .Ha, .Ha],
    [.Mim, .Seen, .Waw, .Dal, .Alif],
    [.Waw, .Ha, .Waw],
    [.Kaf, .Zah, .Ya, .Mim]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 37 ∧ verseTotal .Arabic v0_57 = 3909 := ⟨rfl, rfl⟩

/-- 16:59 (Pym 65, 3021). -/
def v0_58 : VerseOf .Arabic := [
    [.Ya, .Ta, .Waw, .Alif, .Ra, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Mim, .Nun],
    [.Seen, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ba, .Shin, .Ra],
    [.Ba, .Ha],
    [.Alif, .Ya, .Mim, .Seen, .Kaf, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ha, .Waw, .Nun],
    [.Alif, .Mim],
    [.Ya, .Dal, .Seen, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ta, .Ra, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 65 ∧ verseTotal .Arabic v0_58 = 3021 := ⟨rfl, rfl⟩

/-- 16:60 (Pym 58, 3585). -/
def v0_59 : VerseOf .Arabic := [
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 58 ∧ verseTotal .Arabic v0_59 = 3585 := ⟨rfl, rfl⟩

/-- 16:61 (Pym 96, 7722). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ya, .Waw, .Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Zah, .Lam, .Mim, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ya, .Waw, .Kha, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Jim, .Lam, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Alif, .Kha, .Ra, .Waw, .Nun],
    [.Seen, .Alif, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Qaf, .Dal, .Mim, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 96 ∧ verseTotal .Arabic v0_60 = 7722 := ⟨rfl, rfl⟩

/-- 16:62 (Pym 71, 3941). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Ya, .Jim, .Ain, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ya, .Kaf, .Ra, .Ha, .Waw, .Nun],
    [.Waw, .Ta, .Sad, .Fa],
    [.Alif, .Lam, .Seen, .Nun, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Lam, .Alif],
    [.Jim, .Ra, .Mim],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Mim, .Fa, .Ra, .Tta, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 71 ∧ verseTotal .Arabic v0_61 = 3941 := ⟨rfl, rfl⟩

/-- 16:63 (Pym 72, 3320). -/
def v0_62 : VerseOf .Arabic := [
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Zay, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Ha, .Waw],
    [.Waw, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 72 ∧ verseTotal .Arabic v0_62 = 3320 := ⟨rfl, rfl⟩

/-- 16:64 (Pym 63, 3945). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 63 ∧ verseTotal .Arabic v0_63 = 3945 := ⟨rfl, rfl⟩

/-- 16:65 (Pym 61, 3441). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Hha, .Ya, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 61 ∧ verseTotal .Arabic v0_64 = 3441 := ⟨rfl, rfl⟩

/-- 16:66 (Pym 69, 4742). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Lam, .Ain, .Ba, .Ra, .Ha],
    [.Nun, .Seen, .Qaf, .Ya, .Kaf, .Mim],
    [.Mim, .Mim, .Alif],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Fa, .Ra, .Tha],
    [.Waw, .Dal, .Mim],
    [.Lam, .Ba, .Nun, .Alif],
    [.Kha, .Alif, .Lam, .Sad, .Alif],
    [.Seen, .Alif, .Ya, .Ghain, .Alif],
    [.Lam, .Lam, .Shin, .Alif, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 69 ∧ verseTotal .Arabic v0_65 = 4742 := ⟨rfl, rfl⟩

/-- 16:67 (Pym 65, 6463). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Tha, .Mim, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Kha, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Ain, .Nun, .Alif, .Ba],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Nun],
    [.Mim, .Nun, .Ha],
    [.Seen, .Kaf, .Ra, .Alif],
    [.Waw, .Ra, .Zay, .Qaf, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 65 ∧ verseTotal .Arabic v0_66 = 6463 := ⟨rfl, rfl⟩

/-- 16:68 (Pym 54, 4104). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Hha, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Hha, .Lam],
    [.Alif, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Shin, .Jim, .Ra],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ya, .Ain, .Ra, .Shin, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 54 ∧ verseTotal .Arabic v0_67 = 4104 := ⟨rfl, rfl⟩

/-- 16:69 (Pym 93, 8437). -/
def v0_68 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Kaf, .Lam, .Ya],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Fa, .Alif, .Seen, .Lam, .Kaf, .Ya],
    [.Seen, .Ba, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Dhal, .Lam, .Lam, .Alif],
    [.Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun],
    [.Ba, .Tta, .Waw, .Nun, .Ha, .Alif],
    [.Shin, .Ra, .Alif, .Ba],
    [.Mim, .Kha, .Ta, .Lam, .Fa],
    [.Alif, .Lam, .Waw, .Alif, .Nun, .Ha],
    [.Fa, .Ya, .Ha],
    [.Shin, .Fa, .Alif, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 93 ∧ verseTotal .Arabic v0_68 = 8437 := ⟨rfl, rfl⟩

/-- 16:70 (Pym 74, 5091). -/
def v0_69 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Ta, .Waw, .Fa, .Alif, .Kaf, .Mim],
    [.Waw, .Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ra, .Dal],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ra, .Dhal, .Lam],
    [.Alif, .Lam, .Ain, .Mim, .Ra],
    [.Lam, .Kaf, .Ya],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Ba, .Ain, .Dal],
    [.Ain, .Lam, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 74 ∧ verseTotal .Arabic v0_69 = 5091 := ⟨rfl, rfl⟩

/-- 16:71 (Pym 92, 7193). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Dad, .Lam],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Fa, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Dad, .Lam, .Waw, .Alif],
    [.Ba, .Ra, .Alif, .Dal, .Ya],
    [.Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Fa, .Ba, .Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Hha, .Dal, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 92 ∧ verseTotal .Arabic v0_70 = 7193 := ⟨rfl, rfl⟩

/-- 16:72 (Pym 98, 3486). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim],
    [.Ba, .Nun, .Ya, .Nun],
    [.Waw, .Hha, .Fa, .Dal, .Ha],
    [.Waw, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Alif, .Fa, .Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Ba, .Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Mim],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 98 ∧ verseTotal .Arabic v0_71 = 3486 := ⟨rfl, rfl⟩

/-- 16:73 (Pym 62, 3559). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 62 ∧ verseTotal .Arabic v0_72 = 3559 := ⟨rfl, rfl⟩

/-- 16:74 (Pym 42, 3579). -/
def v0_73 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Dad, .Ra, .Ba, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 42 ∧ verseTotal .Arabic v0_73 = 3579 := ⟨rfl, rfl⟩

/-- 16:75 (Pym 103, 6248). -/
def v0_74 : VerseOf .Arabic := [
    [.Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Ain, .Ba, .Dal, .Alif],
    [.Mim, .Mim, .Lam, .Waw, .Kaf, .Alif],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha],
    [.Mim, .Nun, .Alif],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Fa, .Ha, .Waw],
    [.Ya, .Nun, .Fa, .Qaf],
    [.Mim, .Nun, .Ha],
    [.Seen, .Ra, .Alif],
    [.Waw, .Jim, .Ha, .Ra, .Alif],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Waw, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 103 ∧ verseTotal .Arabic v0_74 = 6248 := ⟨rfl, rfl⟩

/-- 16:76 (Pym 109, 6563). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Ra, .Jim, .Lam, .Ya, .Nun],
    [.Alif, .Hha, .Dal, .Ha, .Mim, .Alif],
    [.Alif, .Ba, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Mim, .Waw, .Lam, .Alif, .Ha],
    [.Alif, .Ya, .Nun, .Mim, .Alif],
    [.Ya, .Waw, .Jim, .Ha, .Ha],
    [.Lam, .Alif],
    [.Ya, .Alif, .Ta],
    [.Ba, .Kha, .Ya, .Ra],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Ha, .Waw],
    [.Waw, .Mim, .Nun],
    [.Ya, .Alif, .Mim, .Ra],
    [.Ba, .Alif, .Lam, .Ain, .Dal, .Lam],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 109 ∧ verseTotal .Arabic v0_75 = 6563 := ⟨rfl, rfl⟩

/-- 16:77 (Pym 71, 4791). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Ghain, .Ya, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Hha],
    [.Alif, .Lam, .Ba, .Sad, .Ra],
    [.Alif, .Waw],
    [.Ha, .Waw],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 71 ∧ verseTotal .Arabic v0_76 = 4791 := ⟨rfl, rfl⟩

/-- 16:78 (Pym 75, 4582). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Tta, .Waw, .Nun],
    [.Alif, .Mim, .Ha, .Alif, .Ta, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Fa, .Ya, .Dal, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 75 ∧ verseTotal .Arabic v0_77 = 4582 := ⟨rfl, rfl⟩

/-- 16:79 (Pym 68, 4107). -/
def v0_78 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Mim, .Seen, .Kha, .Ra, .Alif, .Ta],
    [.Fa, .Ya],
    [.Jim, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Mim, .Seen, .Kaf, .Ha, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 68 ∧ verseTotal .Arabic v0_78 = 4107 := ⟨rfl, rfl⟩

/-- 16:80 (Pym 119, 8026). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Seen, .Kaf, .Nun, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Jim, .Lam, .Waw, .Dal],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Ta, .Seen, .Ta, .Kha, .Fa, .Waw, .Nun, .Ha, .Alif],
    [.Ya, .Waw, .Mim],
    [.Zah, .Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Qaf, .Alif, .Mim, .Ta, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Alif, .Sad, .Waw, .Alif, .Fa, .Ha, .Alif],
    [.Waw, .Alif, .Waw, .Ba, .Alif, .Ra, .Ha, .Alif],
    [.Waw, .Alif, .Shin, .Ain, .Alif, .Ra, .Ha, .Alif],
    [.Alif, .Tha, .Alif, .Tha, .Alif],
    [.Waw, .Mim, .Ta, .Alif, .Ain, .Alif],
    [.Alif, .Lam, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 119 ∧ verseTotal .Arabic v0_79 = 8026 := ⟨rfl, rfl⟩

/-- 16:81 (Pym 110, 7561). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Zah, .Lam, .Alif, .Lam, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Alif, .Kaf, .Nun, .Alif, .Nun, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Seen, .Ra, .Alif, .Ba, .Ya, .Lam],
    [.Ta, .Qaf, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Ra],
    [.Waw, .Seen, .Ra, .Alif, .Ba, .Ya, .Lam],
    [.Ta, .Qaf, .Ya, .Kaf, .Mim],
    [.Ba, .Alif, .Seen, .Kaf, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Ta, .Mim],
    [.Nun, .Ain, .Mim, .Ta, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 110 ∧ verseTotal .Arabic v0_80 = 7561 := ⟨rfl, rfl⟩

/-- 16:82 (Pym 29, 2073). -/
def v0_81 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 29 ∧ verseTotal .Arabic v0_81 = 2073 := ⟨rfl, rfl⟩

/-- 16:83 (Pym 39, 3084). -/
def v0_82 : VerseOf .Arabic := [
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun],
    [.Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ya, .Nun, .Kaf, .Ra, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 39 ∧ verseTotal .Arabic v0_82 = 3084 := ⟨rfl, rfl⟩

/-- 16:84 (Pym 51, 4734). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Nun, .Ba, .Ain, .Tha],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Dhal, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ain, .Ta, .Ba, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 51 ∧ verseTotal .Arabic v0_83 = 4734 := ⟨rfl, rfl⟩

/-- 16:85 (Pym 45, 5835). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Fa, .Lam, .Alif],
    [.Ya, .Kha, .Fa, .Fa],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 45 ∧ verseTotal .Arabic v0_84 = 5835 := ⟨rfl, rfl⟩

/-- 16:86 (Pym 91, 6370). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Shin, .Ra, .Kaf, .Alif, .Alif, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Shin, .Ra, .Kaf, .Alif, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Dal, .Ain, .Waw],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Kaf],
    [.Fa, .Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 91 ∧ verseTotal .Arabic v0_85 = 6370 := ⟨rfl, rfl⟩

/-- 16:87 (Pym 43, 3044). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Lam, .Seen, .Lam, .Mim],
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 43 ∧ verseTotal .Arabic v0_86 = 3044 := ⟨rfl, rfl⟩

/-- 16:88 (Pym 59, 3695). -/
def v0_87 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Zay, .Dal, .Nun, .Alif, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Fa, .Waw, .Qaf],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Seen, .Dal, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 59 ∧ verseTotal .Arabic v0_87 = 3695 := ⟨rfl, rfl⟩

/-- 16:89 (Pym 103, 4911). -/
def v0_88 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Nun, .Ba, .Ain, .Tha],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Jim, .Ya, .Nun, .Alif],
    [.Ba, .Kaf],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Waw, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ta, .Ba, .Ya, .Alif, .Nun, .Alif],
    [.Lam, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Ba, .Shin, .Ra, .Ya],
    [.Lam, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 103 ∧ verseTotal .Arabic v0_88 = 4911 := ⟨rfl, rfl⟩

/-- 16:90 (Pym 81, 6758). -/
def v0_89 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif, .Mim, .Ra],
    [.Ba, .Alif, .Lam, .Ain, .Dal, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Hha, .Seen, .Alif, .Nun],
    [.Waw, .Alif, .Ya, .Ta, .Alif, .Alif],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Ya, .Nun, .Ha, .Ya],
    [.Ain, .Nun],
    [.Alif, .Lam, .Fa, .Hha, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Ghain, .Ya],
    [.Ya, .Ain, .Zah, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 81 ∧ verseTotal .Arabic v0_89 = 6758 := ⟨rfl, rfl⟩

/-- 16:91 (Pym 89, 5492). -/
def v0_90 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Fa, .Waw, .Alif],
    [.Ba, .Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Ain, .Alif, .Ha, .Dal, .Ta, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Qaf, .Dad, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Ba, .Ain, .Dal],
    [.Ta, .Waw, .Kaf, .Ya, .Dal, .Ha, .Alif],
    [.Waw, .Qaf, .Dal],
    [.Jim, .Ain, .Lam, .Ta, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Kaf, .Fa, .Ya, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 89 ∧ verseTotal .Arabic v0_90 = 5492 := ⟨rfl, rfl⟩

/-- 16:92 (Pym 131, 11212). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Ta, .Ya],
    [.Nun, .Qaf, .Dad, .Ta],
    [.Ghain, .Zay, .Lam, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Qaf, .Waw, .Ha],
    [.Alif, .Nun, .Kaf, .Alif, .Tha, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Nun],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Dal, .Kha, .Lam, .Alif],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Alif, .Mim, .Ha],
    [.Ha, .Ya],
    [.Alif, .Ra, .Ba, .Ya],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ha],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ba, .Lam, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Waw, .Lam, .Ya, .Ba, .Ya, .Nun, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ta, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 131 ∧ verseTotal .Arabic v0_91 = 11212 := ⟨rfl, rfl⟩

/-- 16:93 (Pym 68, 4252). -/
def v0_92 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ya, .Dad, .Lam],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Lam, .Ta, .Seen, .Alif, .Lam, .Nun],
    [.Ain, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 68 ∧ verseTotal .Arabic v0_92 = 4252 := ⟨rfl, rfl⟩

/-- 16:94 (Pym 83, 8789). -/
def v0_93 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Dal, .Kha, .Lam, .Alif],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Fa, .Ta, .Zay, .Lam],
    [.Qaf, .Dal, .Mim],
    [.Ba, .Ain, .Dal],
    [.Tha, .Ba, .Waw, .Ta, .Ha, .Alif],
    [.Waw, .Ta, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Sad, .Dal, .Dal, .Ta, .Mim],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 83 ∧ verseTotal .Arabic v0_93 = 8789 := ⟨rfl, rfl⟩

/-- 16:95 (Pym 57, 4603). -/
def v0_94 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Ba, .Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 57 ∧ verseTotal .Arabic v0_94 = 4603 := ⟨rfl, rfl⟩

/-- 16:96 (Pym 64, 2650). -/
def v0_95 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ain, .Nun, .Dal, .Kaf, .Mim],
    [.Ya, .Nun, .Fa, .Dal],
    [.Waw, .Mim, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Qaf],
    [.Waw, .Lam, .Nun, .Jim, .Zay, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ba, .Alif, .Hha, .Seen, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 64 ∧ verseTotal .Arabic v0_95 = 2650 := ⟨rfl, rfl⟩

/-- 16:97 (Pym 76, 3280). -/
def v0_96 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Waw],
    [.Alif, .Nun, .Tha, .Ya],
    [.Waw, .Ha, .Waw],
    [.Mim, .Waw, .Mim, .Nun],
    [.Fa, .Lam, .Nun, .Hha, .Ya, .Ya, .Nun, .Ha],
    [.Hha, .Ya, .Alif, .Ha],
    [.Tta, .Ya, .Ba, .Ha],
    [.Waw, .Lam, .Nun, .Jim, .Zay, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ba, .Alif, .Hha, .Seen, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 76 ∧ verseTotal .Arabic v0_96 = 3280 := ⟨rfl, rfl⟩

/-- 16:98 (Pym 40, 4019). -/
def v0_97 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Qaf, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Fa, .Alif, .Seen, .Ta, .Ain, .Dhal],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Ra, .Jim, .Ya, .Mim]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 40 ∧ verseTotal .Arabic v0_97 = 4019 := ⟨rfl, rfl⟩

/-- 16:99 (Pym 41, 2225). -/
def v0_98 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 41 ∧ verseTotal .Arabic v0_98 = 2225 := ⟨rfl, rfl⟩

/-- 16:100 (Pym 41, 3120). -/
def v0_99 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Waw, .Lam, .Waw, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ba, .Ha],
    [.Mim, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 41 ∧ verseTotal .Arabic v0_99 = 3120 := ⟨rfl, rfl⟩

/-- 16:101 (Pym 67, 3727). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ba, .Dal, .Lam, .Nun, .Alif],
    [.Alif, .Ya, .Ha],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Alif, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Nun, .Zay, .Lam],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Fa, .Ta, .Ra],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 67 ∧ verseTotal .Arabic v0_100 = 3727 := ⟨rfl, rfl⟩

/-- 16:102 (Pym 56, 3748). -/
def v0_101 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Nun, .Zay, .Lam, .Ha],
    [.Ra, .Waw, .Hha],
    [.Alif, .Lam, .Qaf, .Dal, .Seen],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Ya, .Tha, .Ba, .Ta],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ba, .Shin, .Ra, .Ya],
    [.Lam, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 56 ∧ verseTotal .Arabic v0_101 = 3748 := ⟨rfl, rfl⟩

/-- 16:103 (Pym 69, 3774). -/
def v0_102 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Nun, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Ha],
    [.Ba, .Shin, .Ra],
    [.Lam, .Seen, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Lam, .Hha, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Ain, .Jim, .Mim, .Ya],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Lam, .Seen, .Alif, .Nun],
    [.Ain, .Ra, .Ba, .Ya],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 69 ∧ verseTotal .Arabic v0_102 = 3774 := ⟨rfl, rfl⟩

/-- 16:104 (Pym 48, 2621). -/
def v0_103 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 48 ∧ verseTotal .Arabic v0_103 = 2621 := ⟨rfl, rfl⟩

/-- 16:105 (Pym 52, 3937). -/
def v0_104 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 52 ∧ verseTotal .Arabic v0_104 = 3937 := ⟨rfl, rfl⟩

/-- 16:106 (Pym 94, 6905). -/
def v0_105 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Kaf, .Ra, .Ha],
    [.Waw, .Qaf, .Lam, .Ba, .Ha],
    [.Mim, .Tta, .Mim, .Ya, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Shin, .Ra, .Hha],
    [.Ba, .Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Sad, .Dal, .Ra, .Alif],
    [.Fa, .Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ghain, .Dad, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 94 ∧ verseTotal .Arabic v0_105 = 6905 := ⟨rfl, rfl⟩

/-- 16:107 (Pym 62, 3176). -/
def v0_106 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Seen, .Ta, .Hha, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 62 ∧ verseTotal .Arabic v0_106 = 3176 := ⟨rfl, rfl⟩

/-- 16:108 (Pym 56, 3180). -/
def v0_107 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Tta, .Ba, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Seen, .Mim, .Ain, .Ha, .Mim],
    [.Waw, .Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 56 ∧ verseTotal .Arabic v0_107 = 3180 := ⟨rfl, rfl⟩

/-- 16:109 (Pym 27, 2290). -/
def v0_108 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Jim, .Ra, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 27 ∧ verseTotal .Arabic v0_108 = 2290 := ⟨rfl, rfl⟩

/-- 16:110 (Pym 65, 5477). -/
def v0_109 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Fa, .Ta, .Nun, .Waw, .Alif],
    [.Tha, .Mim],
    [.Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Waw, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Alif],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 65 ∧ verseTotal .Arabic v0_109 = 5477 := ⟨rfl, rfl⟩

/-- 16:111 (Pym 51, 4302). -/
def v0_110 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Alif, .Ta, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ta, .Jim, .Alif, .Dal, .Lam],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha, .Alif],
    [.Waw, .Ta, .Waw, .Fa, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Ta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 51 ∧ verseTotal .Arabic v0_110 = 4302 := ⟨rfl, rfl⟩

/-- 16:112 (Pym 107, 8163). -/
def v0_111 : VerseOf .Arabic := [
    [.Waw, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Mim, .Nun, .Ha],
    [.Mim, .Tta, .Mim, .Ya, .Nun, .Ha],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Alif],
    [.Ra, .Zay, .Qaf, .Ha, .Alif],
    [.Ra, .Ghain, .Dal, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Fa, .Kaf, .Fa, .Ra, .Ta],
    [.Ba, .Alif, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Dhal, .Alif, .Qaf, .Ha, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ba, .Alif, .Seen],
    [.Alif, .Lam, .Jim, .Waw, .Ain],
    [.Waw, .Alif, .Lam, .Kha, .Waw, .Fa],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Sad, .Nun, .Ain, .Waw, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 107 ∧ verseTotal .Arabic v0_111 = 8163 := ⟨rfl, rfl⟩

/-- 16:113 (Pym 44, 4742). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Ha, .Mim],
    [.Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 44 ∧ verseTotal .Arabic v0_112 = 4742 := ⟨rfl, rfl⟩

/-- 16:114 (Pym 57, 3013). -/
def v0_113 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Lam, .Alif, .Lam, .Alif],
    [.Tta, .Ya, .Ba, .Alif],
    [.Waw, .Alif, .Shin, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Ya, .Alif, .Ha],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 57 ∧ verseTotal .Arabic v0_113 = 3013 := ⟨rfl, rfl⟩

/-- 16:115 (Pym 84, 8701). -/
def v0_114 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Ya, .Ta, .Ha],
    [.Waw, .Alif, .Lam, .Dal, .Mim],
    [.Waw, .Lam, .Hha, .Mim],
    [.Alif, .Lam, .Kha, .Nun, .Zay, .Ya, .Ra],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ha, .Lam],
    [.Lam, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Fa, .Mim, .Nun],
    [.Alif, .Dad, .Tta, .Ra],
    [.Ghain, .Ya, .Ra],
    [.Ba, .Alif, .Ghain],
    [.Waw, .Lam, .Alif],
    [.Ain, .Alif, .Dal],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 84 ∧ verseTotal .Arabic v0_114 = 8701 := ⟨rfl, rfl⟩

/-- 16:116 (Pym 94, 9089). -/
def v0_115 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ta, .Sad, .Fa],
    [.Alif, .Lam, .Seen, .Nun, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Ha, .Dhal, .Alif],
    [.Hha, .Lam, .Alif, .Lam],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Hha, .Ra, .Alif, .Mim],
    [.Lam, .Ta, .Fa, .Ta, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 94 ∧ verseTotal .Arabic v0_115 = 9089 := ⟨rfl, rfl⟩

/-- 16:117 (Pym 20, 1616). -/
def v0_116 : VerseOf .Arabic := [
    [.Mim, .Ta, .Alif, .Ain],
    [.Qaf, .Lam, .Ya, .Lam],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 20 ∧ verseTotal .Arabic v0_116 = 1616 := ⟨rfl, rfl⟩

/-- 16:118 (Pym 66, 4516). -/
def v0_117 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Hha, .Ra, .Mim, .Nun, .Alif],
    [.Mim, .Alif],
    [.Qaf, .Sad, .Sad, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 66 ∧ verseTotal .Arabic v0_117 = 4516 := ⟨rfl, rfl⟩

/-- 16:119 (Pym 71, 5951). -/
def v0_118 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Ba, .Jim, .Ha, .Alif, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Alif],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 71 ∧ verseTotal .Arabic v0_118 = 5951 := ⟨rfl, rfl⟩

/-- 16:120 (Pym 43, 2040). -/
def v0_119 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Mim, .Ha],
    [.Qaf, .Alif, .Nun, .Ta, .Alif],
    [.Lam, .Lam, .Ha],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 43 ∧ verseTotal .Arabic v0_119 = 2040 := ⟨rfl, rfl⟩

/-- 16:121 (Pym 35, 2142). -/
def v0_120 : VerseOf .Arabic := [
    [.Shin, .Alif, .Kaf, .Ra, .Alif],
    [.Lam, .Alif, .Nun, .Ain, .Mim, .Ha],
    [.Alif, .Jim, .Ta, .Ba, .Alif, .Ha],
    [.Waw, .Ha, .Dal, .Alif, .Ha],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 35 ∧ verseTotal .Arabic v0_120 = 2142 := ⟨rfl, rfl⟩

/-- 16:122 (Pym 42, 2111). -/
def v0_121 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Hha, .Seen, .Nun, .Ha],
    [.Waw, .Alif, .Nun, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 42 ∧ verseTotal .Arabic v0_121 = 2111 := ⟨rfl, rfl⟩

/-- 16:123 (Pym 49, 2543). -/
def v0_122 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 49 ∧ verseTotal .Arabic v0_122 = 2543 := ⟨rfl, rfl⟩

/-- 16:124 (Pym 75, 5019). -/
def v0_123 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Seen, .Ba, .Ta],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 75 ∧ verseTotal .Arabic v0_123 = 5019 := ⟨rfl, rfl⟩

/-- 16:125 (Pym 91, 4698). -/
def v0_124 : VerseOf .Arabic := [
    [.Alif, .Dal, .Ain],
    [.Alif, .Lam, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Ain, .Zah, .Ha],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Waw, .Jim, .Alif, .Dal, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 91 ∧ verseTotal .Arabic v0_124 = 4698 := ⟨rfl, rfl⟩

/-- 16:126 (Pym 53, 4260). -/
def v0_125 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ta, .Mim],
    [.Fa, .Ain, .Alif, .Qaf, .Ba, .Waw, .Alif],
    [.Ba, .Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Ain, .Waw, .Qaf, .Ba, .Ta, .Mim],
    [.Ba, .Ha],
    [.Waw, .Lam, .Ya, .Nun],
    [.Sad, .Ba, .Ra, .Ta, .Mim],
    [.Lam, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 53 ∧ verseTotal .Arabic v0_125 = 4260 := ⟨rfl, rfl⟩

/-- 16:127 (Pym 51, 3279). -/
def v0_126 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Ba, .Ra],
    [.Waw, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf],
    [.Fa, .Ya],
    [.Dad, .Ya, .Qaf],
    [.Mim, .Mim, .Alif],
    [.Ya, .Mim, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 51 ∧ verseTotal .Arabic v0_126 = 3279 := ⟨rfl, rfl⟩

/-- 16:128 (Pym 32, 2582). -/
def v0_127 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Mim, .Hha, .Seen, .Nun, .Waw, .Nun]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 32 ∧ verseTotal .Arabic v0_127 = 2582 := ⟨rfl, rfl⟩
