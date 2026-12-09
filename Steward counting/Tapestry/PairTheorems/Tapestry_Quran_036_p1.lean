/-!
# The Tapestry — Quran 036, part 1 of 1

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


/-- 36:1 (Pym 21, 856). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Seen]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 856 := ⟨rfl, rfl⟩

/-- 36:2 (Pym 13, 497). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 497 := ⟨rfl, rfl⟩

/-- 36:3 (Pym 14, 612). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 14 ∧ verseTotal .Arabic v0_2 = 612 := ⟨rfl, rfl⟩

/-- 36:4 (Pym 13, 1060). -/
def v0_3 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 13 ∧ verseTotal .Arabic v0_3 = 1060 := ⟨rfl, rfl⟩

/-- 36:5 (Pym 17, 911). -/
def v0_4 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 17 ∧ verseTotal .Arabic v0_4 = 911 := ⟨rfl, rfl⟩

/-- 36:6 (Pym 30, 3866). -/
def v0_5 : VerseOf .Arabic := [
    [.Lam, .Ta, .Nun, .Dhal, .Ra],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Dhal, .Ra],
    [.Alif, .Ba, .Alif, .Waw, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 30 ∧ verseTotal .Arabic v0_5 = 3866 := ⟨rfl, rfl⟩

/-- 36:7 (Pym 30, 1603). -/
def v0_6 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Hha, .Qaf],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 30 ∧ verseTotal .Arabic v0_6 = 1603 := ⟨rfl, rfl⟩

/-- 36:8 (Pym 45, 3014). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ain, .Nun, .Alif, .Qaf, .Ha, .Mim],
    [.Alif, .Ghain, .Lam, .Alif, .Lam, .Alif],
    [.Fa, .Ha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Dhal, .Qaf, .Alif, .Nun],
    [.Fa, .Ha, .Mim],
    [.Mim, .Qaf, .Mim, .Hha, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 45 ∧ verseTotal .Arabic v0_7 = 3014 := ⟨rfl, rfl⟩

/-- 36:9 (Pym 51, 3364). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Seen, .Dal, .Alif],
    [.Waw, .Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Seen, .Dal, .Alif],
    [.Fa, .Alif, .Ghain, .Shin, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 51 ∧ verseTotal .Arabic v0_8 = 3364 := ⟨rfl, rfl⟩

/-- 36:10 (Pym 36, 3325). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Seen, .Waw, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Alif, .Nun, .Dhal, .Ra, .Ta, .Ha, .Mim],
    [.Alif, .Mim],
    [.Lam, .Mim],
    [.Ta, .Nun, .Dhal, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 36 ∧ verseTotal .Arabic v0_9 = 3325 := ⟨rfl, rfl⟩

/-- 36:11 (Pym 54, 7640). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Nun, .Dhal, .Ra],
    [.Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Kha, .Shin, .Ya],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Fa, .Ba, .Shin, .Ra, .Ha],
    [.Ba, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Alif, .Jim, .Ra],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 54 ∧ verseTotal .Arabic v0_10 = 7640 := ⟨rfl, rfl⟩

/-- 36:12 (Pym 58, 2954). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Nun, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Nun, .Kaf, .Ta, .Ba],
    [.Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Waw, .Alif],
    [.Waw, .Alif, .Tha, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Alif, .Hha, .Sad, .Ya, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Alif, .Mim, .Alif, .Mim],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 58 ∧ verseTotal .Arabic v0_11 = 2954 := ⟨rfl, rfl⟩

/-- 36:13 (Pym 38, 3232). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dad, .Ra, .Ba],
    [.Lam, .Ha, .Mim],
    [.Mim, .Tha, .Lam, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 38 ∧ verseTotal .Arabic v0_12 = 3232 := ⟨rfl, rfl⟩

/-- 36:14 (Pym 57, 4599). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha, .Mim, .Alif],
    [.Fa, .Ain, .Zay, .Zay, .Nun, .Alif],
    [.Ba, .Tha, .Alif, .Lam, .Tha],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 57 ∧ verseTotal .Arabic v0_13 = 4599 := ⟨rfl, rfl⟩

/-- 36:15 (Pym 55, 4442). -/
def v0_14 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 55 ∧ verseTotal .Arabic v0_14 = 4442 := ⟨rfl, rfl⟩

/-- 36:16 (Pym 28, 1110). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 28 ∧ verseTotal .Arabic v0_15 = 1110 := ⟨rfl, rfl⟩

/-- 36:17 (Pym 23, 1437). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 23 ∧ verseTotal .Arabic v0_16 = 1437 := ⟨rfl, rfl⟩

/-- 36:18 (Pym 55, 3578). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ta, .Tta, .Ya, .Ra, .Nun, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ta, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Lam, .Nun, .Ra, .Jim, .Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Ya, .Mim, .Seen, .Nun, .Kaf, .Mim],
    [.Mim, .Nun, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 55 ∧ verseTotal .Arabic v0_17 = 3578 := ⟨rfl, rfl⟩

/-- 36:19 (Pym 38, 3114). -/
def v0_18 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Tta, .Alif, .Ya, .Ra, .Kaf, .Mim],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Alif, .Ya, .Nun],
    [.Dhal, .Kaf, .Ra, .Ta, .Mim],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Seen, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 38 ∧ verseTotal .Arabic v0_18 = 3114 := ⟨rfl, rfl⟩

/-- 36:20 (Pym 46, 2014). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Mim, .Nun],
    [.Alif, .Qaf, .Sad, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Ra, .Jim, .Lam],
    [.Ya, .Seen, .Ain, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 46 ∧ verseTotal .Arabic v0_19 = 2014 := ⟨rfl, rfl⟩

/-- 36:21 (Pym 29, 1523). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Alif, .Jim, .Ra, .Alif],
    [.Waw, .Ha, .Mim],
    [.Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 29 ∧ verseTotal .Arabic v0_20 = 1523 := ⟨rfl, rfl⟩

/-- 36:22 (Pym 31, 2066). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Ya],
    [.Lam, .Alif],
    [.Alif, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Tta, .Ra, .Nun, .Ya],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 31 ∧ verseTotal .Arabic v0_21 = 2066 := ⟨rfl, rfl⟩

/-- 36:23 (Pym 58, 7325). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Alif, .Ta, .Kha, .Dhal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ra, .Dal, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ba, .Dad, .Ra],
    [.Lam, .Alif],
    [.Ta, .Ghain, .Nun],
    [.Ain, .Nun, .Ya],
    [.Shin, .Fa, .Alif, .Ain, .Ta, .Ha, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Qaf, .Dhal, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 58 ∧ verseTotal .Arabic v0_22 = 7325 := ⟨rfl, rfl⟩

/-- 36:24 (Pym 17, 1846). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 17 ∧ verseTotal .Arabic v0_23 = 1846 := ⟨rfl, rfl⟩

/-- 36:25 (Pym 19, 1123). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Alif, .Mim, .Nun, .Ta],
    [.Ba, .Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 19 ∧ verseTotal .Arabic v0_24 = 1123 := ⟨rfl, rfl⟩

/-- 36:26 (Pym 30, 1808). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Ya, .Lam],
    [.Alif, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta],
    [.Qaf, .Waw, .Mim, .Ya],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 30 ∧ verseTotal .Arabic v0_25 = 1808 := ⟨rfl, rfl⟩

/-- 36:27 (Pym 27, 2225). -/
def v0_26 : VerseOf .Arabic := [
    [.Ba, .Mim, .Alif],
    [.Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Kaf, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 27 ∧ verseTotal .Arabic v0_26 = 2225 := ⟨rfl, rfl⟩

/-- 36:28 (Pym 47, 1293). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Mim, .Nun],
    [.Jim, .Nun, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Nun, .Zay, .Lam, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 47 ∧ verseTotal .Arabic v0_27 = 1293 := ⟨rfl, rfl⟩

/-- 36:29 (Pym 30, 2219). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Lam, .Alif],
    [.Sad, .Ya, .Hha, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Kha, .Alif, .Mim, .Dal, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 30 ∧ verseTotal .Arabic v0_28 = 2219 := ⟨rfl, rfl⟩

/-- 36:30 (Pym 47, 2060). -/
def v0_29 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Hha, .Seen, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ba, .Alif, .Dal],
    [.Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 47 ∧ verseTotal .Arabic v0_29 = 2060 := ⟨rfl, rfl⟩

/-- 36:31 (Pym 45, 1661). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 45 ∧ verseTotal .Arabic v0_30 = 1661 := ⟨rfl, rfl⟩

/-- 36:32 (Pym 23, 1500). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Lam],
    [.Lam, .Mim, .Alif],
    [.Jim, .Mim, .Ya, .Ain],
    [.Lam, .Dal, .Ya, .Nun, .Alif],
    [.Mim, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 23 ∧ verseTotal .Arabic v0_31 = 1500 := ⟨rfl, rfl⟩

/-- 36:33 (Pym 50, 2961). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ya, .Ha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Mim, .Ya, .Ta, .Ha],
    [.Alif, .Hha, .Ya, .Ya, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Hha, .Ba, .Alif],
    [.Fa, .Mim, .Nun, .Ha],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 50 ∧ verseTotal .Arabic v0_32 = 2961 := ⟨rfl, rfl⟩

/-- 36:34 (Pym 44, 2313). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Jim, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Nun, .Kha, .Ya, .Lam],
    [.Waw, .Alif, .Ain, .Nun, .Alif, .Ba],
    [.Waw, .Fa, .Jim, .Ra, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 44 ∧ verseTotal .Arabic v0_33 = 2313 := ⟨rfl, rfl⟩

/-- 36:35 (Pym 37, 2293). -/
def v0_34 : VerseOf .Arabic := [
    [.Lam, .Ya, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Tha, .Mim, .Ra, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Ta, .Ha],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 37 ∧ verseTotal .Arabic v0_34 = 2293 := ⟨rfl, rfl⟩

/-- 36:36 (Pym 56, 4318). -/
def v0_35 : VerseOf .Arabic := [
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Zay, .Waw, .Alif, .Jim],
    [.Kaf, .Lam, .Ha, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Nun, .Ba, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 56 ∧ verseTotal .Arabic v0_35 = 4318 := ⟨rfl, rfl⟩

/-- 36:37 (Pym 37, 3213). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ya, .Ha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Nun, .Seen, .Lam, .Kha],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Mim, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 37 ∧ verseTotal .Arabic v0_36 = 3213 := ⟨rfl, rfl⟩

/-- 36:38 (Pym 39, 3686). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Ta, .Jim, .Ra, .Ya],
    [.Lam, .Mim, .Seen, .Ta, .Qaf, .Ra],
    [.Lam, .Ha, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ta, .Qaf, .Dal, .Ya, .Ra],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 39 ∧ verseTotal .Arabic v0_37 = 3686 := ⟨rfl, rfl⟩

/-- 36:39 (Pym 37, 1923). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Qaf, .Dal, .Ra, .Nun, .Alif, .Ha],
    [.Mim, .Nun, .Alif, .Zay, .Lam],
    [.Hha, .Ta, .Ya],
    [.Ain, .Alif, .Dal],
    [.Kaf, .Alif, .Lam, .Ain, .Ra, .Jim, .Waw, .Nun],
    [.Alif, .Lam, .Qaf, .Dal, .Ya, .Mim]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 37 ∧ verseTotal .Arabic v0_38 = 1923 := ⟨rfl, rfl⟩

/-- 36:40 (Pym 58, 3616). -/
def v0_39 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Ya, .Nun, .Ba, .Ghain, .Ya],
    [.Lam, .Ha, .Alif],
    [.Alif, .Nun],
    [.Ta, .Dal, .Ra, .Kaf],
    [.Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Seen, .Alif, .Ba, .Qaf],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Kaf, .Lam],
    [.Fa, .Ya],
    [.Fa, .Lam, .Kaf],
    [.Ya, .Seen, .Ba, .Hha, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 58 ∧ verseTotal .Arabic v0_39 = 3616 := ⟨rfl, rfl⟩

/-- 36:41 (Pym 35, 2319). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ya, .Ha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun, .Alif],
    [.Hha, .Mim, .Lam, .Nun, .Alif],
    [.Dhal, .Ra, .Ya, .Ta, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Shin, .Hha, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 35 ∧ verseTotal .Arabic v0_40 = 2319 := ⟨rfl, rfl⟩

/-- 36:42 (Pym 23, 1856). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Mim, .Tha, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ya, .Ra, .Kaf, .Ba, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 23 ∧ verseTotal .Arabic v0_41 = 1856 := ⟨rfl, rfl⟩

/-- 36:43 (Pym 33, 3887). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Nun, .Shin, .Alif],
    [.Nun, .Ghain, .Ra, .Qaf, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Sad, .Ra, .Ya, .Kha],
    [.Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Qaf, .Dhal, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 33 ∧ verseTotal .Arabic v0_42 = 3887 := ⟨rfl, rfl⟩

/-- 36:44 (Pym 22, 1003). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Waw, .Mim, .Ta, .Alif, .Ain, .Alif],
    [.Alif, .Lam, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 22 ∧ verseTotal .Arabic v0_43 = 1003 := ⟨rfl, rfl⟩

/-- 36:45 (Pym 45, 3330). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 45 ∧ verseTotal .Arabic v0_44 = 3330 := ⟨rfl, rfl⟩

/-- 36:46 (Pym 42, 3164). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Ain, .Ra, .Dad, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 42 ∧ verseTotal .Arabic v0_45 = 3164 := ⟨rfl, rfl⟩

/-- 36:47 (Pym 92, 6248). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Tta, .Ain, .Mim],
    [.Mim, .Nun],
    [.Lam, .Waw],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Tta, .Ain, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 92 ∧ verseTotal .Arabic v0_46 = 6248 := ⟨rfl, rfl⟩

/-- 36:48 (Pym 30, 2291). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 30 ∧ verseTotal .Arabic v0_47 = 2291 := ⟨rfl, rfl⟩

/-- 36:49 (Pym 35, 4019). -/
def v0_48 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Sad, .Ya, .Hha, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Ta, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Ya, .Kha, .Sad, .Mim, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 35 ∧ verseTotal .Arabic v0_48 = 4019 := ⟨rfl, rfl⟩

/-- 36:50 (Pym 33, 1735). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Ta, .Waw, .Sad, .Ya, .Ha],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 33 ∧ verseTotal .Arabic v0_49 = 1735 := ⟨rfl, rfl⟩

/-- 36:51 (Pym 39, 3104). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Jim, .Dal, .Alif, .Tha],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Nun, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 39 ∧ verseTotal .Arabic v0_50 = 3104 := ⟨rfl, rfl⟩

/-- 36:52 (Pym 53, 3217). -/
def v0_51 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Tha, .Nun, .Alif],
    [.Mim, .Nun],
    [.Mim, .Ra, .Qaf, .Dal, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Sad, .Dal, .Qaf],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 53 ∧ verseTotal .Arabic v0_51 = 3217 := ⟨rfl, rfl⟩

/-- 36:53 (Pym 39, 2840). -/
def v0_52 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Lam, .Alif],
    [.Sad, .Ya, .Hha, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain],
    [.Lam, .Dal, .Ya, .Nun, .Alif],
    [.Mim, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 39 ∧ verseTotal .Arabic v0_52 = 2840 := ⟨rfl, rfl⟩

/-- 36:54 (Pym 42, 3761). -/
def v0_53 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ta, .Zah, .Lam, .Mim],
    [.Nun, .Fa, .Seen],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 42 ∧ verseTotal .Arabic v0_53 = 3761 := ⟨rfl, rfl⟩

/-- 36:55 (Pym 28, 1911). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Fa, .Ya],
    [.Shin, .Ghain, .Lam],
    [.Fa, .Alif, .Kaf, .Ha, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 28 ∧ verseTotal .Arabic v0_54 = 1911 := ⟨rfl, rfl⟩

/-- 36:56 (Pym 32, 2064). -/
def v0_55 : VerseOf .Arabic := [
    [.Ha, .Mim],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Fa, .Ya],
    [.Zah, .Lam, .Alif, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Alif, .Ya, .Kaf],
    [.Mim, .Ta, .Kaf, .Ya, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 32 ∧ verseTotal .Arabic v0_55 = 2064 := ⟨rfl, rfl⟩

/-- 36:57 (Pym 23, 544). -/
def v0_56 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 23 ∧ verseTotal .Arabic v0_56 = 544 := ⟨rfl, rfl⟩

/-- 36:58 (Pym 16, 818). -/
def v0_57 : VerseOf .Arabic := [
    [.Seen, .Lam, .Alif, .Mim],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 16 ∧ verseTotal .Arabic v0_57 = 818 := ⟨rfl, rfl⟩

/-- 36:59 (Pym 25, 936). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Ta, .Alif, .Zay, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 25 ∧ verseTotal .Arabic v0_58 = 936 := ⟨rfl, rfl⟩

/-- 36:60 (Pym 50, 1664). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Alif, .Ain, .Ha, .Dal],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 50 ∧ verseTotal .Arabic v0_59 = 1664 := ⟨rfl, rfl⟩

/-- 36:61 (Pym 23, 1856). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Nun, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 23 ∧ verseTotal .Arabic v0_60 = 1856 := ⟨rfl, rfl⟩

/-- 36:62 (Pym 36, 3178). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Dad, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Jim, .Ba, .Lam, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Alif, .Fa, .Lam, .Mim],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 36 ∧ verseTotal .Arabic v0_61 = 3178 := ⟨rfl, rfl⟩

/-- 36:63 (Pym 21, 2295). -/
def v0_62 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 21 ∧ verseTotal .Arabic v0_62 = 2295 := ⟨rfl, rfl⟩

/-- 36:64 (Pym 24, 1529). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Sad, .Lam, .Waw, .Ha, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 24 ∧ verseTotal .Arabic v0_63 = 1529 := ⟨rfl, rfl⟩

/-- 36:65 (Pym 57, 3305). -/
def v0_64 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Nun, .Kha, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Waw, .Ta, .Kaf, .Lam, .Mim, .Nun, .Alif],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Ta, .Shin, .Ha, .Dal],
    [.Alif, .Ra, .Jim, .Lam, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 57 ∧ verseTotal .Arabic v0_64 = 3305 := ⟨rfl, rfl⟩

/-- 36:66 (Pym 46, 2350). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Lam, .Tta, .Mim, .Seen, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ain, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Ba, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Ra, .Alif, .Tta],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 46 ∧ verseTotal .Arabic v0_65 = 2350 := ⟨rfl, rfl⟩

/-- 36:67 (Pym 49, 3782). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Lam, .Mim, .Seen, .Kha, .Nun, .Alif, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Kaf, .Alif, .Nun, .Ta, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Tta, .Alif, .Ain, .Waw, .Alif],
    [.Mim, .Dad, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 49 ∧ verseTotal .Arabic v0_66 = 3782 := ⟨rfl, rfl⟩

/-- 36:68 (Pym 30, 1875). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Nun, .Ain, .Mim, .Ra, .Ha],
    [.Nun, .Nun, .Kaf, .Seen, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 30 ∧ verseTotal .Arabic v0_67 = 1875 := ⟨rfl, rfl⟩

/-- 36:69 (Pym 43, 3471). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Shin, .Ain, .Ra],
    [.Waw, .Mim, .Alif],
    [.Ya, .Nun, .Ba, .Ghain, .Ya],
    [.Lam, .Ha],
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Waw, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 43 ∧ verseTotal .Arabic v0_68 = 3471 := ⟨rfl, rfl⟩

/-- 36:70 (Pym 33, 1963). -/
def v0_69 : VerseOf .Arabic := [
    [.Lam, .Ya, .Nun, .Dhal, .Ra],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Ya, .Alif],
    [.Waw, .Ya, .Hha, .Qaf],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 33 ∧ verseTotal .Arabic v0_69 = 1963 := ⟨rfl, rfl⟩

/-- 36:71 (Pym 50, 2370). -/
def v0_70 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Nun, .Alif],
    [.Alif, .Nun, .Ain, .Alif, .Mim, .Alif],
    [.Fa, .Ha, .Mim],
    [.Lam, .Ha, .Alif],
    [.Mim, .Alif, .Lam, .Kaf, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 50 ∧ verseTotal .Arabic v0_70 = 2370 := ⟨rfl, rfl⟩

/-- 36:72 (Pym 33, 1566). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Dhal, .Lam, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Lam, .Ha, .Mim],
    [.Fa, .Mim, .Nun, .Ha, .Alif],
    [.Ra, .Kaf, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 33 ∧ verseTotal .Arabic v0_71 = 1566 := ⟨rfl, rfl⟩

/-- 36:73 (Pym 29, 1665). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun, .Alif, .Fa, .Ain],
    [.Waw, .Mim, .Shin, .Alif, .Ra, .Ba],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 29 ∧ verseTotal .Arabic v0_72 = 1665 := ⟨rfl, rfl⟩

/-- 36:74 (Pym 31, 2552). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 31 ∧ verseTotal .Arabic v0_73 = 2552 := ⟨rfl, rfl⟩

/-- 36:75 (Pym 30, 2318). -/
def v0_74 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Nun, .Sad, .Ra, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Dal],
    [.Mim, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 30 ∧ verseTotal .Arabic v0_74 = 2318 := ⟨rfl, rfl⟩

/-- 36:76 (Pym 36, 1259). -/
def v0_75 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ya, .Hha, .Zay, .Nun, .Kaf],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Alif, .Nun, .Alif],
    [.Nun, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ya, .Seen, .Ra, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Nun, .Waw, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 36 ∧ verseTotal .Arabic v0_75 = 1259 := ⟨rfl, rfl⟩

/-- 36:77 (Pym 42, 3187). -/
def v0_76 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Nun, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Waw],
    [.Kha, .Sad, .Ya, .Mim],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 42 ∧ verseTotal .Arabic v0_76 = 3187 := ⟨rfl, rfl⟩

/-- 36:78 (Pym 41, 4133). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Dad, .Ra, .Ba],
    [.Lam, .Nun, .Alif],
    [.Mim, .Tha, .Lam, .Alif],
    [.Waw, .Nun, .Seen, .Ya],
    [.Kha, .Lam, .Qaf, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Nun],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Ain, .Zah, .Alif, .Mim],
    [.Waw, .Ha, .Ya],
    [.Ra, .Mim, .Ya, .Mim]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 41 ∧ verseTotal .Arabic v0_77 = 4133 := ⟨rfl, rfl⟩

/-- 36:79 (Pym 37, 2504). -/
def v0_78 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Hha, .Ya, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Shin, .Alif, .Ha, .Alif],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ba, .Kaf, .Lam],
    [.Kha, .Lam, .Qaf],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 37 ∧ verseTotal .Arabic v0_78 = 2504 := ⟨rfl, rfl⟩

/-- 36:80 (Pym 44, 5376). -/
def v0_79 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Jim, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Dad, .Ra],
    [.Nun, .Alif, .Ra, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Nun, .Ha],
    [.Ta, .Waw, .Qaf, .Dal, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 44 ∧ verseTotal .Arabic v0_79 = 5376 := ⟨rfl, rfl⟩

/-- 36:81 (Pym 63, 5980). -/
def v0_80 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Qaf, .Alif, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Tha, .Lam, .Ha, .Mim],
    [.Ba, .Lam, .Ya],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Kha, .Lam, .Alif, .Qaf],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 63 ∧ verseTotal .Arabic v0_80 = 5980 := ⟨rfl, rfl⟩

/-- 36:82 (Pym 34, 2035). -/
def v0_81 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ra, .Alif, .Dal],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Ha],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 34 ∧ verseTotal .Arabic v0_81 = 2035 := ⟨rfl, rfl⟩

/-- 36:83 (Pym 35, 2601). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Dal, .Ha],
    [.Mim, .Lam, .Kaf, .Waw, .Ta],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 35 ∧ verseTotal .Arabic v0_82 = 2601 := ⟨rfl, rfl⟩
