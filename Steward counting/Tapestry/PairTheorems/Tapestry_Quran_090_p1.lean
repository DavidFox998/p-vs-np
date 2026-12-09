/-!
# The Tapestry — Quran 090, part 1 of 1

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


/-- 90:1 (Pym 34, 1793). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Dal]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 34 ∧ verseTotal .Arabic v0_0 = 1793 := ⟨rfl, rfl⟩

/-- 90:2 (Pym 15, 1270). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ta],
    [.Hha, .Lam],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Dal]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 15 ∧ verseTotal .Arabic v0_1 = 1270 := ⟨rfl, rfl⟩

/-- 90:3 (Pym 11, 134). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Waw, .Alif, .Lam, .Dal],
    [.Waw, .Mim, .Alif],
    [.Waw, .Lam, .Dal]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 11 ∧ verseTotal .Arabic v0_2 = 134 := ⟨rfl, rfl⟩

/-- 90:4 (Pym 20, 1224). -/
def v0_3 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Fa, .Ya],
    [.Kaf, .Ba, .Dal]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 20 ∧ verseTotal .Arabic v0_3 = 1224 := ⟨rfl, rfl⟩

/-- 90:5 (Pym 20, 654). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Ya, .Hha, .Seen, .Ba],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Qaf, .Dal, .Ra],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Hha, .Dal]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 20 ∧ verseTotal .Arabic v0_4 = 654 := ⟨rfl, rfl⟩

/-- 90:6 (Pym 17, 711). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Ha, .Lam, .Kaf, .Ta],
    [.Mim, .Alif, .Lam, .Alif],
    [.Lam, .Ba, .Dal, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 17 ∧ verseTotal .Arabic v0_5 = 711 := ⟨rfl, rfl⟩

/-- 90:7 (Pym 15, 430). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Ya, .Hha, .Seen, .Ba],
    [.Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ra, .Ha],
    [.Alif, .Hha, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 15 ∧ verseTotal .Arabic v0_6 = 430 := ⟨rfl, rfl⟩

/-- 90:8 (Pym 14, 449). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Nun, .Jim, .Ain, .Lam],
    [.Lam, .Ha],
    [.Ain, .Ya, .Nun, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 449 := ⟨rfl, rfl⟩

/-- 90:9 (Pym 12, 994). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Lam, .Seen, .Alif, .Nun, .Alif],
    [.Waw, .Shin, .Fa, .Ta, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 12 ∧ verseTotal .Arabic v0_8 = 994 := ⟨rfl, rfl⟩

/-- 90:10 (Pym 14, 229). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dal, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Nun, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 14 ∧ verseTotal .Arabic v0_9 = 229 := ⟨rfl, rfl⟩

/-- 90:11 (Pym 14, 868). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Alif, .Qaf, .Ta, .Hha, .Mim],
    [.Alif, .Lam, .Ain, .Qaf, .Ba, .Ha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 14 ∧ verseTotal .Arabic v0_10 = 868 := ⟨rfl, rfl⟩

/-- 90:12 (Pym 16, 522). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Alif, .Lam, .Ain, .Qaf, .Ba, .Ha]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 16 ∧ verseTotal .Arabic v0_11 = 522 := ⟨rfl, rfl⟩

/-- 90:13 (Pym 6, 407). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Kaf],
    [.Ra, .Qaf, .Ba, .Ha]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 6 ∧ verseTotal .Arabic v0_12 = 407 := ⟨rfl, rfl⟩

/-- 90:14 (Pym 19, 2091). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Alif, .Tta, .Ain, .Alif, .Mim],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim],
    [.Dhal, .Ya],
    [.Mim, .Seen, .Ghain, .Ba, .Ha]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 19 ∧ verseTotal .Arabic v0_13 = 2091 := ⟨rfl, rfl⟩

/-- 90:15 (Pym 12, 1509). -/
def v0_14 : VerseOf .Arabic := [
    [.Ya, .Ta, .Ya, .Mim, .Alif],
    [.Dhal, .Alif],
    [.Mim, .Qaf, .Ra, .Ba, .Ha]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 12 ∧ verseTotal .Arabic v0_14 = 1509 := ⟨rfl, rfl⟩

/-- 90:16 (Pym 15, 1536). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Mim, .Seen, .Kaf, .Ya, .Nun, .Alif],
    [.Dhal, .Alif],
    [.Mim, .Ta, .Ra, .Ba, .Ha]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 15 ∧ verseTotal .Arabic v0_15 = 1536 := ⟨rfl, rfl⟩

/-- 90:17 (Pym 45, 3261). -/
def v0_16 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ta, .Waw, .Alif, .Sad, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Sad, .Ba, .Ra],
    [.Waw, .Ta, .Waw, .Alif, .Sad, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Mim, .Ra, .Hha, .Mim, .Ha]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 45 ∧ verseTotal .Arabic v0_16 = 3261 := ⟨rfl, rfl⟩

/-- 90:18 (Pym 17, 345). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ya, .Mim, .Nun, .Ha]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 17 ∧ verseTotal .Arabic v0_17 = 345 := ⟨rfl, rfl⟩

/-- 90:19 (Pym 32, 2133). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ha, .Mim],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Alif, .Mim, .Ha]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 32 ∧ verseTotal .Arabic v0_18 = 2133 := ⟨rfl, rfl⟩

/-- 90:20 (Pym 13, 551). -/
def v0_19 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Nun, .Alif, .Ra],
    [.Mim, .Waw, .Sad, .Dal, .Ha]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 13 ∧ verseTotal .Arabic v0_19 = 551 := ⟨rfl, rfl⟩
