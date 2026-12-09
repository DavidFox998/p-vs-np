/-!
# The Tapestry — Quran 092, part 1 of 1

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


/-- 92:1 (Pym 32, 2915). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Ya, .Ghain, .Shin, .Ya]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 32 ∧ verseTotal .Arabic v0_0 = 2915 := ⟨rfl, rfl⟩

/-- 92:2 (Pym 14, 1438). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Jim, .Lam, .Ya]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 14 ∧ verseTotal .Arabic v0_1 = 1438 := ⟨rfl, rfl⟩

/-- 92:3 (Pym 18, 2326). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Tha, .Ya]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 18 ∧ verseTotal .Arabic v0_2 = 2326 := ⟨rfl, rfl⟩

/-- 92:4 (Pym 11, 991). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Seen, .Ain, .Ya, .Kaf, .Mim],
    [.Lam, .Shin, .Ta, .Ya]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 11 ∧ verseTotal .Arabic v0_3 = 991 := ⟨rfl, rfl⟩

/-- 92:5 (Pym 15, 819). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ain, .Tta, .Ya],
    [.Waw, .Alif, .Ta, .Qaf, .Ya]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 15 ∧ verseTotal .Arabic v0_4 = 819 := ⟨rfl, rfl⟩

/-- 92:6 (Pym 11, 361). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Sad, .Dal, .Qaf],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ya]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 11 ∧ verseTotal .Arabic v0_5 = 361 := ⟨rfl, rfl⟩

/-- 92:7 (Pym 13, 805). -/
def v0_6 : VerseOf .Arabic := [
    [.Fa, .Seen, .Nun, .Ya, .Seen, .Ra, .Ha],
    [.Lam, .Lam, .Ya, .Seen, .Ra, .Ya]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 13 ∧ verseTotal .Arabic v0_6 = 805 := ⟨rfl, rfl⟩

/-- 92:8 (Pym 16, 2297). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Ba, .Kha, .Lam],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Nun, .Ya]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 16 ∧ verseTotal .Arabic v0_7 = 2297 := ⟨rfl, rfl⟩

/-- 92:9 (Pym 11, 889). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ya]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 11 ∧ verseTotal .Arabic v0_8 = 889 := ⟨rfl, rfl⟩

/-- 92:10 (Pym 13, 865). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Seen, .Nun, .Ya, .Seen, .Ra, .Ha],
    [.Lam, .Lam, .Ain, .Seen, .Ra, .Ya]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 13 ∧ verseTotal .Arabic v0_9 = 865 := ⟨rfl, rfl⟩

/-- 92:11 (Pym 21, 2634). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha],
    [.Mim, .Alif, .Lam, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Ra, .Dal, .Ya]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 21 ∧ verseTotal .Arabic v0_10 = 2634 := ⟨rfl, rfl⟩

/-- 92:12 (Pym 12, 291). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Lam, .Lam, .Ha, .Dal, .Ya]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 12 ∧ verseTotal .Arabic v0_11 = 291 := ⟨rfl, rfl⟩

/-- 92:13 (Pym 19, 1088). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Nun, .Alif],
    [.Lam, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 19 ∧ verseTotal .Arabic v0_12 = 1088 := ⟨rfl, rfl⟩

/-- 92:14 (Pym 16, 3083). -/
def v0_13 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Dhal, .Ra, .Ta, .Kaf, .Mim],
    [.Nun, .Alif, .Ra, .Alif],
    [.Ta, .Lam, .Zah, .Ya]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 16 ∧ verseTotal .Arabic v0_13 = 3083 := ⟨rfl, rfl⟩

/-- 92:15 (Pym 17, 642). -/
def v0_14 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Sad, .Lam, .Alif, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Shin, .Qaf, .Ya]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 17 ∧ verseTotal .Arabic v0_14 = 642 := ⟨rfl, rfl⟩

/-- 92:16 (Pym 12, 1915). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Dhal, .Ba],
    [.Waw, .Ta, .Waw, .Lam, .Ya]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 12 ∧ verseTotal .Arabic v0_15 = 1915 := ⟨rfl, rfl⟩

/-- 92:17 (Pym 14, 679). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Seen, .Ya, .Jim, .Nun, .Ba, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Ta, .Qaf, .Ya]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 14 ∧ verseTotal .Arabic v0_16 = 679 := ⟨rfl, rfl⟩

/-- 92:18 (Pym 17, 1690). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Waw, .Ta, .Ya],
    [.Mim, .Alif, .Lam, .Ha],
    [.Ya, .Ta, .Zay, .Kaf, .Ya]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 17 ∧ verseTotal .Arabic v0_17 = 1690 := ⟨rfl, rfl⟩

/-- 92:19 (Pym 21, 894). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Alif, .Hha, .Dal],
    [.Ain, .Nun, .Dal, .Ha],
    [.Mim, .Nun],
    [.Nun, .Ain, .Mim, .Ha],
    [.Ta, .Jim, .Zay, .Ya]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 21 ∧ verseTotal .Arabic v0_18 = 894 := ⟨rfl, rfl⟩

/-- 92:20 (Pym 21, 1800). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Waw, .Jim, .Ha],
    [.Ra, .Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 21 ∧ verseTotal .Arabic v0_19 = 1800 := ⟨rfl, rfl⟩

/-- 92:21 (Pym 9, 1202). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Lam, .Seen, .Waw, .Fa],
    [.Ya, .Ra, .Dad, .Ya]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 9 ∧ verseTotal .Arabic v0_20 = 1202 := ⟨rfl, rfl⟩
