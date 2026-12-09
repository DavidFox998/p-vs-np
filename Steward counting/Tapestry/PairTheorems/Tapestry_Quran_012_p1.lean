/-!
# The Tapestry — Quran 012, part 1 of 1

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


/-- 12:1 (Pym 41, 2466). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Ra],
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 41 ∧ verseTotal .Arabic v0_0 = 2466 := ⟨rfl, rfl⟩

/-- 12:2 (Pym 31, 1677). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 31 ∧ verseTotal .Arabic v0_1 = 1677 := ⟨rfl, rfl⟩

/-- 12:3 (Pym 64, 4252). -/
def v0_2 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Nun, .Qaf, .Sad],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Qaf, .Sad, .Sad],
    [.Ba, .Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 64 ∧ verseTotal .Arabic v0_2 = 4252 := ⟨rfl, rfl⟩

/-- 12:4 (Pym 63, 4392). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Waw, .Seen, .Fa],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Alif, .Nun, .Ya],
    [.Ra, .Alif, .Ya, .Ta],
    [.Alif, .Hha, .Dal],
    [.Ain, .Shin, .Ra],
    [.Kaf, .Waw, .Kaf, .Ba, .Alif],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Ra, .Alif, .Ya, .Ta, .Ha, .Mim],
    [.Lam, .Ya],
    [.Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 63 ∧ verseTotal .Arabic v0_3 = 4392 := ⟨rfl, rfl⟩

/-- 12:5 (Pym 63, 3361). -/
def v0_4 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Sad, .Sad],
    [.Ra, .Waw, .Ya, .Alif, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Kha, .Waw, .Ta, .Kaf],
    [.Fa, .Ya, .Kaf, .Ya, .Dal, .Waw, .Alif],
    [.Lam, .Kaf],
    [.Kaf, .Ya, .Dal, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ain, .Dal, .Waw],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 63 ∧ verseTotal .Arabic v0_4 = 3361 := ⟨rfl, rfl⟩

/-- 12:6 (Pym 106, 6012). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Jim, .Ta, .Ba, .Ya, .Kaf],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Kaf],
    [.Mim, .Nun],
    [.Ta, .Alif, .Waw, .Ya, .Lam],
    [.Alif, .Lam, .Alif, .Hha, .Alif, .Dal, .Ya, .Tha],
    [.Waw, .Ya, .Ta, .Mim],
    [.Nun, .Ain, .Mim, .Ta, .Ha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam],
    [.Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Ta, .Mim, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ba, .Waw, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 106 ∧ verseTotal .Arabic v0_5 = 6012 := ⟨rfl, rfl⟩

/-- 12:7 (Pym 30, 2102). -/
def v0_6 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Ya, .Waw, .Seen, .Fa],
    [.Waw, .Alif, .Kha, .Waw, .Ta, .Ha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Lam, .Lam, .Seen, .Alif, .Ya, .Lam, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 30 ∧ verseTotal .Arabic v0_6 = 2102 := ⟨rfl, rfl⟩

/-- 12:8 (Pym 57, 3320). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ya, .Waw, .Seen, .Fa],
    [.Waw, .Alif, .Kha, .Waw, .Ha],
    [.Alif, .Hha, .Ba],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ba, .Ya, .Nun, .Alif],
    [.Mim, .Nun, .Alif],
    [.Waw, .Nun, .Hha, .Nun],
    [.Ain, .Sad, .Ba, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ba, .Alif, .Nun, .Alif],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 57 ∧ verseTotal .Arabic v0_7 = 3320 := ⟨rfl, rfl⟩

/-- 12:9 (Pym 59, 3745). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Ya, .Waw, .Seen, .Fa],
    [.Alif, .Waw],
    [.Alif, .Tta, .Ra, .Hha, .Waw, .Ha],
    [.Alif, .Ra, .Dad, .Alif],
    [.Ya, .Kha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Jim, .Ha],
    [.Alif, .Ba, .Ya, .Kaf, .Mim],
    [.Waw, .Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 59 ∧ verseTotal .Arabic v0_8 = 3745 := ⟨rfl, rfl⟩

/-- 12:10 (Pym 68, 5753). -/
def v0_9 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Alif, .Ya, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Ya, .Waw, .Seen, .Fa],
    [.Waw, .Alif, .Lam, .Qaf, .Waw, .Ha],
    [.Fa, .Ya],
    [.Ghain, .Ya, .Alif, .Ba, .Ta],
    [.Alif, .Lam, .Jim, .Ba],
    [.Ya, .Lam, .Ta, .Qaf, .Tta, .Ha],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Seen, .Ya, .Alif, .Ra, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Alif, .Ain, .Lam, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 68 ∧ verseTotal .Arabic v0_9 = 5753 := ⟨rfl, rfl⟩

/-- 12:11 (Pym 43, 1412). -/
def v0_10 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Alif, .Nun, .Alif],
    [.Mim, .Alif],
    [.Lam, .Kaf],
    [.Lam, .Alif],
    [.Ta, .Alif, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ya, .Waw, .Seen, .Fa],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Ha],
    [.Lam, .Nun, .Alif, .Sad, .Hha, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 43 ∧ verseTotal .Arabic v0_10 = 1412 := ⟨rfl, rfl⟩

/-- 12:12 (Pym 34, 3428). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Ra, .Seen, .Lam, .Ha],
    [.Mim, .Ain, .Nun, .Alif],
    [.Ghain, .Dal, .Alif],
    [.Ya, .Ra, .Ta, .Ain],
    [.Waw, .Ya, .Lam, .Ain, .Ba],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Ha],
    [.Lam, .Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 34 ∧ verseTotal .Arabic v0_11 = 3428 := ⟨rfl, rfl⟩

/-- 12:13 (Pym 54, 4866). -/
def v0_12 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Lam, .Ya, .Hha, .Zay, .Nun, .Nun, .Ya],
    [.Alif, .Nun],
    [.Ta, .Dhal, .Ha, .Ba, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Alif, .Kaf, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Ba],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ain, .Nun, .Ha],
    [.Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 54 ∧ verseTotal .Arabic v0_12 = 4866 := ⟨rfl, rfl⟩

/-- 12:14 (Pym 38, 3009). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ya, .Nun],
    [.Alif, .Kaf, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Ba],
    [.Waw, .Nun, .Hha, .Nun],
    [.Ain, .Sad, .Ba, .Ha],
    [.Alif, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 38 ∧ verseTotal .Arabic v0_13 = 3009 := ⟨rfl, rfl⟩

/-- 12:15 (Pym 76, 5140). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Dhal, .Ha, .Ba, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Alif, .Jim, .Mim, .Ain, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Jim, .Ain, .Lam, .Waw, .Ha],
    [.Fa, .Ya],
    [.Ghain, .Ya, .Alif, .Ba, .Ta],
    [.Alif, .Lam, .Jim, .Ba],
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Lam, .Ta, .Nun, .Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Mim, .Ra, .Ha, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 76 ∧ verseTotal .Arabic v0_14 = 5140 := ⟨rfl, rfl⟩

/-- 12:16 (Pym 20, 527). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif, .Waw, .Alif],
    [.Alif, .Ba, .Alif, .Ha, .Mim],
    [.Ain, .Shin, .Alif, .Alif],
    [.Ya, .Ba, .Kaf, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 20 ∧ verseTotal .Arabic v0_15 = 527 := ⟨rfl, rfl⟩

/-- 12:17 (Pym 80, 5109). -/
def v0_16 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Alif, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Dhal, .Ha, .Ba, .Nun, .Alif],
    [.Nun, .Seen, .Ta, .Ba, .Qaf],
    [.Waw, .Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Ya, .Waw, .Seen, .Fa],
    [.Ain, .Nun, .Dal],
    [.Mim, .Ta, .Alif, .Ain, .Nun, .Alif],
    [.Fa, .Alif, .Kaf, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Ba],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Mim, .Waw, .Mim, .Nun],
    [.Lam, .Nun, .Alif],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Nun, .Alif],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 80 ∧ verseTotal .Arabic v0_16 = 5109 := ⟨rfl, rfl⟩

/-- 12:18 (Pym 73, 4339). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Mim, .Ya, .Sad, .Ha],
    [.Ba, .Dal, .Mim],
    [.Kaf, .Dhal, .Ba],
    [.Qaf, .Alif, .Lam],
    [.Ba, .Lam],
    [.Seen, .Waw, .Lam, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Mim, .Ra, .Alif],
    [.Fa, .Sad, .Ba, .Ra],
    [.Jim, .Mim, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Ain, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ta, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 73 ∧ verseTotal .Arabic v0_17 = 4339 := ⟨rfl, rfl⟩

/-- 12:19 (Pym 77, 5549). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif, .Ta],
    [.Seen, .Ya, .Alif, .Ra, .Ha],
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Ra, .Dal, .Ha, .Mim],
    [.Fa, .Alif, .Dal, .Lam, .Ya],
    [.Dal, .Lam, .Waw, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Ba, .Shin, .Ra, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Ghain, .Lam, .Alif, .Mim],
    [.Waw, .Alif, .Seen, .Ra, .Waw, .Ha],
    [.Ba, .Dad, .Alif, .Ain, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 77 ∧ verseTotal .Arabic v0_18 = 5549 := ⟨rfl, rfl⟩

/-- 12:20 (Pym 42, 2527). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Shin, .Ra, .Waw, .Ha],
    [.Ba, .Tha, .Mim, .Nun],
    [.Ba, .Kha, .Seen],
    [.Dal, .Ra, .Alif, .Ha, .Mim],
    [.Mim, .Ain, .Dal, .Waw, .Dal, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zay, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 42 ∧ verseTotal .Arabic v0_19 = 2527 := ⟨rfl, rfl⟩

/-- 12:21 (Pym 138, 12145). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Shin, .Ta, .Ra, .Alif, .Ha],
    [.Mim, .Nun],
    [.Mim, .Sad, .Ra],
    [.Lam, .Alif, .Mim, .Ra, .Alif, .Ta, .Ha],
    [.Alif, .Kaf, .Ra, .Mim, .Ya],
    [.Mim, .Tha, .Waw, .Alif, .Ha],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Nun, .Fa, .Ain, .Nun, .Alif],
    [.Alif, .Waw],
    [.Nun, .Ta, .Kha, .Dhal, .Ha],
    [.Waw, .Lam, .Dal, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Mim, .Kaf, .Nun, .Alif],
    [.Lam, .Ya, .Waw, .Seen, .Fa],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Nun, .Ain, .Lam, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ta, .Alif, .Waw, .Ya, .Lam],
    [.Alif, .Lam, .Alif, .Hha, .Alif, .Dal, .Ya, .Tha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Alif, .Lam, .Ba],
    [.Ain, .Lam, .Ya],
    [.Alif, .Mim, .Ra, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 138 ∧ verseTotal .Arabic v0_20 = 12145 := ⟨rfl, rfl⟩

/-- 12:22 (Pym 43, 3197). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Alif, .Shin, .Dal, .Ha],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Waw, .Ain, .Lam, .Mim, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 43 ∧ verseTotal .Arabic v0_21 = 3197 := ⟨rfl, rfl⟩

/-- 12:23 (Pym 91, 7703). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Ra, .Alif, .Waw, .Dal, .Ta, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ha, .Waw],
    [.Fa, .Ya],
    [.Ba, .Ya, .Ta, .Ha, .Alif],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Ghain, .Lam, .Qaf, .Ta],
    [.Alif, .Lam, .Alif, .Ba, .Waw, .Alif, .Ba],
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Ha, .Ya, .Ta],
    [.Lam, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Ain, .Alif, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ra, .Ba, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Mim, .Tha, .Waw, .Alif, .Ya],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 91 ∧ verseTotal .Arabic v0_22 = 7703 := ⟨rfl, rfl⟩

/-- 12:24 (Pym 76, 4440). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ha, .Mim, .Ta],
    [.Ba, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ba, .Ha, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ra, .Alif, .Ya],
    [.Ba, .Ra, .Ha, .Alif, .Nun],
    [.Ra, .Ba, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Lam, .Nun, .Sad, .Ra, .Fa],
    [.Ain, .Nun, .Ha],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Fa, .Hha, .Shin, .Alif, .Alif],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Kha, .Lam, .Sad, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 76 ∧ verseTotal .Arabic v0_23 = 4440 := ⟨rfl, rfl⟩

/-- 12:25 (Pym 89, 4018). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Ba, .Qaf, .Alif],
    [.Alif, .Lam, .Ba, .Alif, .Ba],
    [.Waw, .Qaf, .Dal, .Ta],
    [.Qaf, .Mim, .Ya, .Sad, .Ha],
    [.Mim, .Nun],
    [.Dal, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Fa, .Ya, .Alif],
    [.Seen, .Ya, .Dal, .Ha, .Alif],
    [.Lam, .Dal, .Ya],
    [.Alif, .Lam, .Ba, .Alif, .Ba],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Mim, .Alif],
    [.Jim, .Zay, .Alif, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ra, .Alif, .Dal],
    [.Ba, .Alif, .Ha, .Lam, .Kaf],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Seen, .Jim, .Nun],
    [.Alif, .Waw],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 89 ∧ verseTotal .Arabic v0_24 = 4018 := ⟨rfl, rfl⟩

/-- 12:26 (Pym 68, 4182). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Ya],
    [.Ra, .Alif, .Waw, .Dal, .Ta, .Nun, .Ya],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ya],
    [.Waw, .Shin, .Ha, .Dal],
    [.Shin, .Alif, .Ha, .Dal],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Qaf, .Mim, .Ya, .Sad, .Ha],
    [.Qaf, .Dal],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Sad, .Dal, .Qaf, .Ta],
    [.Waw, .Ha, .Waw],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 68 ∧ verseTotal .Arabic v0_25 = 4182 := ⟨rfl, rfl⟩

/-- 12:27 (Pym 36, 2368). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Qaf, .Mim, .Ya, .Sad, .Ha],
    [.Qaf, .Dal],
    [.Mim, .Nun],
    [.Dal, .Ba, .Ra],
    [.Fa, .Kaf, .Dhal, .Ba, .Ta],
    [.Waw, .Ha, .Waw],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 36 ∧ verseTotal .Arabic v0_26 = 2368 := ⟨rfl, rfl⟩

/-- 12:28 (Pym 43, 2563). -/
def v0_27 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ya],
    [.Qaf, .Mim, .Ya, .Sad, .Ha],
    [.Qaf, .Dal],
    [.Mim, .Nun],
    [.Dal, .Ba, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Kaf, .Ya, .Dal, .Kaf, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Ya, .Dal, .Kaf, .Nun],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 43 ∧ verseTotal .Arabic v0_27 = 2563 := ⟨rfl, rfl⟩

/-- 12:29 (Pym 42, 5954). -/
def v0_28 : VerseOf .Arabic := [
    [.Ya, .Waw, .Seen, .Fa],
    [.Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Ya],
    [.Lam, .Dhal, .Nun, .Ba, .Kaf],
    [.Alif, .Nun, .Kaf],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Tta, .Ya, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 42 ∧ verseTotal .Arabic v0_28 = 5954 := ⟨rfl, rfl⟩

/-- 12:30 (Pym 73, 5561). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Nun, .Seen, .Waw, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Alif, .Mim, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Ta, .Ra, .Alif, .Waw, .Dal],
    [.Fa, .Ta, .Alif, .Ha, .Alif],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha],
    [.Qaf, .Dal],
    [.Shin, .Ghain, .Fa, .Ha, .Alif],
    [.Hha, .Ba, .Alif],
    [.Alif, .Nun, .Alif],
    [.Lam, .Nun, .Ra, .Alif, .Ha, .Alif],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 73 ∧ verseTotal .Arabic v0_29 = 5561 := ⟨rfl, rfl⟩

/-- 12:31 (Pym 131, 9894). -/
def v0_30 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Seen, .Mim, .Ain, .Ta],
    [.Ba, .Mim, .Kaf, .Ra, .Ha, .Nun],
    [.Alif, .Ra, .Seen, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Ha, .Nun],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Ta],
    [.Lam, .Ha, .Nun],
    [.Mim, .Ta, .Kaf, .Alif],
    [.Waw, .Alif, .Ta, .Ta],
    [.Kaf, .Lam],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Mim, .Nun, .Ha, .Nun],
    [.Seen, .Kaf, .Ya, .Nun, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Kha, .Ra, .Jim],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ya, .Nun, .Ha],
    [.Alif, .Kaf, .Ba, .Ra, .Nun, .Ha],
    [.Waw, .Qaf, .Tta, .Ain, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Nun],
    [.Waw, .Qaf, .Lam, .Nun],
    [.Hha, .Alif, .Shin],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Shin, .Ra, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Lam, .Kaf],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 131 ∧ verseTotal .Arabic v0_30 = 9894 := ⟨rfl, rfl⟩

/-- 12:32 (Pym 84, 7080). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Fa, .Dhal, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Mim, .Ta, .Nun, .Nun, .Ya],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ra, .Alif, .Waw, .Dal, .Ta, .Ha],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Ain, .Sad, .Mim],
    [.Waw, .Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Fa, .Ain, .Lam],
    [.Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ha],
    [.Lam, .Ya, .Seen, .Jim, .Nun, .Nun],
    [.Waw, .Lam, .Ya, .Kaf, .Waw, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Ghain, .Ra, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 84 ∧ verseTotal .Arabic v0_31 = 7080 := ⟨rfl, rfl⟩

/-- 12:33 (Pym 68, 2369). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Jim, .Nun],
    [.Alif, .Hha, .Ba],
    [.Alif, .Lam, .Ya],
    [.Mim, .Mim, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun, .Nun, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Alif],
    [.Ta, .Sad, .Ra, .Fa],
    [.Ain, .Nun, .Ya],
    [.Kaf, .Ya, .Dal, .Ha, .Nun],
    [.Alif, .Sad, .Ba],
    [.Alif, .Lam, .Ya, .Ha, .Nun],
    [.Waw, .Alif, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 68 ∧ verseTotal .Arabic v0_32 = 2369 := ⟨rfl, rfl⟩

/-- 12:34 (Pym 41, 1912). -/
def v0_33 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Alif, .Ba],
    [.Lam, .Ha],
    [.Ra, .Ba, .Ha],
    [.Fa, .Sad, .Ra, .Fa],
    [.Ain, .Nun, .Ha],
    [.Kaf, .Ya, .Dal, .Ha, .Nun],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 41 ∧ verseTotal .Arabic v0_33 = 1912 := ⟨rfl, rfl⟩

/-- 12:35 (Pym 38, 2174). -/
def v0_34 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ba, .Dal, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Ya, .Seen, .Jim, .Nun, .Nun, .Ha],
    [.Hha, .Ta, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 38 ∧ verseTotal .Arabic v0_34 = 2174 := ⟨rfl, rfl⟩

/-- 12:36 (Pym 115, 7618). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Dal, .Kha, .Lam],
    [.Mim, .Ain, .Ha],
    [.Alif, .Lam, .Seen, .Jim, .Nun],
    [.Fa, .Ta, .Ya, .Alif, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Hha, .Dal, .Ha, .Mim, .Alif],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Alif, .Nun, .Ya],
    [.Alif, .Ain, .Sad, .Ra],
    [.Kha, .Mim, .Ra, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Alif, .Nun, .Ya],
    [.Alif, .Hha, .Mim, .Lam],
    [.Fa, .Waw, .Qaf],
    [.Ra, .Alif, .Seen, .Ya],
    [.Kha, .Ba, .Zay, .Alif],
    [.Ta, .Alif, .Kaf, .Lam],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Mim, .Nun, .Ha],
    [.Nun, .Ba, .Ya, .Nun, .Alif],
    [.Ba, .Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Alif, .Nun, .Alif],
    [.Nun, .Ra, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 115 ∧ verseTotal .Arabic v0_35 = 7618 := ⟨rfl, rfl⟩

/-- 12:37 (Pym 112, 7331). -/
def v0_36 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim, .Alif],
    [.Tta, .Ain, .Alif, .Mim],
    [.Ta, .Ra, .Zay, .Qaf, .Alif, .Nun, .Ha],
    [.Alif, .Lam, .Alif],
    [.Nun, .Ba, .Alif, .Ta, .Kaf, .Mim, .Alif],
    [.Ba, .Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim, .Alif],
    [.Dhal, .Lam, .Kaf, .Mim, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Nun, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun, .Ya],
    [.Ta, .Ra, .Kaf, .Ta],
    [.Mim, .Lam, .Ha],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 112 ∧ verseTotal .Arabic v0_36 = 7331 := ⟨rfl, rfl⟩

/-- 12:38 (Pym 104, 6711). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Ta],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Alif, .Ya, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Shin, .Ra, .Kaf],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 104 ∧ verseTotal .Arabic v0_37 = 6711 := ⟨rfl, rfl⟩

/-- 12:39 (Pym 46, 2653). -/
def v0_38 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Sad, .Alif, .Hha, .Ba, .Ya],
    [.Alif, .Lam, .Seen, .Jim, .Nun],
    [.Alif, .Alif, .Ra, .Ba, .Alif, .Ba],
    [.Mim, .Ta, .Fa, .Ra, .Qaf, .Waw, .Nun],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Waw, .Alif, .Hha, .Dal],
    [.Alif, .Lam, .Qaf, .Ha, .Alif, .Ra]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 46 ∧ verseTotal .Arabic v0_38 = 2653 := ⟨rfl, rfl⟩

/-- 12:40 (Pym 127, 5719). -/
def v0_39 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Mim, .Alif, .Alif],
    [.Seen, .Mim, .Ya, .Ta, .Mim, .Waw, .Ha, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ya, .Alif, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Ya, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 127 ∧ verseTotal .Arabic v0_39 = 5719 := ⟨rfl, rfl⟩

/-- 12:41 (Pym 86, 7338). -/
def v0_40 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Sad, .Alif, .Hha, .Ba, .Ya],
    [.Alif, .Lam, .Seen, .Jim, .Nun],
    [.Alif, .Mim, .Alif],
    [.Alif, .Hha, .Dal, .Kaf, .Mim, .Alif],
    [.Fa, .Ya, .Seen, .Qaf, .Ya],
    [.Ra, .Ba, .Ha],
    [.Kha, .Mim, .Ra, .Alif],
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Fa, .Ya, .Sad, .Lam, .Ba],
    [.Fa, .Ta, .Alif, .Kaf, .Lam],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Mim, .Nun],
    [.Ra, .Alif, .Seen, .Ha],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Ya, .Ha],
    [.Ta, .Seen, .Ta, .Fa, .Ta, .Ya, .Alif, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 86 ∧ verseTotal .Arabic v0_40 = 7338 := ⟨rfl, rfl⟩

/-- 12:42 (Pym 70, 7043). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Lam, .Dhal, .Ya],
    [.Zah, .Nun],
    [.Alif, .Nun, .Ha],
    [.Nun, .Alif, .Jim],
    [.Mim, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Dhal, .Kaf, .Ra, .Nun, .Ya],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Alif, .Nun, .Seen, .Alif, .Ha],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Ra, .Ba, .Ha],
    [.Fa, .Lam, .Ba, .Tha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Jim, .Nun],
    [.Ba, .Dad, .Ain],
    [.Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 70 ∧ verseTotal .Arabic v0_41 = 7043 := ⟨rfl, rfl⟩

/-- 12:43 (Pym 105, 8040). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Ya],
    [.Seen, .Ba, .Ain],
    [.Ba, .Qaf, .Ra, .Alif, .Ta],
    [.Seen, .Mim, .Alif, .Nun],
    [.Ya, .Alif, .Kaf, .Lam, .Ha, .Nun],
    [.Seen, .Ba, .Ain],
    [.Ain, .Jim, .Alif, .Fa],
    [.Waw, .Seen, .Ba, .Ain],
    [.Seen, .Nun, .Ba, .Lam, .Alif, .Ta],
    [.Kha, .Dad, .Ra],
    [.Waw, .Alif, .Kha, .Ra],
    [.Ya, .Alif, .Ba, .Seen, .Alif, .Ta],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Fa, .Ta, .Waw, .Nun, .Ya],
    [.Fa, .Ya],
    [.Ra, .Waw, .Ya, .Alif, .Ya],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Lam, .Lam, .Ra, .Waw, .Ya, .Alif],
    [.Ta, .Ain, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 105 ∧ verseTotal .Arabic v0_42 = 8040 := ⟨rfl, rfl⟩

/-- 12:44 (Pym 41, 3438). -/
def v0_43 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Dad, .Ghain, .Alif, .Tha],
    [.Alif, .Hha, .Lam, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Ta, .Alif, .Waw, .Ya, .Lam],
    [.Alif, .Lam, .Alif, .Hha, .Lam, .Alif, .Mim],
    [.Ba, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 41 ∧ verseTotal .Arabic v0_43 = 3438 := ⟨rfl, rfl⟩

/-- 12:45 (Pym 50, 2477). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Jim, .Alif],
    [.Mim, .Nun, .Ha, .Mim, .Alif],
    [.Waw, .Alif, .Dal, .Kaf, .Ra],
    [.Ba, .Ain, .Dal],
    [.Alif, .Mim, .Ha],
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 50 ∧ verseTotal .Arabic v0_44 = 2477 := ⟨rfl, rfl⟩

/-- 12:46 (Pym 96, 6958). -/
def v0_45 : VerseOf .Arabic := [
    [.Ya, .Waw, .Seen, .Fa],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Sad, .Dal, .Ya, .Qaf],
    [.Alif, .Fa, .Ta, .Nun, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ain],
    [.Ba, .Qaf, .Ra, .Alif, .Ta],
    [.Seen, .Mim, .Alif, .Nun],
    [.Ya, .Alif, .Kaf, .Lam, .Ha, .Nun],
    [.Seen, .Ba, .Ain],
    [.Ain, .Jim, .Alif, .Fa],
    [.Waw, .Seen, .Ba, .Ain],
    [.Seen, .Nun, .Ba, .Lam, .Alif, .Ta],
    [.Kha, .Dad, .Ra],
    [.Waw, .Alif, .Kha, .Ra],
    [.Ya, .Alif, .Ba, .Seen, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Ya],
    [.Alif, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 96 ∧ verseTotal .Arabic v0_45 = 6958 := ⟨rfl, rfl⟩

/-- 12:47 (Pym 57, 3856). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ta, .Zay, .Ra, .Ain, .Waw, .Nun],
    [.Seen, .Ba, .Ain],
    [.Seen, .Nun, .Ya, .Nun],
    [.Dal, .Alif, .Ba, .Alif],
    [.Fa, .Mim, .Alif],
    [.Hha, .Sad, .Dal, .Ta, .Mim],
    [.Fa, .Dhal, .Ra, .Waw, .Ha],
    [.Fa, .Ya],
    [.Seen, .Nun, .Ba, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 57 ∧ verseTotal .Arabic v0_46 = 3856 := ⟨rfl, rfl⟩

/-- 12:48 (Pym 53, 4027). -/
def v0_47 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Alif, .Ta, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Seen, .Ba, .Ain],
    [.Shin, .Dal, .Alif, .Dal],
    [.Ya, .Alif, .Kaf, .Lam, .Nun],
    [.Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta, .Mim],
    [.Lam, .Ha, .Nun],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Hha, .Sad, .Nun, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 53 ∧ verseTotal .Arabic v0_47 = 4027 := ⟨rfl, rfl⟩

/-- 12:49 (Pym 39, 4263). -/
def v0_48 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Alif, .Ta, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Alif, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ya, .Ghain, .Alif, .Tha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Fa, .Ya, .Ha],
    [.Ya, .Ain, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 39 ∧ verseTotal .Arabic v0_48 = 4263 := ⟨rfl, rfl⟩

/-- 12:50 (Pym 92, 3586). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Ya, .Ta, .Waw, .Nun, .Ya],
    [.Ba, .Ha],
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Alif, .Seen, .Alif, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ba, .Alif, .Lam],
    [.Alif, .Lam, .Nun, .Seen, .Waw, .Ha],
    [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya],
    [.Qaf, .Tta, .Ain, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Nun],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ba, .Kaf, .Ya, .Dal, .Ha, .Nun],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 92 ∧ verseTotal .Arabic v0_49 = 3586 := ⟨rfl, rfl⟩

/-- 12:51 (Pym 110, 6910). -/
def v0_50 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Mim, .Alif],
    [.Kha, .Tta, .Ba, .Kaf, .Nun],
    [.Alif, .Dhal],
    [.Ra, .Alif, .Waw, .Dal, .Ta, .Nun],
    [.Ya, .Waw, .Seen, .Fa],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha],
    [.Qaf, .Lam, .Nun],
    [.Hha, .Alif, .Shin],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ain, .Lam, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Seen, .Waw, .Alif],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Mim, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Alif, .Nun],
    [.Hha, .Sad, .Hha, .Sad],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Nun, .Alif],
    [.Ra, .Alif, .Waw, .Dal, .Ta, .Ha],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 110 ∧ verseTotal .Arabic v0_50 = 6910 := ⟨rfl, rfl⟩

/-- 12:52 (Pym 47, 3731). -/
def v0_51 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Ya],
    [.Lam, .Mim],
    [.Alif, .Kha, .Nun, .Ha],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Kaf, .Ya, .Dal],
    [.Alif, .Lam, .Kha, .Alif, .Ya, .Nun, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 47 ∧ verseTotal .Arabic v0_51 = 3731 := ⟨rfl, rfl⟩

/-- 12:53 (Pym 54, 3449). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ba, .Ra, .Ya],
    [.Nun, .Fa, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Nun, .Fa, .Seen],
    [.Lam, .Alif, .Mim, .Alif, .Ra, .Ha],
    [.Ba, .Alif, .Lam, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ra, .Hha, .Mim],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 54 ∧ verseTotal .Arabic v0_52 = 3449 := ⟨rfl, rfl⟩

/-- 12:54 (Pym 61, 3009). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Ya, .Ta, .Waw, .Nun, .Ya],
    [.Ba, .Ha],
    [.Alif, .Seen, .Ta, .Kha, .Lam, .Sad, .Ha],
    [.Lam, .Nun, .Fa, .Seen, .Ya],
    [.Fa, .Lam, .Mim, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Lam, .Dal, .Ya, .Nun, .Alif],
    [.Mim, .Kaf, .Ya, .Nun],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 61 ∧ verseTotal .Arabic v0_53 = 3009 := ⟨rfl, rfl⟩

/-- 12:55 (Pym 33, 3314). -/
def v0_54 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Ain, .Lam, .Ya],
    [.Kha, .Zay, .Alif, .Ya, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun, .Ya],
    [.Hha, .Fa, .Ya, .Zah],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 33 ∧ verseTotal .Arabic v0_54 = 3314 := ⟨rfl, rfl⟩

/-- 12:56 (Pym 72, 6255). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Mim, .Kaf, .Nun, .Alif],
    [.Lam, .Ya, .Waw, .Seen, .Fa],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Ta, .Ba, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Hha, .Ya, .Tha],
    [.Ya, .Shin, .Alif, .Alif],
    [.Nun, .Sad, .Ya, .Ba],
    [.Ba, .Ra, .Hha, .Mim, .Ta, .Nun, .Alif],
    [.Mim, .Nun],
    [.Nun, .Shin, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Dad, .Ya, .Ain],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 72 ∧ verseTotal .Arabic v0_55 = 6255 := ⟨rfl, rfl⟩

/-- 12:57 (Pym 35, 3455). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif, .Jim, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 35 ∧ verseTotal .Arabic v0_56 = 3455 := ⟨rfl, rfl⟩

/-- 12:58 (Pym 39, 2542). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Alif, .Kha, .Waw, .Ha],
    [.Ya, .Waw, .Seen, .Fa],
    [.Fa, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Ain, .Ra, .Fa, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Lam, .Ha],
    [.Mim, .Nun, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 39 ∧ verseTotal .Arabic v0_57 = 2542 := ⟨rfl, rfl⟩

/-- 12:59 (Pym 72, 3687). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Ha, .Zay, .Ha, .Mim],
    [.Ba, .Jim, .Ha, .Alif, .Zay, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ya, .Ta, .Waw, .Nun, .Ya],
    [.Ba, .Alif, .Kha],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ba, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ra, .Waw, .Nun],
    [.Alif, .Nun, .Ya],
    [.Alif, .Waw, .Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ya, .Lam],
    [.Waw, .Alif, .Nun, .Alif],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Mim, .Nun, .Zay, .Lam, .Ya, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 72 ∧ verseTotal .Arabic v0_58 = 3687 := ⟨rfl, rfl⟩

/-- 12:60 (Pym 35, 2265). -/
def v0_59 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Alif, .Ta, .Waw, .Nun, .Ya],
    [.Ba, .Ha],
    [.Fa, .Lam, .Alif],
    [.Kaf, .Ya, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Nun, .Dal, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 35 ∧ verseTotal .Arabic v0_59 = 2265 := ⟨rfl, rfl⟩

/-- 12:61 (Pym 29, 918). -/
def v0_60 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Nun, .Ra, .Alif, .Waw, .Dal],
    [.Ain, .Nun, .Ha],
    [.Alif, .Ba, .Alif, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Fa, .Alif, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 29 ∧ verseTotal .Arabic v0_60 = 918 := ⟨rfl, rfl⟩

/-- 12:62 (Pym 74, 4641). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Fa, .Ta, .Ya, .Alif, .Nun, .Ha],
    [.Alif, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Ba, .Dad, .Alif, .Ain, .Ta, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ra, .Hha, .Alif, .Lam, .Ha, .Mim],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun, .Ha, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha, .Mim],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 74 ∧ verseTotal .Arabic v0_61 = 4641 := ⟨rfl, rfl⟩

/-- 12:63 (Pym 71, 3929). -/
def v0_62 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Jim, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ba, .Ya, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Alif, .Nun, .Alif],
    [.Mim, .Nun, .Ain],
    [.Mim, .Nun, .Alif],
    [.Alif, .Lam, .Kaf, .Ya, .Lam],
    [.Fa, .Alif, .Ra, .Seen, .Lam],
    [.Mim, .Ain, .Nun, .Alif],
    [.Alif, .Kha, .Alif, .Nun, .Alif],
    [.Nun, .Kaf, .Ta, .Lam],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Ha],
    [.Lam, .Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 71 ∧ verseTotal .Arabic v0_62 = 3929 := ⟨rfl, rfl⟩

/-- 12:64 (Pym 66, 4576). -/
def v0_63 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Lam],
    [.Alif, .Mim, .Nun, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Mim, .Nun, .Ta, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Kha, .Ya, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Hha, .Alif, .Fa, .Zah, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ra, .Hha, .Mim],
    [.Alif, .Lam, .Ra, .Alif, .Hha, .Mim, .Ya, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 66 ∧ verseTotal .Arabic v0_63 = 4576 := ⟨rfl, rfl⟩

/-- 12:65 (Pym 114, 10787). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Fa, .Ta, .Hha, .Waw, .Alif],
    [.Mim, .Ta, .Alif, .Ain, .Ha, .Mim],
    [.Waw, .Jim, .Dal, .Waw, .Alif],
    [.Ba, .Dad, .Alif, .Ain, .Ta, .Ha, .Mim],
    [.Ra, .Dal, .Ta],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Alif, .Nun, .Alif],
    [.Mim, .Alif],
    [.Nun, .Ba, .Ghain, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Ba, .Dad, .Alif, .Ain, .Ta, .Nun, .Alif],
    [.Ra, .Dal, .Ta],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Nun, .Mim, .Ya, .Ra],
    [.Alif, .Ha, .Lam, .Nun, .Alif],
    [.Waw, .Nun, .Hha, .Fa, .Zah],
    [.Alif, .Kha, .Alif, .Nun, .Alif],
    [.Waw, .Nun, .Zay, .Dal, .Alif, .Dal],
    [.Kaf, .Ya, .Lam],
    [.Ba, .Ain, .Ya, .Ra],
    [.Dhal, .Lam, .Kaf],
    [.Kaf, .Ya, .Lam],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 114 ∧ verseTotal .Arabic v0_64 = 10787 := ⟨rfl, rfl⟩

/-- 12:66 (Pym 88, 5735). -/
def v0_65 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Nun],
    [.Alif, .Ra, .Seen, .Lam, .Ha],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ta, .Waw, .Ta, .Waw, .Nun],
    [.Mim, .Waw, .Tha, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ta, .Alif, .Ta, .Nun, .Nun, .Ya],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Hha, .Alif, .Tta],
    [.Ba, .Kaf, .Mim],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Ta, .Waw, .Ha],
    [.Mim, .Waw, .Tha, .Qaf, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 88 ∧ verseTotal .Arabic v0_65 = 5735 := ⟨rfl, rfl⟩

/-- 12:67 (Pym 111, 7314). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Lam, .Alif],
    [.Ta, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Alif, .Ba],
    [.Waw, .Alif, .Hha, .Dal],
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Mim, .Ta, .Fa, .Ra, .Qaf, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Ta],
    [.Waw, .Ain, .Lam, .Ya, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 111 ∧ verseTotal .Arabic v0_66 = 7314 := ⟨rfl, rfl⟩

/-- 12:68 (Pym 110, 7405). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Alif, .Ba, .Waw, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Hha, .Alif, .Jim, .Ha],
    [.Fa, .Ya],
    [.Nun, .Fa, .Seen],
    [.Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Qaf, .Dad, .Alif, .Ha, .Alif],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Dhal, .Waw],
    [.Ain, .Lam, .Mim],
    [.Lam, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Nun, .Alif, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 110 ∧ verseTotal .Arabic v0_67 = 7405 := ⟨rfl, rfl⟩

/-- 12:69 (Pym 62, 3835). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ya, .Waw, .Seen, .Fa],
    [.Alif, .Waw, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Kha, .Alif, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Alif],
    [.Alif, .Kha, .Waw, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ba, .Ta, .Ya, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 62 ∧ verseTotal .Arabic v0_68 = 3835 := ⟨rfl, rfl⟩

/-- 12:70 (Pym 65, 4901). -/
def v0_69 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Ha, .Zay, .Ha, .Mim],
    [.Ba, .Jim, .Ha, .Alif, .Zay, .Ha, .Mim],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Seen, .Qaf, .Alif, .Ya, .Ha],
    [.Fa, .Ya],
    [.Ra, .Hha, .Lam],
    [.Alif, .Kha, .Ya, .Ha],
    [.Tha, .Mim],
    [.Alif, .Dhal, .Nun],
    [.Mim, .Waw, .Dhal, .Nun],
    [.Alif, .Ya, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Ain, .Ya, .Ra],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Seen, .Alif, .Ra, .Qaf, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 65 ∧ verseTotal .Arabic v0_69 = 4901 := ⟨rfl, rfl⟩

/-- 12:71 (Pym 27, 1821). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Qaf, .Ba, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ta, .Fa, .Qaf, .Dal, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 27 ∧ verseTotal .Arabic v0_70 = 1821 := ⟨rfl, rfl⟩

/-- 12:72 (Pym 44, 1350). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Fa, .Qaf, .Dal],
    [.Sad, .Waw, .Alif, .Ain],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Lam, .Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Ha],
    [.Hha, .Mim, .Lam],
    [.Ba, .Ain, .Ya, .Ra],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ba, .Ha],
    [.Zay, .Ain, .Ya, .Mim]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 44 ∧ verseTotal .Arabic v0_71 = 1350 := ⟨rfl, rfl⟩

/-- 12:73 (Pym 48, 3308). -/
def v0_72 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta, .Mim],
    [.Mim, .Alif],
    [.Jim, .Ya, .Nun, .Alif],
    [.Lam, .Nun, .Fa, .Seen, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Seen, .Alif, .Ra, .Qaf, .Ya, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 48 ∧ verseTotal .Arabic v0_72 = 3308 := ⟨rfl, rfl⟩

/-- 12:74 (Pym 25, 1625). -/
def v0_73 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Fa, .Mim, .Alif],
    [.Jim, .Zay, .Alif, .Waw, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 25 ∧ verseTotal .Arabic v0_73 = 1625 := ⟨rfl, rfl⟩

/-- 12:75 (Pym 45, 2611). -/
def v0_74 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Jim, .Zay, .Alif, .Waw, .Ha],
    [.Mim, .Nun],
    [.Waw, .Jim, .Dal],
    [.Fa, .Ya],
    [.Ra, .Hha, .Lam, .Ha],
    [.Fa, .Ha, .Waw],
    [.Jim, .Zay, .Alif, .Waw, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 45 ∧ verseTotal .Arabic v0_74 = 2611 := ⟨rfl, rfl⟩

/-- 12:76 (Pym 123, 10560). -/
def v0_75 : VerseOf .Arabic := [
    [.Fa, .Ba, .Dal, .Alif],
    [.Ba, .Alif, .Waw, .Ain, .Ya, .Ta, .Ha, .Mim],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Ain, .Alif, .Alif],
    [.Alif, .Kha, .Ya, .Ha],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Kha, .Ra, .Jim, .Ha, .Alif],
    [.Mim, .Nun],
    [.Waw, .Ain, .Alif, .Alif],
    [.Alif, .Kha, .Ya, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Kaf, .Dal, .Nun, .Alif],
    [.Lam, .Ya, .Waw, .Seen, .Fa],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ya, .Alif, .Kha, .Dhal],
    [.Alif, .Kha, .Alif, .Ha],
    [.Fa, .Ya],
    [.Dal, .Ya, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Ra, .Fa, .Ain],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Mim, .Nun],
    [.Nun, .Shin, .Alif, .Alif],
    [.Waw, .Fa, .Waw, .Qaf],
    [.Kaf, .Lam],
    [.Dhal, .Ya],
    [.Ain, .Lam, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 123 ∧ verseTotal .Arabic v0_75 = 10560 := ⟨rfl, rfl⟩

/-- 12:77 (Pym 84, 5038). -/
def v0_76 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Seen, .Ra, .Qaf],
    [.Fa, .Qaf, .Dal],
    [.Seen, .Ra, .Qaf],
    [.Alif, .Kha],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Alif, .Seen, .Ra, .Ha, .Alif],
    [.Ya, .Waw, .Seen, .Fa],
    [.Fa, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ba, .Dal, .Ha, .Alif],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Shin, .Ra],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 84 ∧ verseTotal .Arabic v0_76 = 5038 := ⟨rfl, rfl⟩

/-- 12:78 (Pym 63, 3747). -/
def v0_77 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Nun],
    [.Lam, .Ha],
    [.Alif, .Ba, .Alif],
    [.Shin, .Ya, .Kha, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif],
    [.Fa, .Kha, .Dhal],
    [.Alif, .Hha, .Dal, .Nun, .Alif],
    [.Mim, .Kaf, .Alif, .Nun, .Ha],
    [.Alif, .Nun, .Alif],
    [.Nun, .Ra, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 63 ∧ verseTotal .Arabic v0_77 = 3747 := ⟨rfl, rfl⟩

/-- 12:79 (Pym 50, 5098). -/
def v0_78 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Mim, .Ain, .Alif, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Nun, .Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Mim, .Ta, .Alif, .Ain, .Nun, .Alif],
    [.Ain, .Nun, .Dal, .Ha],
    [.Alif, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 50 ∧ verseTotal .Arabic v0_78 = 5098 := ⟨rfl, rfl⟩

/-- 12:80 (Pym 139, 10152). -/
def v0_79 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Ya, .Alif, .Seen, .Waw, .Alif],
    [.Mim, .Nun, .Ha],
    [.Kha, .Lam, .Sad, .Waw, .Alif],
    [.Nun, .Jim, .Ya, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Ba, .Ya, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ba, .Alif, .Kaf, .Mim],
    [.Qaf, .Dal],
    [.Alif, .Kha, .Dhal],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Waw, .Tha, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Mim, .Alif],
    [.Fa, .Ra, .Tta, .Ta, .Mim],
    [.Fa, .Ya],
    [.Ya, .Waw, .Seen, .Fa],
    [.Fa, .Lam, .Nun],
    [.Alif, .Ba, .Ra, .Hha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Hha, .Ta, .Ya],
    [.Ya, .Alif, .Dhal, .Nun],
    [.Lam, .Ya],
    [.Alif, .Ba, .Ya],
    [.Alif, .Waw],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Alif, .Kaf, .Mim, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 139 ∧ verseTotal .Arabic v0_79 = 10152 := ⟨rfl, rfl⟩

/-- 12:81 (Pym 72, 4080). -/
def v0_80 : VerseOf .Arabic := [
    [.Alif, .Ra, .Jim, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ba, .Ya, .Kaf, .Mim],
    [.Fa, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Alif, .Nun, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ba, .Nun, .Kaf],
    [.Seen, .Ra, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Shin, .Ha, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Lam, .Lam, .Ghain, .Ya, .Ba],
    [.Hha, .Alif, .Fa, .Zah, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 72 ∧ verseTotal .Arabic v0_80 = 4080 := ⟨rfl, rfl⟩

/-- 12:82 (Pym 53, 2429). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Alif, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Ain, .Ya, .Ra],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Qaf, .Ba, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Sad, .Alif, .Dal, .Qaf, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 53 ∧ verseTotal .Arabic v0_81 = 2429 := ⟨rfl, rfl⟩

/-- 12:83 (Pym 70, 2963). -/
def v0_82 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ba, .Lam],
    [.Seen, .Waw, .Lam, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Mim, .Ra, .Alif],
    [.Fa, .Sad, .Ba, .Ra],
    [.Jim, .Mim, .Ya, .Lam],
    [.Ain, .Seen, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Ya],
    [.Ba, .Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 70 ∧ verseTotal .Arabic v0_82 = 2963 := ⟨rfl, rfl⟩

/-- 12:84 (Pym 51, 3784). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Ta, .Waw, .Lam, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Seen, .Fa, .Ya],
    [.Ain, .Lam, .Ya],
    [.Ya, .Waw, .Seen, .Fa],
    [.Waw, .Alif, .Ba, .Ya, .Dad, .Ta],
    [.Ain, .Ya, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Zay, .Nun],
    [.Fa, .Ha, .Waw],
    [.Kaf, .Zah, .Ya, .Mim]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 51 ∧ verseTotal .Arabic v0_83 = 3784 := ⟨rfl, rfl⟩

/-- 12:85 (Pym 49, 5584). -/
def v0_84 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Ta, .Fa, .Ta, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra],
    [.Ya, .Waw, .Seen, .Fa],
    [.Hha, .Ta, .Ya],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Hha, .Ra, .Dad, .Alif],
    [.Alif, .Waw],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha, .Alif, .Lam, .Kaf, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 49 ∧ verseTotal .Arabic v0_84 = 5584 := ⟨rfl, rfl⟩

/-- 12:86 (Pym 47, 2221). -/
def v0_85 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Shin, .Kaf, .Waw],
    [.Ba, .Tha, .Ya],
    [.Waw, .Hha, .Zay, .Nun, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 47 ∧ verseTotal .Arabic v0_85 = 2221 := ⟨rfl, rfl⟩

/-- 12:87 (Pym 81, 4291). -/
def v0_86 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dhal, .Ha, .Ba, .Waw, .Alif],
    [.Fa, .Ta, .Hha, .Seen, .Seen, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ya, .Waw, .Seen, .Fa],
    [.Waw, .Alif, .Kha, .Ya, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ya, .Alif, .Seen, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ra, .Waw, .Hha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ya, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ra, .Waw, .Hha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 81 ∧ verseTotal .Arabic v0_86 = 4291 := ⟨rfl, rfl⟩

/-- 12:88 (Pym 101, 5451). -/
def v0_87 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Mim, .Seen, .Nun, .Alif],
    [.Waw, .Alif, .Ha, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Dad, .Ra],
    [.Waw, .Jim, .Ya, .Nun, .Alif],
    [.Ba, .Ba, .Dad, .Alif, .Ain, .Ha],
    [.Mim, .Zay, .Jim, .Alif, .Ha],
    [.Fa, .Alif, .Waw, .Fa],
    [.Lam, .Nun, .Alif],
    [.Alif, .Lam, .Kaf, .Ya, .Lam],
    [.Waw, .Ta, .Sad, .Dal, .Qaf],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Sad, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 101 ∧ verseTotal .Arabic v0_87 = 5451 := ⟨rfl, rfl⟩

/-- 12:89 (Pym 39, 3474). -/
def v0_88 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Lam],
    [.Ain, .Lam, .Mim, .Ta, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ain, .Lam, .Ta, .Mim],
    [.Ba, .Ya, .Waw, .Seen, .Fa],
    [.Waw, .Alif, .Kha, .Ya, .Ha],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Ta, .Mim],
    [.Jim, .Alif, .Ha, .Lam, .Waw, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 39 ∧ verseTotal .Arabic v0_88 = 3474 := ⟨rfl, rfl⟩

/-- 12:90 (Pym 84, 5465). -/
def v0_89 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Alif, .Nun, .Kaf],
    [.Lam, .Alif, .Nun, .Ta],
    [.Ya, .Waw, .Seen, .Fa],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Alif],
    [.Ya, .Waw, .Seen, .Fa],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Alif, .Kha, .Ya],
    [.Qaf, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ya, .Ta, .Qaf],
    [.Waw, .Ya, .Sad, .Ba, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ya, .Ain],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 84 ∧ verseTotal .Arabic v0_89 = 5465 := ⟨rfl, rfl⟩

/-- 12:91 (Pym 39, 2524). -/
def v0_90 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Qaf, .Dal],
    [.Alif, .Tha, .Ra, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Lam, .Kha, .Alif, .Tta, .Ya, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 39 ∧ verseTotal .Arabic v0_90 = 2524 := ⟨rfl, rfl⟩

/-- 12:92 (Pym 46, 3583). -/
def v0_91 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ta, .Tha, .Ra, .Ya, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ra, .Hha, .Mim],
    [.Alif, .Lam, .Ra, .Alif, .Hha, .Mim, .Ya, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 46 ∧ verseTotal .Arabic v0_91 = 3583 := ⟨rfl, rfl⟩

/-- 12:93 (Pym 56, 3491). -/
def v0_92 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Ha, .Ba, .Waw, .Alif],
    [.Ba, .Qaf, .Mim, .Ya, .Sad, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Alif, .Lam, .Qaf, .Waw, .Ha],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Ha],
    [.Alif, .Ba, .Ya],
    [.Ya, .Alif, .Ta],
    [.Ba, .Sad, .Ya, .Ra, .Alif],
    [.Waw, .Alif, .Ta, .Waw, .Nun, .Ya],
    [.Ba, .Alif, .Ha, .Lam, .Kaf, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 56 ∧ verseTotal .Arabic v0_92 = 3491 := ⟨rfl, rfl⟩

/-- 12:94 (Pym 47, 2354). -/
def v0_93 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Fa, .Sad, .Lam, .Ta],
    [.Alif, .Lam, .Ain, .Ya, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Waw, .Ha, .Mim],
    [.Alif, .Nun, .Ya],
    [.Lam, .Alif, .Jim, .Dal],
    [.Ra, .Ya, .Hha],
    [.Ya, .Waw, .Seen, .Fa],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Fa, .Nun, .Dal, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 47 ∧ verseTotal .Arabic v0_93 = 2354 := ⟨rfl, rfl⟩

/-- 12:95 (Pym 27, 1861). -/
def v0_94 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ta, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Dal, .Ya, .Mim]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 27 ∧ verseTotal .Arabic v0_94 = 1861 := ⟨rfl, rfl⟩

/-- 12:96 (Pym 72, 3453). -/
def v0_95 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam, .Ba, .Shin, .Ya, .Ra],
    [.Alif, .Lam, .Qaf, .Alif, .Ha],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Ha, .Ha],
    [.Fa, .Alif, .Ra, .Ta, .Dal],
    [.Ba, .Sad, .Ya, .Ra, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim],
    [.Alif, .Qaf, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 72 ∧ verseTotal .Arabic v0_95 = 3453 := ⟨rfl, rfl⟩

/-- 12:97 (Pym 39, 3638). -/
def v0_96 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Alif, .Nun, .Alif],
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Dhal, .Nun, .Waw, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Kha, .Alif, .Tta, .Ya, .Ya, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 39 ∧ verseTotal .Arabic v0_96 = 3638 := ⟨rfl, rfl⟩

/-- 12:98 (Pym 35, 3993). -/
def v0_97 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Seen, .Waw, .Fa],
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 35 ∧ verseTotal .Arabic v0_97 = 3993 := ⟨rfl, rfl⟩

/-- 12:99 (Pym 55, 2824). -/
def v0_98 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ya, .Waw, .Seen, .Fa],
    [.Alif, .Waw, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Ba, .Waw, .Ya, .Ha],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Mim, .Sad, .Ra],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 55 ∧ verseTotal .Arabic v0_98 = 2824 := ⟨rfl, rfl⟩

/-- 12:100 (Pym 169, 10904). -/
def v0_99 : VerseOf .Arabic := [
    [.Waw, .Ra, .Fa, .Ain],
    [.Alif, .Ba, .Waw, .Ya, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Waw, .Kha, .Ra, .Waw, .Alif],
    [.Lam, .Ha],
    [.Seen, .Jim, .Dal, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Ha, .Dhal, .Alif],
    [.Ta, .Alif, .Waw, .Ya, .Lam],
    [.Ra, .Waw, .Ya, .Alif, .Ya],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Qaf, .Dal],
    [.Jim, .Ain, .Lam, .Ha, .Alif],
    [.Ra, .Ba, .Ya],
    [.Hha, .Qaf, .Alif],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Hha, .Seen, .Nun],
    [.Ba, .Ya],
    [.Alif, .Dhal],
    [.Alif, .Kha, .Ra, .Jim, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Jim, .Nun],
    [.Waw, .Jim, .Alif, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ba, .Dal, .Waw],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Nun],
    [.Nun, .Zay, .Ghain],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun],
    [.Alif, .Kha, .Waw, .Ta, .Ya],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Lam, .Tta, .Ya, .Fa],
    [.Lam, .Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 169 ∧ verseTotal .Arabic v0_99 = 10904 := ⟨rfl, rfl⟩

/-- 12:101 (Pym 105, 7633). -/
def v0_100 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Ta, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Ain, .Lam, .Mim, .Ta, .Nun, .Ya],
    [.Mim, .Nun],
    [.Ta, .Alif, .Waw, .Ya, .Lam],
    [.Alif, .Lam, .Alif, .Hha, .Alif, .Dal, .Ya, .Tha],
    [.Fa, .Alif, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun, .Ta],
    [.Waw, .Lam, .Ya, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ta, .Waw, .Fa, .Nun, .Ya],
    [.Mim, .Seen, .Lam, .Mim, .Alif],
    [.Waw, .Alif, .Lam, .Hha, .Qaf, .Nun, .Ya],
    [.Ba, .Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 105 ∧ verseTotal .Arabic v0_100 = 7633 := ⟨rfl, rfl⟩

/-- 12:102 (Pym 57, 4169). -/
def v0_101 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Nun, .Waw, .Hha, .Ya, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Lam, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Alif, .Jim, .Mim, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Ya, .Mim, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 57 ∧ verseTotal .Arabic v0_101 = 4169 := ⟨rfl, rfl⟩

/-- 12:103 (Pym 26, 1848). -/
def v0_102 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Waw],
    [.Hha, .Ra, .Sad, .Ta],
    [.Ba, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 26 ∧ verseTotal .Arabic v0_102 = 1848 := ⟨rfl, rfl⟩

/-- 12:104 (Pym 36, 2267). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Seen, .Alif, .Lam, .Ha, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 36 ∧ verseTotal .Arabic v0_103 = 2267 := ⟨rfl, rfl⟩

/-- 12:105 (Pym 49, 3625). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Mim, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 49 ∧ verseTotal .Arabic v0_104 = 3625 := ⟨rfl, rfl⟩

/-- 12:106 (Pym 30, 1686). -/
def v0_105 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Waw, .Mim, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Waw, .Ha, .Mim],
    [.Mim, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 30 ∧ verseTotal .Arabic v0_105 = 1686 := ⟨rfl, rfl⟩

/-- 12:107 (Pym 59, 6486). -/
def v0_106 : VerseOf .Arabic := [
    [.Alif, .Fa, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ghain, .Alif, .Shin, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 59 ∧ verseTotal .Arabic v0_106 = 6486 := ⟨rfl, rfl⟩

/-- 12:108 (Pym 67, 3271). -/
def v0_107 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Dhal, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Ya],
    [.Alif, .Dal, .Ain, .Waw],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ba, .Sad, .Ya, .Ra, .Ha],
    [.Alif, .Nun, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Nun, .Ya],
    [.Waw, .Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 67 ∧ verseTotal .Arabic v0_107 = 3271 := ⟨rfl, rfl⟩

/-- 12:109 (Pym 123, 9733). -/
def v0_108 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Nun, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 123 ∧ verseTotal .Arabic v0_108 = 9733 := ⟨rfl, rfl⟩

/-- 12:110 (Pym 79, 5927). -/
def v0_109 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Seen, .Ta, .Ya, .Alif, .Seen],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Waw, .Zah, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Nun, .Sad, .Ra, .Nun, .Alif],
    [.Fa, .Nun, .Jim, .Ya],
    [.Mim, .Nun],
    [.Nun, .Shin, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ra, .Dal],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 79 ∧ verseTotal .Arabic v0_109 = 5927 := ⟨rfl, rfl⟩

/-- 12:111 (Pym 94, 5517). -/
def v0_110 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Sad, .Sad, .Ha, .Mim],
    [.Ain, .Ba, .Ra, .Ha],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Dal, .Ya, .Tha, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Ya],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ta, .Sad, .Dal, .Ya, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Ta, .Fa, .Sad, .Ya, .Lam],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 94 ∧ verseTotal .Arabic v0_110 = 5517 := ⟨rfl, rfl⟩
