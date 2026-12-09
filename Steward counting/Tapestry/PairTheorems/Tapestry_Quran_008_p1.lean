/-!
# The Tapestry — Quran 008, part 1 of 1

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


/-- 8:1 (Pym 108, 5249). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Alif, .Lam],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Alif, .Lam],
    [.Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Dhal, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 108 ∧ verseTotal .Arabic v0_0 = 5249 := ⟨rfl, rfl⟩

/-- 8:2 (Pym 82, 6981). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Jim, .Lam, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Lam, .Ya, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Zay, .Alif, .Dal, .Ta, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 82 ∧ verseTotal .Arabic v0_1 = 6981 := ⟨rfl, rfl⟩

/-- 8:3 (Pym 34, 1950). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Ya, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 34 ∧ verseTotal .Arabic v0_2 = 1950 := ⟨rfl, rfl⟩

/-- 8:4 (Pym 47, 3412). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Hha, .Qaf, .Alif],
    [.Lam, .Ha, .Mim],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Ra, .Zay, .Qaf],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 47 ∧ verseTotal .Arabic v0_3 = 3412 := ⟨rfl, rfl⟩

/-- 8:5 (Pym 47, 2847). -/
def v0_4 : VerseOf .Arabic := [
    [.Kaf, .Mim, .Alif],
    [.Alif, .Kha, .Ra, .Jim, .Kaf],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Ba, .Ya, .Ta, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Lam, .Kaf, .Alif, .Ra, .Ha, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 47 ∧ verseTotal .Arabic v0_4 = 2847 := ⟨rfl, rfl⟩

/-- 8:6 (Pym 51, 3056). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Ain, .Dal, .Mim, .Alif],
    [.Ta, .Ba, .Ya, .Nun],
    [.Kaf, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Seen, .Alif, .Qaf, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 51 ∧ verseTotal .Arabic v0_5 = 3056 := ⟨rfl, rfl⟩

/-- 8:7 (Pym 101, 7336). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ya, .Ain, .Dal, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Dal, .Ya],
    [.Alif, .Lam, .Tta, .Alif, .Ya, .Fa, .Ta, .Ya, .Nun],
    [.Alif, .Nun, .Ha, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ta, .Waw, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Waw, .Kaf, .Ha],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Hha, .Qaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Kaf, .Lam, .Mim, .Alif, .Ta, .Ha],
    [.Waw, .Ya, .Qaf, .Tta, .Ain],
    [.Dal, .Alif, .Ba, .Ra],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 101 ∧ verseTotal .Arabic v0_6 = 7336 := ⟨rfl, rfl⟩

/-- 8:8 (Pym 33, 1054). -/
def v0_7 : VerseOf .Arabic := [
    [.Lam, .Ya, .Hha, .Qaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ya, .Ba, .Tta, .Lam],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 33 ∧ verseTotal .Arabic v0_7 = 1054 := ⟨rfl, rfl⟩

/-- 8:9 (Pym 52, 4955). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ta, .Seen, .Ta, .Ghain, .Ya, .Tha, .Waw, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Alif, .Ba],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Mim, .Mim, .Dal, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Fa],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Mim, .Ra, .Dal, .Fa, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 52 ∧ verseTotal .Arabic v0_8 = 4955 := ⟨rfl, rfl⟩

/-- 8:10 (Pym 67, 2534). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra, .Ya],
    [.Waw, .Lam, .Ta, .Tta, .Mim, .Ya, .Nun],
    [.Ba, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Nun, .Sad, .Ra],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 67 ∧ verseTotal .Arabic v0_9 = 2534 := ⟨rfl, rfl⟩

/-- 8:11 (Pym 99, 6524). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ya, .Ghain, .Shin, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Ain, .Alif, .Seen],
    [.Alif, .Mim, .Nun, .Ha],
    [.Mim, .Nun, .Ha],
    [.Waw, .Ya, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Lam, .Ya, .Tta, .Ha, .Ra, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Waw, .Ya, .Dhal, .Ha, .Ba],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Ra, .Jim, .Zay],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Waw, .Lam, .Ya, .Ra, .Ba, .Tta],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Tha, .Ba, .Ta],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Qaf, .Dal, .Alif, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 99 ∧ verseTotal .Arabic v0_10 = 6524 := ⟨rfl, rfl⟩

/-- 8:12 (Pym 103, 7907). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ya, .Waw, .Hha, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Fa, .Tha, .Ba, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Seen, .Alif, .Lam, .Qaf, .Ya],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Ain, .Ba],
    [.Fa, .Alif, .Dad, .Ra, .Ba, .Waw, .Alif],
    [.Fa, .Waw, .Qaf],
    [.Alif, .Lam, .Alif, .Ain, .Nun, .Alif, .Qaf],
    [.Waw, .Alif, .Dad, .Ra, .Ba, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Ba, .Nun, .Alif, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 103 ∧ verseTotal .Arabic v0_11 = 7907 := ⟨rfl, rfl⟩

/-- 8:13 (Pym 58, 3328). -/
def v0_12 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Shin, .Alif, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Qaf, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 58 ∧ verseTotal .Arabic v0_12 = 3328 := ⟨rfl, rfl⟩

/-- 8:14 (Pym 30, 3220). -/
def v0_13 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Nun],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 30 ∧ verseTotal .Arabic v0_13 = 3220 := ⟨rfl, rfl⟩

/-- 8:15 (Pym 54, 4230). -/
def v0_14 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Qaf, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Zay, .Hha, .Fa, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Waw, .Lam, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Dal, .Ba, .Alif, .Ra]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 54 ∧ verseTotal .Arabic v0_14 = 4230 := ⟨rfl, rfl⟩

/-- 8:16 (Pym 81, 5849). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Waw, .Lam, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Dal, .Ba, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ta, .Hha, .Ra, .Fa, .Alif],
    [.Lam, .Qaf, .Ta, .Alif, .Lam],
    [.Alif, .Waw],
    [.Mim, .Ta, .Hha, .Ya, .Zay, .Alif],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ya, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Ba, .Alif, .Alif],
    [.Ba, .Ghain, .Dad, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 81 ∧ verseTotal .Arabic v0_15 = 5849 := ⟨rfl, rfl⟩

/-- 8:17 (Pym 86, 5358). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ta, .Lam, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ra, .Mim, .Ya, .Ta],
    [.Alif, .Dhal],
    [.Ra, .Mim, .Ya, .Ta],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Mim, .Ya],
    [.Waw, .Lam, .Ya, .Ba, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Mim, .Nun, .Ha],
    [.Ba, .Lam, .Alif, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 86 ∧ verseTotal .Arabic v0_16 = 5358 := ⟨rfl, rfl⟩

/-- 8:18 (Pym 26, 1440). -/
def v0_17 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Ha, .Nun],
    [.Kaf, .Ya, .Dal],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 26 ∧ verseTotal .Arabic v0_17 = 1440 := ⟨rfl, rfl⟩

/-- 8:19 (Pym 97, 8971). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Seen, .Ta, .Fa, .Ta, .Hha, .Waw, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Fa, .Ta, .Hha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Fa, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Waw, .Dal, .Waw, .Alif],
    [.Nun, .Ain, .Dal],
    [.Waw, .Lam, .Nun],
    [.Ta, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Fa, .Ya, .Ta, .Kaf, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Tha, .Ra, .Ta],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 97 ∧ verseTotal .Arabic v0_18 = 8971 := ⟨rfl, rfl⟩

/-- 8:20 (Pym 54, 3115). -/
def v0_19 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 54 ∧ verseTotal .Arabic v0_19 = 3115 := ⟨rfl, rfl⟩

/-- 8:21 (Pym 36, 2008). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 36 ∧ verseTotal .Arabic v0_20 = 2008 := ⟨rfl, rfl⟩

/-- 8:22 (Pym 39, 2127). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Shin, .Ra],
    [.Alif, .Lam, .Dal, .Waw, .Alif, .Ba],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Sad, .Mim],
    [.Alif, .Lam, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 39 ∧ verseTotal .Arabic v0_21 = 2127 := ⟨rfl, rfl⟩

/-- 8:23 (Pym 49, 3388). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Ha, .Mim],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Alif, .Seen, .Mim, .Ain, .Ha, .Mim],
    [.Waw, .Lam, .Waw],
    [.Alif, .Seen, .Mim, .Ain, .Ha, .Mim],
    [.Lam, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 49 ∧ verseTotal .Arabic v0_22 = 3388 := ⟨rfl, rfl⟩

/-- 8:24 (Pym 95, 4707). -/
def v0_23 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Lam, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Ain, .Alif, .Kaf, .Mim],
    [.Lam, .Mim, .Alif],
    [.Ya, .Hha, .Ya, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Waw, .Lam],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Alif],
    [.Waw, .Qaf, .Lam, .Ba, .Ha],
    [.Waw, .Alif, .Nun, .Ha],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 95 ∧ verseTotal .Arabic v0_23 = 4707 := ⟨rfl, rfl⟩

/-- 8:25 (Pym 58, 5039). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ta, .Sad, .Ya, .Ba, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Kha, .Alif, .Sad, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 58 ∧ verseTotal .Arabic v0_24 = 5039 := ⟨rfl, rfl⟩

/-- 8:26 (Pym 95, 10071). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Ta, .Mim],
    [.Qaf, .Lam, .Ya, .Lam],
    [.Mim, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ta, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Tta, .Fa, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Alif, .Waw, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Ya, .Dal, .Kaf, .Mim],
    [.Ba, .Nun, .Sad, .Ra, .Ha],
    [.Waw, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 95 ∧ verseTotal .Arabic v0_25 = 10071 := ⟨rfl, rfl⟩

/-- 8:27 (Pym 61, 5125). -/
def v0_26 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kha, .Waw, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Ta, .Kha, .Waw, .Nun, .Waw, .Alif],
    [.Alif, .Mim, .Alif, .Nun, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 61 ∧ verseTotal .Arabic v0_26 = 5125 := ⟨rfl, rfl⟩

/-- 8:28 (Pym 48, 2503). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Fa, .Ta, .Nun, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Alif, .Jim, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 48 ∧ verseTotal .Arabic v0_27 = 2503 := ⟨rfl, rfl⟩

/-- 8:29 (Pym 82, 7769). -/
def v0_28 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ra, .Qaf, .Alif, .Nun, .Alif],
    [.Waw, .Ya, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 82 ∧ verseTotal .Arabic v0_28 = 7769 := ⟨rfl, rfl⟩

/-- 8:30 (Pym 74, 6392). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ya, .Mim, .Kaf, .Ra],
    [.Ba, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Ya, .Tha, .Ba, .Ta, .Waw, .Kaf],
    [.Alif, .Waw],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Kaf],
    [.Alif, .Waw],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Kaf],
    [.Waw, .Ya, .Mim, .Kaf, .Ra, .Waw, .Nun],
    [.Waw, .Ya, .Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Mim, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 74 ∧ verseTotal .Arabic v0_29 = 6392 := ⟨rfl, rfl⟩

/-- 8:31 (Pym 69, 5702). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Qaf, .Dal],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Lam, .Qaf, .Lam, .Nun, .Alif],
    [.Mim, .Tha, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 69 ∧ verseTotal .Arabic v0_30 = 5702 := ⟨rfl, rfl⟩

/-- 8:32 (Pym 72, 4419). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Fa, .Alif, .Mim, .Tta, .Ra],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Hha, .Jim, .Alif, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Waw],
    [.Alif, .Ya, .Ta, .Nun, .Alif],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 72 ∧ verseTotal .Arabic v0_31 = 4419 := ⟨rfl, rfl⟩

/-- 8:33 (Pym 52, 4531). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ta],
    [.Fa, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 52 ∧ verseTotal .Arabic v0_32 = 4531 := ⟨rfl, rfl⟩

/-- 8:34 (Pym 93, 3853). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif, .Ha],
    [.Alif, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Waw, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Waw, .Nun],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 93 ∧ verseTotal .Arabic v0_33 = 3853 := ⟨rfl, rfl⟩

/-- 8:35 (Pym 58, 4866). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Sad, .Lam, .Alif, .Ta, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Lam, .Alif],
    [.Mim, .Kaf, .Alif, .Alif],
    [.Waw, .Ta, .Sad, .Dal, .Ya, .Ha],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 58 ∧ verseTotal .Arabic v0_34 = 4866 := ⟨rfl, rfl⟩

/-- 8:36 (Pym 98, 7338). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Lam, .Ya, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Seen, .Ya, .Nun, .Fa, .Qaf, .Waw, .Nun, .Ha, .Alif],
    [.Tha, .Mim],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Seen, .Ra, .Ha],
    [.Tha, .Mim],
    [.Ya, .Ghain, .Lam, .Ba, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Ya, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 98 ∧ verseTotal .Arabic v0_35 = 7338 := ⟨rfl, rfl⟩

/-- 8:37 (Pym 81, 6494). -/
def v0_36 : VerseOf .Arabic := [
    [.Lam, .Ya, .Mim, .Ya, .Zay],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha],
    [.Ba, .Ain, .Dad, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Fa, .Ya, .Ra, .Kaf, .Mim, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Fa, .Ya, .Jim, .Ain, .Lam, .Ha],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 81 ∧ verseTotal .Arabic v0_36 = 6494 := ⟨rfl, rfl⟩

/-- 8:38 (Pym 59, 5676). -/
def v0_37 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Qaf, .Dal],
    [.Seen, .Lam, .Fa],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ain, .Waw, .Dal, .Waw, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Mim, .Dad, .Ta],
    [.Seen, .Nun, .Ta],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 59 ∧ verseTotal .Arabic v0_37 = 5676 := ⟨rfl, rfl⟩

/-- 8:39 (Pym 66, 3697). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Fa, .Ta, .Nun, .Ha],
    [.Waw, .Ya, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Kaf, .Lam, .Ha],
    [.Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 66 ∧ verseTotal .Arabic v0_38 = 3697 := ⟨rfl, rfl⟩

/-- 8:40 (Pym 46, 1806). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Lam, .Alif, .Kaf, .Mim],
    [.Nun, .Ain, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Lam, .Ya],
    [.Waw, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 46 ∧ verseTotal .Arabic v0_39 = 1806 := ⟨rfl, rfl⟩

/-- 8:41 (Pym 150, 9187). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ghain, .Nun, .Mim, .Ta, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Kha, .Mim, .Seen, .Ha],
    [.Waw, .Lam, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Lam, .Dhal, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ba, .Dal, .Nun, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Ra, .Qaf, .Alif, .Nun],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ta, .Qaf, .Ya],
    [.Alif, .Lam, .Jim, .Mim, .Ain, .Alif, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 150 ∧ verseTotal .Arabic v0_40 = 9187 := ⟨rfl, rfl⟩

/-- 8:42 (Pym 149, 8093). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Alif, .Lam, .Ain, .Dal, .Waw, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ain, .Dal, .Waw, .Ha],
    [.Alif, .Lam, .Qaf, .Sad, .Waw, .Ya],
    [.Waw, .Alif, .Lam, .Ra, .Kaf, .Ba],
    [.Alif, .Seen, .Fa, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Waw],
    [.Ta, .Waw, .Alif, .Ain, .Dal, .Ta, .Mim],
    [.Lam, .Alif, .Kha, .Ta, .Lam, .Fa, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Ya, .Ain, .Alif, .Dal],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Ya, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Ra, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Fa, .Ain, .Waw, .Lam, .Alif],
    [.Lam, .Ya, .Ha, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ha, .Lam, .Kaf],
    [.Ain, .Nun],
    [.Ba, .Ya, .Nun, .Ha],
    [.Waw, .Ya, .Hha, .Ya, .Ya],
    [.Mim, .Nun],
    [.Hha, .Ya],
    [.Ain, .Nun],
    [.Ba, .Ya, .Nun, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 149 ∧ verseTotal .Arabic v0_41 = 8093 := ⟨rfl, rfl⟩

/-- 8:43 (Pym 88, 6692). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ya, .Ra, .Ya, .Kaf, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Mim, .Nun, .Alif, .Mim, .Kaf],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Waw, .Lam, .Waw],
    [.Alif, .Ra, .Alif, .Kaf, .Ha, .Mim],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Lam, .Fa, .Shin, .Lam, .Ta, .Mim],
    [.Waw, .Lam, .Ta, .Nun, .Alif, .Zay, .Ain, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Lam, .Mim],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 88 ∧ verseTotal .Arabic v0_42 = 6692 := ⟨rfl, rfl⟩

/-- 8:44 (Pym 88, 6294). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ya, .Ra, .Ya, .Kaf, .Mim, .Waw, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Alif, .Lam, .Ta, .Qaf, .Ya, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Ain, .Ya, .Nun, .Kaf, .Mim],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Waw, .Ya, .Qaf, .Lam, .Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Ain, .Ya, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Ra, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Fa, .Ain, .Waw, .Lam, .Alif],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 88 ∧ verseTotal .Arabic v0_43 = 6294 := ⟨rfl, rfl⟩

/-- 8:45 (Pym 61, 5779). -/
def v0_44 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Qaf, .Ya, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Fa, .Alif, .Tha, .Ba, .Ta, .Waw, .Alif],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 61 ∧ verseTotal .Arabic v0_44 = 5779 := ⟨rfl, rfl⟩

/-- 8:46 (Pym 67, 4253). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Alif, .Zay, .Ain, .Waw, .Alif],
    [.Fa, .Ta, .Fa, .Shin, .Lam, .Waw, .Alif],
    [.Waw, .Ta, .Dhal, .Ha, .Ba],
    [.Ra, .Ya, .Hha, .Kaf, .Mim],
    [.Waw, .Alif, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 67 ∧ verseTotal .Arabic v0_45 = 4253 := ⟨rfl, rfl⟩

/-- 8:47 (Pym 76, 3905). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Ba, .Tta, .Ra, .Alif],
    [.Waw, .Ra, .Ya, .Alif, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Mim, .Hha, .Ya, .Tta]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 76 ∧ verseTotal .Arabic v0_46 = 3905 := ⟨rfl, rfl⟩

/-- 8:48 (Pym 140, 8554). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Zay, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ghain, .Alif, .Lam, .Ba],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Nun, .Ya],
    [.Jim, .Alif, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ta, .Ra, .Alif, .Alif, .Ta],
    [.Alif, .Lam, .Fa, .Ya, .Ta, .Alif, .Nun],
    [.Nun, .Kaf, .Sad],
    [.Ain, .Lam, .Ya],
    [.Ain, .Qaf, .Ba, .Ya, .Ha],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Ya],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ra, .Waw, .Nun],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 140 ∧ verseTotal .Arabic v0_47 = 8554 := ⟨rfl, rfl⟩

/-- 8:49 (Pym 74, 5774). -/
def v0_48 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Ghain, .Ra],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 74 ∧ verseTotal .Arabic v0_48 = 5774 := ⟨rfl, rfl⟩

/-- 8:50 (Pym 67, 6427). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ta, .Ra, .Ya],
    [.Alif, .Dhal],
    [.Ya, .Ta, .Waw, .Fa, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Dad, .Ra, .Ba, .Waw, .Nun],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Waw, .Alif, .Dal, .Ba, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Ra, .Ya, .Qaf]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 67 ∧ verseTotal .Arabic v0_49 = 6427 := ⟨rfl, rfl⟩

/-- 8:51 (Pym 37, 2764). -/
def v0_50 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Seen],
    [.Ba, .Zah, .Lam, .Alif, .Mim],
    [.Lam, .Lam, .Ain, .Ba, .Ya, .Dal]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 37 ∧ verseTotal .Arabic v0_50 = 2764 := ⟨rfl, rfl⟩

/-- 8:52 (Pym 74, 5367). -/
def v0_51 : VerseOf .Arabic := [
    [.Kaf, .Dal, .Alif, .Ba],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Waw, .Ya],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 74 ∧ verseTotal .Arabic v0_51 = 5367 := ⟨rfl, rfl⟩

/-- 8:53 (Pym 68, 5185). -/
def v0_52 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Mim],
    [.Ya, .Kaf],
    [.Mim, .Ghain, .Ya, .Ra, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Alif, .Nun, .Ain, .Mim, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ghain, .Ya, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ba, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 68 ∧ verseTotal .Arabic v0_52 = 5185 := ⟨rfl, rfl⟩

/-- 8:54 (Pym 82, 6915). -/
def v0_53 : VerseOf .Arabic := [
    [.Kaf, .Dal, .Alif, .Ba],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Kaf, .Lam],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 82 ∧ verseTotal .Arabic v0_53 = 6915 := ⟨rfl, rfl⟩

/-- 8:55 (Pym 38, 2201). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Shin, .Ra],
    [.Alif, .Lam, .Dal, .Waw, .Alif, .Ba],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 38 ∧ verseTotal .Arabic v0_54 = 2201 := ⟨rfl, rfl⟩

/-- 8:56 (Pym 44, 4119). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Alif, .Ha, .Dal, .Ta],
    [.Mim, .Nun, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ya, .Nun, .Qaf, .Dad, .Waw, .Nun],
    [.Ain, .Ha, .Dal, .Ha, .Mim],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Mim, .Ra, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 44 ∧ verseTotal .Arabic v0_55 = 4119 := ⟨rfl, rfl⟩

/-- 8:57 (Pym 43, 4265). -/
def v0_56 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Ta, .Tha, .Qaf, .Fa, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ra, .Ba],
    [.Fa, .Shin, .Ra, .Dal],
    [.Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 43 ∧ verseTotal .Arabic v0_56 = 4265 := ⟨rfl, rfl⟩

/-- 8:58 (Pym 55, 4098). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Kha, .Ya, .Alif, .Nun, .Ha],
    [.Fa, .Alif, .Nun, .Ba, .Dhal],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Kha, .Alif, .Ya, .Nun, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 55 ∧ verseTotal .Arabic v0_57 = 4098 := ⟨rfl, rfl⟩

/-- 8:59 (Pym 35, 1707). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Seen, .Ba, .Qaf, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Jim, .Zay, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 35 ∧ verseTotal .Arabic v0_58 = 1707 := ⟨rfl, rfl⟩

/-- 8:60 (Pym 134, 8815). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Dal, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ra, .Ba, .Alif, .Tta],
    [.Alif, .Lam, .Kha, .Ya, .Lam],
    [.Ta, .Ra, .Ha, .Ba, .Waw, .Nun],
    [.Ba, .Ha],
    [.Ain, .Dal, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Dal, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Kha, .Ra, .Ya, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Fa],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 134 ∧ verseTotal .Arabic v0_59 = 8815 := ⟨rfl, rfl⟩

/-- 8:61 (Pym 50, 1590). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Jim, .Nun, .Hha, .Waw, .Alif],
    [.Lam, .Lam, .Seen, .Lam, .Mim],
    [.Fa, .Alif, .Jim, .Nun, .Hha],
    [.Lam, .Ha, .Alif],
    [.Waw, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 50 ∧ verseTotal .Arabic v0_60 = 1590 := ⟨rfl, rfl⟩

/-- 8:62 (Pym 53, 2705). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kha, .Dal, .Ain, .Waw, .Kaf],
    [.Fa, .Alif, .Nun],
    [.Hha, .Seen, .Ba, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ya, .Dal, .Kaf],
    [.Ba, .Nun, .Sad, .Ra, .Ha],
    [.Waw, .Ba, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 53 ∧ verseTotal .Arabic v0_61 = 2705 := ⟨rfl, rfl⟩

/-- 8:63 (Pym 76, 3731). -/
def v0_62 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Fa],
    [.Ba, .Ya, .Nun],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Lam, .Waw],
    [.Alif, .Nun, .Fa, .Qaf, .Ta],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Mim, .Alif],
    [.Alif, .Lam, .Fa, .Ta],
    [.Ba, .Ya, .Nun],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Fa],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 76 ∧ verseTotal .Arabic v0_62 = 3731 := ⟨rfl, rfl⟩

/-- 8:64 (Pym 37, 1183). -/
def v0_63 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Hha, .Seen, .Ba, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 37 ∧ verseTotal .Arabic v0_63 = 1183 := ⟨rfl, rfl⟩

/-- 8:65 (Pym 115, 8062). -/
def v0_64 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Hha, .Ra, .Dad],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ain, .Shin, .Ra, .Waw, .Nun],
    [.Sad, .Alif, .Ba, .Ra, .Waw, .Nun],
    [.Ya, .Ghain, .Lam, .Ba, .Waw, .Alif],
    [.Mim, .Alif, .Ya, .Ta, .Ya, .Nun],
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Alif, .Ya, .Ha],
    [.Ya, .Ghain, .Lam, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 115 ∧ verseTotal .Arabic v0_64 = 8062 := ⟨rfl, rfl⟩

/-- 8:66 (Pym 107, 7664). -/
def v0_65 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif, .Nun],
    [.Kha, .Fa, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Dad, .Ain, .Fa, .Alif],
    [.Fa, .Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Alif, .Ya, .Ha],
    [.Sad, .Alif, .Ba, .Ra, .Ha],
    [.Ya, .Ghain, .Lam, .Ba, .Waw, .Alif],
    [.Mim, .Alif, .Ya, .Ta, .Ya, .Nun],
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Fa],
    [.Ya, .Ghain, .Lam, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Fa, .Ya, .Nun],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 107 ∧ verseTotal .Arabic v0_65 = 7664 := ⟨rfl, rfl⟩

/-- 8:67 (Pym 78, 6560). -/
def v0_66 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Nun, .Ba, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ha],
    [.Alif, .Seen, .Ra, .Ya],
    [.Hha, .Ta, .Ya],
    [.Ya, .Tha, .Kha, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ta, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Ain, .Ra, .Dad],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 78 ∧ verseTotal .Arabic v0_66 = 6560 := ⟨rfl, rfl⟩

/-- 8:68 (Pym 39, 4663). -/
def v0_67 : VerseOf .Arabic := [
    [.Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ba, .Qaf],
    [.Lam, .Mim, .Seen, .Kaf, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Alif, .Kha, .Dhal, .Ta, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 39 ∧ verseTotal .Arabic v0_67 = 4663 := ⟨rfl, rfl⟩

/-- 8:69 (Pym 46, 4081). -/
def v0_68 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ghain, .Nun, .Mim, .Ta, .Mim],
    [.Hha, .Lam, .Alif, .Lam, .Alif],
    [.Tta, .Ya, .Ba, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 46 ∧ verseTotal .Arabic v0_68 = 4081 := ⟨rfl, rfl⟩

/-- 8:70 (Pym 94, 8125). -/
def v0_69 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Qaf, .Lam],
    [.Lam, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Seen, .Ra, .Ya],
    [.Alif, .Nun],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Kha, .Ya, .Ra, .Alif],
    [.Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Mim, .Alif],
    [.Alif, .Kha, .Dhal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 94 ∧ verseTotal .Arabic v0_69 = 8125 := ⟨rfl, rfl⟩

/-- 8:71 (Pym 54, 3125). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Alif],
    [.Kha, .Ya, .Alif, .Nun, .Ta, .Kaf],
    [.Fa, .Qaf, .Dal],
    [.Kha, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Alif, .Mim, .Kaf, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 54 ∧ verseTotal .Arabic v0_70 = 3125 := ⟨rfl, rfl⟩

/-- 8:72 (Pym 209, 11754) — word-decomposed (long verse). -/
def v0_71_w0 : WordOf .Arabic := [.Alif, .Nun]
def v0_71_w1 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_71_w2 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_71_w3 : WordOf .Arabic := [.Waw, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif]
def v0_71_w4 : WordOf .Arabic := [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif]
def v0_71_w5 : WordOf .Arabic := [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim]
def v0_71_w6 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim]
def v0_71_w7 : WordOf .Arabic := [.Fa, .Ya]
def v0_71_w8 : WordOf .Arabic := [.Seen, .Ba, .Ya, .Lam]
def v0_71_w9 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_71_w10 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_71_w11 : WordOf .Arabic := [.Alif, .Waw, .Waw, .Alif]
def v0_71_w12 : WordOf .Arabic := [.Waw, .Nun, .Sad, .Ra, .Waw, .Alif]
def v0_71_w13 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_71_w14 : WordOf .Arabic := [.Ba, .Ain, .Dad, .Ha, .Mim]
def v0_71_w15 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif]
def v0_71_w16 : WordOf .Arabic := [.Ba, .Ain, .Dad]
def v0_71_w17 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_71_w18 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_71_w19 : WordOf .Arabic := [.Waw, .Lam, .Mim]
def v0_71_w20 : WordOf .Arabic := [.Ya, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif]
def v0_71_w21 : WordOf .Arabic := [.Mim, .Alif]
def v0_71_w22 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_71_w23 : WordOf .Arabic := [.Mim, .Nun]
def v0_71_w24 : WordOf .Arabic := [.Waw, .Lam, .Alif, .Ya, .Ta, .Ha, .Mim]
def v0_71_w25 : WordOf .Arabic := [.Mim, .Nun]
def v0_71_w26 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_71_w27 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_71_w28 : WordOf .Arabic := [.Ya, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif]
def v0_71_w29 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_71_w30 : WordOf .Arabic := [.Alif, .Seen, .Ta, .Nun, .Sad, .Ra, .Waw, .Kaf, .Mim]
def v0_71_w31 : WordOf .Arabic := [.Fa, .Ya]
def v0_71_w32 : WordOf .Arabic := [.Alif, .Lam, .Dal, .Ya, .Nun]
def v0_71_w33 : WordOf .Arabic := [.Fa, .Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_71_w34 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Sad, .Ra]
def v0_71_w35 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_71_w36 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_71_w37 : WordOf .Arabic := [.Qaf, .Waw, .Mim]
def v0_71_w38 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Kaf, .Mim]
def v0_71_w39 : WordOf .Arabic := [.Waw, .Ba, .Ya, .Nun, .Ha, .Mim]
def v0_71_w40 : WordOf .Arabic := [.Mim, .Ya, .Tha, .Alif, .Qaf]
def v0_71_w41 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_71_w42 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_71_w43 : WordOf .Arabic := [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
def v0_71_w44 : WordOf .Arabic := [.Ba, .Sad, .Ya, .Ra]
def v0_71 : VerseOf .Arabic := [v0_71_w0, v0_71_w1, v0_71_w2, v0_71_w3, v0_71_w4, v0_71_w5, v0_71_w6, v0_71_w7, v0_71_w8, v0_71_w9, v0_71_w10, v0_71_w11, v0_71_w12, v0_71_w13, v0_71_w14, v0_71_w15, v0_71_w16, v0_71_w17, v0_71_w18, v0_71_w19, v0_71_w20, v0_71_w21, v0_71_w22, v0_71_w23, v0_71_w24, v0_71_w25, v0_71_w26, v0_71_w27, v0_71_w28, v0_71_w29, v0_71_w30, v0_71_w31, v0_71_w32, v0_71_w33, v0_71_w34, v0_71_w35, v0_71_w36, v0_71_w37, v0_71_w38, v0_71_w39, v0_71_w40, v0_71_w41, v0_71_w42, v0_71_w43, v0_71_w44]
theorem v0_71_pair : verseCount .Arabic v0_71 = 209 ∧ verseTotal .Arabic v0_71 = 11754 := ⟨rfl, rfl⟩

/-- 8:73 (Pym 57, 6075). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Ha],
    [.Ta, .Kaf, .Nun],
    [.Fa, .Ta, .Nun, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Fa, .Seen, .Alif, .Dal],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 57 ∧ verseTotal .Arabic v0_72 = 6075 := ⟨rfl, rfl⟩

/-- 8:74 (Pym 85, 4992). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Waw, .Alif],
    [.Waw, .Nun, .Sad, .Ra, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Hha, .Qaf, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Ra, .Zay, .Qaf],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 85 ∧ verseTotal .Arabic v0_73 = 4992 := ⟨rfl, rfl⟩

/-- 8:75 (Pym 95, 5153). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Waw, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Ra, .Hha, .Alif, .Mim],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya],
    [.Ba, .Ba, .Ain, .Dad],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 95 ∧ verseTotal .Arabic v0_74 = 5153 := ⟨rfl, rfl⟩
