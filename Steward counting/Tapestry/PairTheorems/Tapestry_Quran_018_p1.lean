/-!
# The Tapestry — Quran 018, part 1 of 1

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


/-- 18:1 (Pym 61, 2712). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ba, .Dal, .Ha],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Lam, .Mim],
    [.Ya, .Jim, .Ain, .Lam],
    [.Lam, .Ha],
    [.Ain, .Waw, .Jim, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 61 ∧ verseTotal .Arabic v0_0 = 2712 := ⟨rfl, rfl⟩

/-- 18:2 (Pym 69, 4456). -/
def v0_1 : VerseOf .Arabic := [
    [.Qaf, .Ya, .Mim, .Alif],
    [.Lam, .Ya, .Nun, .Dhal, .Ra],
    [.Ba, .Alif, .Seen, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Ha],
    [.Waw, .Ya, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Alif],
    [.Hha, .Seen, .Nun, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 69 ∧ verseTotal .Arabic v0_1 = 4456 := ⟨rfl, rfl⟩

/-- 18:3 (Pym 13, 724). -/
def v0_2 : VerseOf .Arabic := [
    [.Mim, .Alif, .Kaf, .Tha, .Ya, .Nun],
    [.Fa, .Ya, .Ha],
    [.Alif, .Ba, .Dal, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 13 ∧ verseTotal .Arabic v0_2 = 724 := ⟨rfl, rfl⟩

/-- 18:4 (Pym 27, 3703). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Ya, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Dal, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 27 ∧ verseTotal .Arabic v0_3 = 3703 := ⟨rfl, rfl⟩

/-- 18:5 (Pym 58, 3635). -/
def v0_4 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Waw, .Lam, .Alif],
    [.Lam, .Alif, .Ba, .Alif, .Ya, .Ha, .Mim],
    [.Kaf, .Ba, .Ra, .Ta],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Ta, .Kha, .Ra, .Jim],
    [.Mim, .Nun],
    [.Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Dhal, .Ba, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 58 ∧ verseTotal .Arabic v0_4 = 3635 := ⟨rfl, rfl⟩

/-- 18:6 (Pym 46, 3607). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ain, .Lam, .Kaf],
    [.Ba, .Alif, .Kha, .Ain],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra, .Ha, .Mim],
    [.Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Tha],
    [.Alif, .Seen, .Fa, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 46 ∧ verseTotal .Arabic v0_5 = 3607 := ⟨rfl, rfl⟩

/-- 18:7 (Pym 44, 1976). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Zay, .Ya, .Nun, .Ha],
    [.Lam, .Ha, .Alif],
    [.Lam, .Nun, .Ba, .Lam, .Waw, .Ha, .Mim],
    [.Alif, .Ya, .Ha, .Mim],
    [.Alif, .Hha, .Seen, .Nun],
    [.Ain, .Mim, .Lam, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 44 ∧ verseTotal .Arabic v0_6 = 1976 := ⟨rfl, rfl⟩

/-- 18:8 (Pym 27, 791). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Jim, .Alif, .Ain, .Lam, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Sad, .Ain, .Ya, .Dal, .Alif],
    [.Jim, .Ra, .Zay, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 27 ∧ verseTotal .Arabic v0_7 = 791 := ⟨rfl, rfl⟩

/-- 18:9 (Pym 42, 1894). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Hha, .Seen, .Ba, .Ta],
    [.Alif, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Kaf, .Ha, .Fa],
    [.Waw, .Alif, .Lam, .Ra, .Qaf, .Ya, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ain, .Jim, .Ba, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 42 ∧ verseTotal .Arabic v0_8 = 1894 := ⟨rfl, rfl⟩

/-- 18:10 (Pym 61, 3790). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Alif, .Waw, .Ya],
    [.Alif, .Lam, .Fa, .Ta, .Ya, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Ha, .Fa],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ta, .Nun, .Alif],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Kaf],
    [.Ra, .Hha, .Mim, .Ha],
    [.Waw, .Ha, .Ya, .Ya],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Ra, .Shin, .Dal, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 61 ∧ verseTotal .Arabic v0_9 = 3790 := ⟨rfl, rfl⟩

/-- 18:11 (Pym 30, 2515). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Dad, .Ra, .Ba, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ha, .Fa],
    [.Seen, .Nun, .Ya, .Nun],
    [.Ain, .Dal, .Dal, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 30 ∧ verseTotal .Arabic v0_10 = 2515 := ⟨rfl, rfl⟩

/-- 18:12 (Pym 39, 2312). -/
def v0_11 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ba, .Ain, .Tha, .Nun, .Alif, .Ha, .Mim],
    [.Lam, .Nun, .Ain, .Lam, .Mim],
    [.Alif, .Ya],
    [.Alif, .Lam, .Hha, .Zay, .Ba, .Ya, .Nun],
    [.Alif, .Hha, .Sad, .Ya],
    [.Lam, .Mim, .Alif],
    [.Lam, .Ba, .Tha, .Waw, .Alif],
    [.Alif, .Mim, .Dal, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 39 ∧ verseTotal .Arabic v0_11 = 2312 := ⟨rfl, rfl⟩

/-- 18:13 (Pym 48, 1787). -/
def v0_12 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Nun, .Qaf, .Sad],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Nun, .Ba, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ta, .Ya, .Ha],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Waw, .Zay, .Dal, .Nun, .Alif, .Ha, .Mim],
    [.Ha, .Dal, .Ya]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 48 ∧ verseTotal .Arabic v0_12 = 1787 := ⟨rfl, rfl⟩

/-- 18:14 (Pym 78, 5398). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Ra, .Ba, .Tta, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Nun],
    [.Nun, .Dal, .Ain, .Waw],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Lam, .Qaf, .Dal],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Shin, .Tta, .Tta, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 78 ∧ verseTotal .Arabic v0_13 = 5398 := ⟨rfl, rfl⟩

/-- 18:15 (Pym 75, 5908). -/
def v0_14 : VerseOf .Arabic := [
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Qaf, .Waw, .Mim, .Nun, .Alif],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Lam, .Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Ba, .Ya, .Nun],
    [.Fa, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 75 ∧ verseTotal .Arabic v0_14 = 5908 := ⟨rfl, rfl⟩

/-- 18:16 (Pym 80, 4862). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Ain, .Ta, .Zay, .Lam, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Waw, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Ha, .Fa],
    [.Ya, .Nun, .Shin, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Ya, .Ha, .Ya, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Mim, .Ra, .Fa, .Qaf, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 80 ∧ verseTotal .Arabic v0_15 = 4862 := ⟨rfl, rfl⟩

/-- 18:17 (Pym 127, 14296). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Alif, .Dhal, .Alif],
    [.Tta, .Lam, .Ain, .Ta],
    [.Ta, .Zay, .Alif, .Waw, .Ra],
    [.Ain, .Nun],
    [.Kaf, .Ha, .Fa, .Ha, .Mim],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ghain, .Ra, .Ba, .Ta],
    [.Ta, .Qaf, .Ra, .Dad, .Ha, .Mim],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Mim, .Alif, .Lam],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya],
    [.Fa, .Jim, .Waw, .Ha],
    [.Mim, .Nun, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ya, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ha, .Waw],
    [.Alif, .Lam, .Mim, .Ha, .Ta, .Dal],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Fa, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Ha],
    [.Waw, .Lam, .Ya, .Alif],
    [.Mim, .Ra, .Shin, .Dal, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 127 ∧ verseTotal .Arabic v0_16 = 14296 := ⟨rfl, rfl⟩

/-- 18:18 (Pym 109, 8901). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Ta, .Hha, .Seen, .Ba, .Ha, .Mim],
    [.Alif, .Ya, .Qaf, .Alif, .Zah, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ra, .Qaf, .Waw, .Dal],
    [.Waw, .Nun, .Qaf, .Lam, .Ba, .Ha, .Mim],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun],
    [.Waw, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Mim, .Alif, .Lam],
    [.Waw, .Kaf, .Lam, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Seen, .Tta],
    [.Dhal, .Ra, .Alif, .Ain, .Ya, .Ha],
    [.Ba, .Alif, .Lam, .Waw, .Sad, .Ya, .Dal],
    [.Lam, .Waw],
    [.Alif, .Tta, .Lam, .Ain, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Waw, .Lam, .Ya, .Ta],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Ra, .Alif, .Ra, .Alif],
    [.Waw, .Lam, .Mim, .Lam, .Ya, .Ta],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ra, .Ain, .Ba, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 109 ∧ verseTotal .Arabic v0_17 = 8901 := ⟨rfl, rfl⟩

/-- 18:19 (Pym 173, 12529). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Ba, .Ain, .Tha, .Nun, .Alif, .Ha, .Mim],
    [.Lam, .Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Alif, .Ya, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Kaf, .Mim],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ba, .Tha, .Nun, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Alif, .Waw],
    [.Ba, .Ain, .Dad],
    [.Ya, .Waw, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Fa, .Alif, .Ba, .Ain, .Tha, .Waw, .Alif],
    [.Alif, .Hha, .Dal, .Kaf, .Mim],
    [.Ba, .Waw, .Ra, .Qaf, .Kaf, .Mim],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Fa, .Lam, .Ya, .Nun, .Zah, .Ra],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Zay, .Kaf, .Ya],
    [.Tta, .Ain, .Alif, .Mim, .Alif],
    [.Fa, .Lam, .Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Ba, .Ra, .Zay, .Qaf],
    [.Mim, .Nun, .Ha],
    [.Waw, .Lam, .Ya, .Ta, .Lam, .Tta, .Fa],
    [.Waw, .Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Nun],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 173 ∧ verseTotal .Arabic v0_18 = 12529 := ⟨rfl, rfl⟩

/-- 18:20 (Pym 56, 3851). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Zah, .Ha, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ya, .Ra, .Jim, .Mim, .Waw, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Ya, .Ain, .Ya, .Dal, .Waw, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Mim, .Lam, .Ta, .Ha, .Mim],
    [.Waw, .Lam, .Nun],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ba, .Dal, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 56 ∧ verseTotal .Arabic v0_19 = 3851 := ⟨rfl, rfl⟩

/-- 18:21 (Pym 142, 9928). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Ain, .Tha, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Ya, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Dhal],
    [.Ya, .Ta, .Nun, .Alif, .Zay, .Ain, .Waw, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Nun, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Nun, .Ya, .Alif, .Nun, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ghain, .Lam, .Ba, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Lam, .Nun, .Ta, .Kha, .Dhal, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Seen, .Jim, .Dal, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 142 ∧ verseTotal .Arabic v0_20 = 9928 := ⟨rfl, rfl⟩

/-- 18:22 (Pym 151, 10637). -/
def v0_21 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Tha, .Lam, .Alif, .Tha, .Ha],
    [.Ra, .Alif, .Ba, .Ain, .Ha, .Mim],
    [.Kaf, .Lam, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Kha, .Mim, .Seen, .Ha],
    [.Seen, .Alif, .Dal, .Seen, .Ha, .Mim],
    [.Kaf, .Lam, .Ba, .Ha, .Mim],
    [.Ra, .Jim, .Mim, .Alif],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Seen, .Ba, .Ain, .Ha],
    [.Waw, .Tha, .Alif, .Mim, .Nun, .Ha, .Mim],
    [.Kaf, .Lam, .Ba, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Ra, .Ba, .Ya],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Ain, .Dal, .Ta, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam],
    [.Fa, .Lam, .Alif],
    [.Ta, .Mim, .Alif, .Ra],
    [.Fa, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ra, .Alif, .Alif],
    [.Zah, .Alif, .Ha, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Fa, .Ta],
    [.Fa, .Ya, .Ha, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 151 ∧ verseTotal .Arabic v0_21 = 10637 := ⟨rfl, rfl⟩

/-- 18:23 (Pym 25, 2961). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Waw, .Lam, .Nun],
    [.Lam, .Shin, .Ya, .Alif],
    [.Alif, .Nun, .Ya],
    [.Fa, .Alif, .Ain, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Ghain, .Dal, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 25 ∧ verseTotal .Arabic v0_22 = 2961 := ⟨rfl, rfl⟩

/-- 18:24 (Pym 58, 5084). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Nun, .Seen, .Ya, .Ta],
    [.Waw, .Qaf, .Lam],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Ha, .Dal, .Ya, .Nun],
    [.Ra, .Ba, .Ya],
    [.Lam, .Alif, .Qaf, .Ra, .Ba],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ra, .Shin, .Dal, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 58 ∧ verseTotal .Arabic v0_23 = 5084 := ⟨rfl, rfl⟩

/-- 18:25 (Pym 37, 2603). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ba, .Tha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ha, .Fa, .Ha, .Mim],
    [.Tha, .Lam, .Alif, .Tha],
    [.Mim, .Alif, .Ya, .Ha],
    [.Seen, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Zay, .Dal, .Alif, .Dal, .Waw, .Alif],
    [.Ta, .Seen, .Ain, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 37 ∧ verseTotal .Arabic v0_24 = 2603 := ⟨rfl, rfl⟩

/-- 18:26 (Pym 81, 5171). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Lam, .Ba, .Tha, .Waw, .Alif],
    [.Lam, .Ha],
    [.Ghain, .Ya, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Ba, .Sad, .Ra],
    [.Ba, .Ha],
    [.Waw, .Alif, .Seen, .Mim, .Ain],
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Fa, .Ya],
    [.Hha, .Kaf, .Mim, .Ha],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 81 ∧ verseTotal .Arabic v0_25 = 5171 := ⟨rfl, rfl⟩

/-- 18:27 (Pym 54, 3063). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Lam],
    [.Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif],
    [.Mim, .Ba, .Dal, .Lam],
    [.Lam, .Kaf, .Lam, .Mim, .Alif, .Ta, .Ha],
    [.Waw, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Lam, .Ta, .Hha, .Dal, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 54 ∧ verseTotal .Arabic v0_26 = 3063 := ⟨rfl, rfl⟩

/-- 18:28 (Pym 129, 9325). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Ba, .Ra],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Mim, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ghain, .Dal, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Ain, .Shin, .Ya],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Waw, .Jim, .Ha, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Dal],
    [.Ain, .Ya, .Nun, .Alif, .Kaf],
    [.Ain, .Nun, .Ha, .Mim],
    [.Ta, .Ra, .Ya, .Dal],
    [.Zay, .Ya, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ain],
    [.Mim, .Nun],
    [.Alif, .Ghain, .Fa, .Lam, .Nun, .Alif],
    [.Qaf, .Lam, .Ba, .Ha],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra, .Nun, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Ha, .Waw, .Alif, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Mim, .Ra, .Ha],
    [.Fa, .Ra, .Tta, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 129 ∧ verseTotal .Arabic v0_27 = 9325 := ⟨rfl, rfl⟩

/-- 18:29 (Pym 129, 10495). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Fa, .Lam, .Ya, .Waw, .Mim, .Nun],
    [.Waw, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Fa, .Lam, .Ya, .Kaf, .Fa, .Ra],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Nun, .Alif, .Ra, .Alif],
    [.Alif, .Hha, .Alif, .Tta],
    [.Ba, .Ha, .Mim],
    [.Seen, .Ra, .Alif, .Dal, .Qaf, .Ha, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Seen, .Ta, .Ghain, .Ya, .Tha, .Waw, .Alif],
    [.Ya, .Ghain, .Alif, .Tha, .Waw, .Alif],
    [.Ba, .Mim, .Alif, .Alif],
    [.Kaf, .Alif, .Lam, .Mim, .Ha, .Lam],
    [.Ya, .Shin, .Waw, .Ya],
    [.Alif, .Lam, .Waw, .Jim, .Waw, .Ha],
    [.Ba, .Ya, .Seen],
    [.Alif, .Lam, .Shin, .Ra, .Alif, .Ba],
    [.Waw, .Seen, .Alif, .Alif, .Ta],
    [.Mim, .Ra, .Ta, .Fa, .Qaf, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 129 ∧ verseTotal .Arabic v0_28 = 10495 := ⟨rfl, rfl⟩

/-- 18:30 (Pym 48, 3221). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Nun, .Alif],
    [.Lam, .Alif],
    [.Nun, .Dad, .Ya, .Ain],
    [.Alif, .Jim, .Ra],
    [.Mim, .Nun],
    [.Alif, .Hha, .Seen, .Nun],
    [.Ain, .Mim, .Lam, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 48 ∧ verseTotal .Arabic v0_29 = 3221 := ⟨rfl, rfl⟩

/-- 18:31 (Pym 123, 10275). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Ya, .Hha, .Lam, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Alif, .Waw, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Ha, .Ba],
    [.Waw, .Ya, .Lam, .Ba, .Seen, .Waw, .Nun],
    [.Tha, .Ya, .Alif, .Ba, .Alif],
    [.Kha, .Dad, .Ra, .Alif],
    [.Mim, .Nun],
    [.Seen, .Nun, .Dal, .Seen],
    [.Waw, .Alif, .Seen, .Ta, .Ba, .Ra, .Qaf],
    [.Mim, .Ta, .Kaf, .Ya, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Alif, .Ya, .Kaf],
    [.Nun, .Ain, .Mim],
    [.Alif, .Lam, .Tha, .Waw, .Alif, .Ba],
    [.Waw, .Hha, .Seen, .Nun, .Ta],
    [.Mim, .Ra, .Ta, .Fa, .Qaf, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 123 ∧ verseTotal .Arabic v0_30 = 10275 := ⟨rfl, rfl⟩

/-- 18:32 (Pym 70, 4417). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dad, .Ra, .Ba],
    [.Lam, .Ha, .Mim],
    [.Mim, .Tha, .Lam, .Alif],
    [.Ra, .Jim, .Lam, .Ya, .Nun],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Alif, .Hha, .Dal, .Ha, .Mim, .Alif],
    [.Jim, .Nun, .Ta, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Ain, .Nun, .Alif, .Ba],
    [.Waw, .Hha, .Fa, .Fa, .Nun, .Alif, .Ha, .Mim, .Alif],
    [.Ba, .Nun, .Kha, .Lam],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Zay, .Ra, .Ain, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 70 ∧ verseTotal .Arabic v0_31 = 4417 := ⟨rfl, rfl⟩

/-- 18:33 (Pym 50, 5018). -/
def v0_32 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Ta, .Alif],
    [.Alif, .Lam, .Jim, .Nun, .Ta, .Ya, .Nun],
    [.Alif, .Ta, .Ta],
    [.Alif, .Kaf, .Lam, .Ha, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ta, .Zah, .Lam, .Mim],
    [.Mim, .Nun, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Fa, .Jim, .Ra, .Nun, .Alif],
    [.Kha, .Lam, .Alif, .Lam, .Ha, .Mim, .Alif],
    [.Nun, .Ha, .Ra, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 50 ∧ verseTotal .Arabic v0_32 = 5018 := ⟨rfl, rfl⟩

/-- 18:34 (Pym 50, 2816). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Nun],
    [.Lam, .Ha],
    [.Tha, .Mim, .Ra],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Lam, .Sad, .Alif, .Hha, .Ba, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ya, .Hha, .Alif, .Waw, .Ra, .Ha],
    [.Alif, .Nun, .Alif],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Mim, .Nun, .Kaf],
    [.Mim, .Alif, .Lam, .Alif],
    [.Waw, .Alif, .Ain, .Zay],
    [.Nun, .Fa, .Ra, .Alif]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 50 ∧ verseTotal .Arabic v0_33 = 2816 := ⟨rfl, rfl⟩

/-- 18:35 (Pym 41, 4619). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Dal, .Kha, .Lam],
    [.Jim, .Nun, .Ta, .Ha],
    [.Waw, .Ha, .Waw],
    [.Zah, .Alif, .Lam, .Mim],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Alif],
    [.Alif, .Zah, .Nun],
    [.Alif, .Nun],
    [.Ta, .Ba, .Ya, .Dal],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Ba, .Dal, .Alif]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 41 ∧ verseTotal .Arabic v0_34 = 4619 := ⟨rfl, rfl⟩

/-- 18:36 (Pym 50, 3496). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Zah, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Qaf, .Alif, .Ya, .Mim, .Ha],
    [.Waw, .Lam, .Ya, .Nun],
    [.Ra, .Dal, .Dal, .Ta],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Lam, .Alif, .Jim, .Dal, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Mim, .Nun, .Qaf, .Lam, .Ba, .Alif]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 50 ∧ verseTotal .Arabic v0_35 = 3496 := ⟨rfl, rfl⟩

/-- 18:37 (Pym 57, 5041). -/
def v0_36 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Sad, .Alif, .Hha, .Ba, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ya, .Hha, .Alif, .Waw, .Ra, .Ha],
    [.Alif, .Kaf, .Fa, .Ra, .Ta],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf],
    [.Mim, .Nun],
    [.Ta, .Ra, .Alif, .Ba],
    [.Tha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Tha, .Mim],
    [.Seen, .Waw, .Alif, .Kaf],
    [.Ra, .Jim, .Lam, .Alif]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 57 ∧ verseTotal .Arabic v0_36 = 5041 := ⟨rfl, rfl⟩

/-- 18:38 (Pym 28, 1176). -/
def v0_37 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Nun, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Waw, .Lam, .Alif],
    [.Alif, .Shin, .Ra, .Kaf],
    [.Ba, .Ra, .Ba, .Ya],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 28 ∧ verseTotal .Arabic v0_37 = 1176 := ⟨rfl, rfl⟩

/-- 18:39 (Pym 63, 4575). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Dhal],
    [.Dal, .Kha, .Lam, .Ta],
    [.Jim, .Nun, .Ta, .Kaf],
    [.Qaf, .Lam, .Ta],
    [.Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Qaf, .Waw, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ta, .Ra, .Nun],
    [.Alif, .Nun, .Alif],
    [.Alif, .Qaf, .Lam],
    [.Mim, .Nun, .Kaf],
    [.Mim, .Alif, .Lam, .Alif],
    [.Waw, .Waw, .Lam, .Dal, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 63 ∧ verseTotal .Arabic v0_38 = 4575 := ⟨rfl, rfl⟩

/-- 18:40 (Pym 62, 3993). -/
def v0_39 : VerseOf .Arabic := [
    [.Fa, .Ain, .Seen, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun],
    [.Ya, .Waw, .Ta, .Ya, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Jim, .Nun, .Ta, .Kaf],
    [.Waw, .Ya, .Ra, .Seen, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Hha, .Seen, .Ba, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Ta, .Sad, .Ba, .Hha],
    [.Sad, .Ain, .Ya, .Dal, .Alif],
    [.Zay, .Lam, .Qaf, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 62 ∧ verseTotal .Arabic v0_39 = 3993 := ⟨rfl, rfl⟩

/-- 18:41 (Pym 30, 2563). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Sad, .Ba, .Hha],
    [.Mim, .Alif, .Waw, .Ha, .Alif],
    [.Ghain, .Waw, .Ra, .Alif],
    [.Fa, .Lam, .Nun],
    [.Ta, .Seen, .Ta, .Tta, .Ya, .Ain],
    [.Lam, .Ha],
    [.Tta, .Lam, .Ba, .Alif]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 30 ∧ verseTotal .Arabic v0_40 = 2563 := ⟨rfl, rfl⟩

/-- 18:42 (Pym 79, 4514). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Alif, .Hha, .Ya, .Tta],
    [.Ba, .Tha, .Mim, .Ra, .Ha],
    [.Fa, .Alif, .Sad, .Ba, .Hha],
    [.Ya, .Qaf, .Lam, .Ba],
    [.Kaf, .Fa, .Ya, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Nun, .Fa, .Qaf],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ha, .Ya],
    [.Kha, .Alif, .Waw, .Ya, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ra, .Waw, .Shin, .Ha, .Alif],
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Lam, .Mim],
    [.Alif, .Shin, .Ra, .Kaf],
    [.Ba, .Ra, .Ba, .Ya],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 79 ∧ verseTotal .Arabic v0_41 = 4514 := ⟨rfl, rfl⟩

/-- 18:43 (Pym 39, 2202). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Lam, .Ha],
    [.Fa, .Ya, .Ha],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun, .Ta, .Sad, .Ra, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 39 ∧ verseTotal .Arabic v0_42 = 2202 := ⟨rfl, rfl⟩

/-- 18:44 (Pym 37, 2713). -/
def v0_43 : VerseOf .Arabic := [
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Alif, .Lam, .Waw, .Lam, .Alif, .Ya, .Ha],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Tha, .Waw, .Alif, .Ba, .Alif],
    [.Waw, .Kha, .Ya, .Ra],
    [.Ain, .Qaf, .Ba, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 37 ∧ verseTotal .Arabic v0_43 = 2713 := ⟨rfl, rfl⟩

/-- 18:45 (Pym 102, 8303). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dad, .Ra, .Ba],
    [.Lam, .Ha, .Mim],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Kaf, .Mim, .Alif, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ta, .Lam, .Tta],
    [.Ba, .Ha],
    [.Nun, .Ba, .Alif, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Sad, .Ba, .Hha],
    [.Ha, .Shin, .Ya, .Mim, .Alif],
    [.Ta, .Dhal, .Ra, .Waw, .Ha],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Mim, .Qaf, .Ta, .Dal, .Ra, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 102 ∧ verseTotal .Arabic v0_44 = 8303 := ⟨rfl, rfl⟩

/-- 18:46 (Pym 67, 4136). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Ba, .Nun, .Waw, .Nun],
    [.Zay, .Ya, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Ba, .Alif, .Qaf, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Kha, .Ya, .Ra],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Tha, .Waw, .Alif, .Ba, .Alif],
    [.Waw, .Kha, .Ya, .Ra],
    [.Alif, .Mim, .Lam, .Alif]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 67 ∧ verseTotal .Arabic v0_45 = 4136 := ⟨rfl, rfl⟩

/-- 18:47 (Pym 52, 4476). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Nun, .Seen, .Ya, .Ra],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Ra, .Zay, .Ha],
    [.Waw, .Hha, .Shin, .Ra, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Lam, .Mim],
    [.Nun, .Ghain, .Alif, .Dal, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 52 ∧ verseTotal .Arabic v0_46 = 4476 := ⟨rfl, rfl⟩

/-- 18:48 (Pym 63, 4448). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Sad, .Fa, .Alif],
    [.Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Ta, .Mim, .Waw, .Nun, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Ba, .Lam],
    [.Zay, .Ain, .Mim, .Ta, .Mim],
    [.Alif, .Lam, .Nun],
    [.Nun, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Waw, .Ain, .Dal, .Alif]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 63 ∧ verseTotal .Arabic v0_47 = 4448 := ⟨rfl, rfl⟩

/-- 18:49 (Pym 122, 10543). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Waw, .Dad, .Ain],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Mim, .Shin, .Fa, .Qaf, .Ya, .Nun],
    [.Mim, .Mim, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Ta, .Nun, .Alif],
    [.Mim, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Alif, .Dal, .Ra],
    [.Sad, .Ghain, .Ya, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Hha, .Sad, .Alif, .Ha, .Alif],
    [.Waw, .Waw, .Jim, .Dal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Hha, .Alif, .Dad, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 122 ∧ verseTotal .Arabic v0_48 = 10543 := ⟨rfl, rfl⟩

/-- 18:50 (Pym 111, 7819). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Alif, .Dal, .Mim],
    [.Fa, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Fa, .Fa, .Seen, .Qaf],
    [.Ain, .Nun],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Ha],
    [.Alif, .Fa, .Ta, .Ta, .Kha, .Dhal, .Waw, .Nun, .Ha],
    [.Waw, .Dhal, .Ra, .Ya, .Ta, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ya],
    [.Waw, .Ha, .Mim],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw],
    [.Ba, .Ya, .Seen],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Ba, .Dal, .Lam, .Alif]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 111 ∧ verseTotal .Arabic v0_49 = 7819 := ⟨rfl, rfl⟩

/-- 18:51 (Pym 59, 8199). -/
def v0_50 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Shin, .Ha, .Dal, .Ta, .Ha, .Mim],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Mim, .Dad, .Lam, .Ya, .Nun],
    [.Ain, .Dad, .Dal, .Alif]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 59 ∧ verseTotal .Arabic v0_50 = 8199 := ⟨rfl, rfl⟩

/-- 18:52 (Pym 65, 3497). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Nun, .Alif, .Dal, .Waw, .Alif],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zay, .Ain, .Mim, .Ta, .Mim],
    [.Fa, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Fa, .Lam, .Mim],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Mim, .Waw, .Ba, .Qaf, .Alif]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 65 ∧ verseTotal .Arabic v0_51 = 3497 := ⟨rfl, rfl⟩

/-- 18:53 (Pym 51, 2868). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Ra, .Alif, .Ya],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Fa, .Zah, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Waw, .Alif, .Qaf, .Ain, .Waw, .Ha, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Jim, .Dal, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Sad, .Ra, .Fa, .Alif]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 51 ∧ verseTotal .Arabic v0_52 = 2868 := ⟨rfl, rfl⟩

/-- 18:54 (Pym 54, 3960). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Sad, .Ra, .Fa, .Nun, .Alif],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Tha, .Lam],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Shin, .Ya, .Alif],
    [.Jim, .Dal, .Lam, .Alif]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 54 ∧ verseTotal .Arabic v0_53 = 3960 := ⟨rfl, rfl⟩

/-- 18:55 (Pym 83, 5916). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun, .Ain],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Ya, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Seen, .Nun, .Ha],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun],
    [.Alif, .Waw],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Qaf, .Ba, .Lam, .Alif]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 83 ∧ verseTotal .Arabic v0_54 = 5916 := ⟨rfl, rfl⟩

/-- 18:56 (Pym 92, 7890). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Nun, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ba, .Shin, .Ra, .Ya, .Nun],
    [.Waw, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun],
    [.Waw, .Ya, .Jim, .Alif, .Dal, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Lam, .Ya, .Dal, .Hha, .Dad, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Dhal, .Ra, .Waw, .Alif],
    [.Ha, .Zay, .Waw, .Alif]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 92 ∧ verseTotal .Arabic v0_55 = 7890 := ⟨rfl, rfl⟩

/-- 18:57 (Pym 118, 8741). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha],
    [.Fa, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Alif],
    [.Waw, .Nun, .Seen, .Ya],
    [.Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Ya, .Dal, .Alif, .Ha],
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Kaf, .Nun, .Ha],
    [.Alif, .Nun],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Ha],
    [.Waw, .Fa, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Ra, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Dal, .Ain, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Fa, .Lam, .Nun],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ba, .Dal, .Alif]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 118 ∧ verseTotal .Arabic v0_56 = 8741 := ⟨rfl, rfl⟩

/-- 18:58 (Pym 75, 5650). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Waw],
    [.Ya, .Waw, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Lam, .Ain, .Jim, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Waw, .Ain, .Dal],
    [.Lam, .Nun],
    [.Ya, .Jim, .Dal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 75 ∧ verseTotal .Arabic v0_57 = 5650 := ⟨rfl, rfl⟩

/-- 18:59 (Pym 43, 2448). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Lam, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Mim, .Ha, .Lam, .Kaf, .Ha, .Mim],
    [.Mim, .Waw, .Ain, .Dal, .Alif]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 43 ∧ verseTotal .Arabic v0_58 = 2448 := ⟨rfl, rfl⟩

/-- 18:60 (Pym 49, 4586). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Fa, .Ta, .Alif, .Ha],
    [.Lam, .Alif],
    [.Alif, .Ba, .Ra, .Hha],
    [.Hha, .Ta, .Ya],
    [.Alif, .Ba, .Lam, .Ghain],
    [.Mim, .Jim, .Mim, .Ain],
    [.Alif, .Lam, .Ba, .Hha, .Ra, .Ya, .Nun],
    [.Alif, .Waw],
    [.Alif, .Mim, .Dad, .Ya],
    [.Hha, .Qaf, .Ba, .Alif]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 49 ∧ verseTotal .Arabic v0_59 = 4586 := ⟨rfl, rfl⟩

/-- 18:61 (Pym 49, 4508). -/
def v0_60 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ba, .Lam, .Ghain, .Alif],
    [.Mim, .Jim, .Mim, .Ain],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Nun, .Seen, .Ya, .Alif],
    [.Hha, .Waw, .Ta, .Ha, .Mim, .Alif],
    [.Fa, .Alif, .Ta, .Kha, .Dhal],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Seen, .Ra, .Ba, .Alif]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 49 ∧ verseTotal .Arabic v0_60 = 4508 := ⟨rfl, rfl⟩

/-- 18:62 (Pym 49, 3980). -/
def v0_61 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Waw, .Zay, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Fa, .Ta, .Alif, .Ha],
    [.Alif, .Ta, .Nun, .Alif],
    [.Ghain, .Dal, .Alif, .Alif, .Nun, .Alif],
    [.Lam, .Qaf, .Dal],
    [.Lam, .Qaf, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Seen, .Fa, .Ra, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Nun, .Sad, .Ba, .Alif]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 49 ∧ verseTotal .Arabic v0_61 = 3980 := ⟨rfl, rfl⟩

/-- 18:63 (Pym 85, 7440). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta],
    [.Alif, .Dhal],
    [.Alif, .Waw, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Sad, .Kha, .Ra, .Ha],
    [.Fa, .Alif, .Nun, .Ya],
    [.Nun, .Seen, .Ya, .Ta],
    [.Alif, .Lam, .Hha, .Waw, .Ta],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Seen, .Alif, .Nun, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun],
    [.Alif, .Dhal, .Kaf, .Ra, .Ha],
    [.Waw, .Alif, .Ta, .Kha, .Dhal],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ain, .Jim, .Ba, .Alif]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 85 ∧ verseTotal .Arabic v0_62 = 7440 := ⟨rfl, rfl⟩

/-- 18:64 (Pym 34, 3870). -/
def v0_63 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Ba, .Ghain],
    [.Fa, .Alif, .Ra, .Ta, .Dal, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra, .Ha, .Mim, .Alif],
    [.Qaf, .Sad, .Sad, .Alif]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 34 ∧ verseTotal .Arabic v0_63 = 3870 := ⟨rfl, rfl⟩

/-- 18:65 (Pym 51, 1892). -/
def v0_64 : VerseOf .Arabic := [
    [.Fa, .Waw, .Jim, .Dal, .Alif],
    [.Ain, .Ba, .Dal, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Waw, .Ain, .Lam, .Mim, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Alif],
    [.Ain, .Lam, .Mim, .Alif]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 51 ∧ verseTotal .Arabic v0_64 = 1892 := ⟨rfl, rfl⟩

/-- 18:66 (Pym 37, 2687). -/
def v0_65 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ha, .Lam],
    [.Alif, .Ta, .Ba, .Ain, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ta, .Ain, .Lam, .Mim, .Nun],
    [.Mim, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ta],
    [.Ra, .Shin, .Dal, .Alif]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 37 ∧ verseTotal .Arabic v0_65 = 2687 := ⟨rfl, rfl⟩

/-- 18:67 (Pym 21, 1644). -/
def v0_66 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Nun],
    [.Ta, .Seen, .Ta, .Tta, .Ya, .Ain],
    [.Mim, .Ain, .Ya],
    [.Sad, .Ba, .Ra, .Alif]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 21 ∧ verseTotal .Arabic v0_66 = 1644 := ⟨rfl, rfl⟩

/-- 18:68 (Pym 24, 2256). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ya, .Fa],
    [.Ta, .Sad, .Ba, .Ra],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Hha, .Tta],
    [.Ba, .Ha],
    [.Kha, .Ba, .Ra, .Alif]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 24 ∧ verseTotal .Arabic v0_67 = 2256 := ⟨rfl, rfl⟩

/-- 18:69 (Pym 36, 1871). -/
def v0_68 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Seen, .Ta, .Jim, .Dal, .Nun, .Ya],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Sad, .Alif, .Ba, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ain, .Sad, .Ya],
    [.Lam, .Kaf],
    [.Alif, .Mim, .Ra, .Alif]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 36 ∧ verseTotal .Arabic v0_68 = 1871 := ⟨rfl, rfl⟩

/-- 18:70 (Pym 43, 4285). -/
def v0_69 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Ta, .Nun, .Ya],
    [.Fa, .Lam, .Alif],
    [.Ta, .Seen, .Alif, .Lam, .Nun, .Ya],
    [.Ain, .Nun],
    [.Shin, .Ya, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Hha, .Dal, .Tha],
    [.Lam, .Kaf],
    [.Mim, .Nun, .Ha],
    [.Dhal, .Kaf, .Ra, .Alif]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 43 ∧ verseTotal .Arabic v0_69 = 4285 := ⟨rfl, rfl⟩

/-- 18:71 (Pym 65, 7166). -/
def v0_70 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Tta, .Lam, .Qaf, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ra, .Kaf, .Ba, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Fa, .Ya, .Nun, .Ha],
    [.Kha, .Ra, .Qaf, .Ha, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Kha, .Ra, .Qaf, .Ta, .Ha, .Alif],
    [.Lam, .Ta, .Ghain, .Ra, .Qaf],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Ta],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Mim, .Ra, .Alif]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 65 ∧ verseTotal .Arabic v0_70 = 7166 := ⟨rfl, rfl⟩

/-- 18:72 (Pym 27, 1846). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim],
    [.Alif, .Qaf, .Lam],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Nun],
    [.Ta, .Seen, .Ta, .Tta, .Ya, .Ain],
    [.Mim, .Ain, .Ya],
    [.Sad, .Ba, .Ra, .Alif]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 27 ∧ verseTotal .Arabic v0_71 = 1846 := ⟨rfl, rfl⟩

/-- 18:73 (Pym 38, 3966). -/
def v0_72 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ta, .Waw, .Alif, .Kha, .Dhal, .Nun, .Ya],
    [.Ba, .Mim, .Alif],
    [.Nun, .Seen, .Ya, .Ta],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ra, .Ha, .Qaf, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Ya],
    [.Ain, .Seen, .Ra, .Alif]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 38 ∧ verseTotal .Arabic v0_72 = 3966 := ⟨rfl, rfl⟩

/-- 18:74 (Pym 64, 7055). -/
def v0_73 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Tta, .Lam, .Qaf, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Qaf, .Ya, .Alif],
    [.Ghain, .Lam, .Alif, .Mim, .Alif],
    [.Fa, .Qaf, .Ta, .Lam, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Qaf, .Ta, .Lam, .Ta],
    [.Nun, .Fa, .Seen, .Alif],
    [.Zay, .Kaf, .Ya, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Nun, .Fa, .Seen],
    [.Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Ta],
    [.Shin, .Ya, .Ya, .Alif],
    [.Nun, .Kaf, .Ra, .Alif]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 64 ∧ verseTotal .Arabic v0_73 = 7055 := ⟨rfl, rfl⟩

/-- 18:75 (Pym 29, 1896). -/
def v0_74 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim],
    [.Alif, .Qaf, .Lam],
    [.Lam, .Kaf],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Nun],
    [.Ta, .Seen, .Ta, .Tta, .Ya, .Ain],
    [.Mim, .Ain, .Ya],
    [.Sad, .Ba, .Ra, .Alif]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 29 ∧ verseTotal .Arabic v0_74 = 1896 := ⟨rfl, rfl⟩

/-- 18:76 (Pym 46, 4569). -/
def v0_75 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Kaf],
    [.Ain, .Nun],
    [.Shin, .Ya, .Alif],
    [.Ba, .Ain, .Dal, .Ha, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Sad, .Alif, .Hha, .Ba, .Nun, .Ya],
    [.Qaf, .Dal],
    [.Ba, .Lam, .Ghain, .Ta],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Ya],
    [.Ain, .Dhal, .Ra, .Alif]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 46 ∧ verseTotal .Arabic v0_75 = 4569 := ⟨rfl, rfl⟩

/-- 18:77 (Pym 103, 9059). -/
def v0_76 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Tta, .Lam, .Qaf, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ta, .Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Mim, .Alif],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Fa, .Alif, .Ba, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Dad, .Ya, .Fa, .Waw, .Ha, .Mim, .Alif],
    [.Fa, .Waw, .Jim, .Dal, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Jim, .Dal, .Alif, .Ra, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Nun, .Qaf, .Dad],
    [.Fa, .Alif, .Qaf, .Alif, .Mim, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Waw],
    [.Shin, .Ya, .Ta],
    [.Lam, .Alif, .Ta, .Kha, .Dhal, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Jim, .Ra, .Alif]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 103 ∧ verseTotal .Arabic v0_76 = 9059 := ⟨rfl, rfl⟩

/-- 18:78 (Pym 48, 3428). -/
def v0_77 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Ra, .Alif, .Qaf],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf],
    [.Seen, .Alif, .Nun, .Ba, .Ya, .Kaf],
    [.Ba, .Ta, .Alif, .Waw, .Ya, .Lam],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Seen, .Ta, .Tta, .Ain],
    [.Ain, .Lam, .Ya, .Ha],
    [.Sad, .Ba, .Ra, .Alif]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 48 ∧ verseTotal .Arabic v0_77 = 3428 := ⟨rfl, rfl⟩

/-- 18:79 (Pym 76, 5481). -/
def v0_78 : VerseOf .Arabic := [
    [.Alif, .Mim, .Alif],
    [.Alif, .Lam, .Seen, .Fa, .Ya, .Nun, .Ha],
    [.Fa, .Kaf, .Alif, .Nun, .Ta],
    [.Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Fa, .Alif, .Ra, .Dal, .Ta],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ya, .Ba, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Waw, .Ra, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Lam, .Kaf],
    [.Ya, .Alif, .Kha, .Dhal],
    [.Kaf, .Lam],
    [.Seen, .Fa, .Ya, .Nun, .Ha],
    [.Ghain, .Sad, .Ba, .Alif]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 76 ∧ verseTotal .Arabic v0_78 = 5481 := ⟨rfl, rfl⟩

/-- 18:80 (Pym 51, 4343). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Ghain, .Lam, .Alif, .Mim],
    [.Fa, .Kaf, .Alif, .Nun],
    [.Alif, .Ba, .Waw, .Alif, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Fa, .Kha, .Shin, .Ya, .Nun, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ra, .Ha, .Qaf, .Ha, .Mim, .Alif],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Alif],
    [.Waw, .Kaf, .Fa, .Ra, .Alif]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 51 ∧ verseTotal .Arabic v0_79 = 4343 := ⟨rfl, rfl⟩

/-- 18:81 (Pym 40, 2224). -/
def v0_80 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ba, .Dal, .Lam, .Ha, .Mim, .Alif],
    [.Ra, .Ba, .Ha, .Mim, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha],
    [.Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Qaf, .Ra, .Ba],
    [.Ra, .Hha, .Mim, .Alif]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 40 ∧ verseTotal .Arabic v0_80 = 2224 := ⟨rfl, rfl⟩

/-- 18:82 (Pym 148, 10833). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Jim, .Dal, .Alif, .Ra],
    [.Fa, .Kaf, .Alif, .Nun],
    [.Lam, .Ghain, .Lam, .Alif, .Mim, .Ya, .Nun],
    [.Ya, .Ta, .Ya, .Mim, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ta, .Hha, .Ta, .Ha],
    [.Kaf, .Nun, .Zay],
    [.Lam, .Ha, .Mim, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Ba, .Waw, .Ha, .Mim, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Alif, .Ra, .Alif, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun],
    [.Ya, .Ba, .Lam, .Ghain, .Alif],
    [.Alif, .Shin, .Dal, .Ha, .Mim, .Alif],
    [.Waw, .Ya, .Seen, .Ta, .Kha, .Ra, .Jim, .Alif],
    [.Kaf, .Nun, .Zay, .Ha, .Mim, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ain, .Lam, .Ta, .Ha],
    [.Ain, .Nun],
    [.Alif, .Mim, .Ra, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Ta, .Alif, .Waw, .Ya, .Lam],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Seen, .Tta, .Ain],
    [.Ain, .Lam, .Ya, .Ha],
    [.Sad, .Ba, .Ra, .Alif]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 148 ∧ verseTotal .Arabic v0_81 = 10833 := ⟨rfl, rfl⟩

/-- 18:83 (Pym 38, 3267). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Nun, .Ya, .Nun],
    [.Qaf, .Lam],
    [.Seen, .Alif, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun, .Ha],
    [.Dhal, .Kaf, .Ra, .Alif]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 38 ∧ verseTotal .Arabic v0_82 = 3267 := ⟨rfl, rfl⟩

/-- 18:84 (Pym 34, 2309). -/
def v0_83 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Mim, .Kaf, .Nun, .Alif],
    [.Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Seen, .Ba, .Ba, .Alif]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 34 ∧ verseTotal .Arabic v0_83 = 2309 := ⟨rfl, rfl⟩

/-- 18:85 (Pym 9, 618). -/
def v0_84 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Ba, .Ain],
    [.Seen, .Ba, .Ba, .Alif]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 9 ∧ verseTotal .Arabic v0_84 = 618 := ⟨rfl, rfl⟩

/-- 18:86 (Pym 91, 11077). -/
def v0_85 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Mim, .Ghain, .Ra, .Ba],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Jim, .Dal, .Ha, .Alif],
    [.Ta, .Ghain, .Ra, .Ba],
    [.Fa, .Ya],
    [.Ain, .Ya, .Nun],
    [.Hha, .Mim, .Ya, .Ha],
    [.Waw, .Waw, .Jim, .Dal],
    [.Ain, .Nun, .Dal, .Ha, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Ya, .Alif],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Nun, .Ya, .Nun],
    [.Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ain, .Dhal, .Ba],
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ta, .Kha, .Dhal],
    [.Fa, .Ya, .Ha, .Mim],
    [.Hha, .Seen, .Nun, .Alif]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 91 ∧ verseTotal .Arabic v0_85 = 11077 := ⟨rfl, rfl⟩

/-- 18:87 (Pym 46, 5200). -/
def v0_86 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Zah, .Lam, .Mim],
    [.Fa, .Seen, .Waw, .Fa],
    [.Nun, .Ain, .Dhal, .Ba, .Ha],
    [.Tha, .Mim],
    [.Ya, .Ra, .Dal],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha],
    [.Fa, .Ya, .Ain, .Dhal, .Ba, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Nun, .Kaf, .Ra, .Alif]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 46 ∧ verseTotal .Arabic v0_86 = 5200 := ⟨rfl, rfl⟩

/-- 18:88 (Pym 50, 1731). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Lam, .Ha],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Waw, .Seen, .Nun, .Qaf, .Waw, .Lam],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Ya, .Seen, .Ra, .Alif]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 50 ∧ verseTotal .Arabic v0_87 = 1731 := ⟨rfl, rfl⟩

/-- 18:89 (Pym 10, 1078). -/
def v0_88 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ta, .Ba, .Ain],
    [.Seen, .Ba, .Ba, .Alif]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 10 ∧ verseTotal .Arabic v0_88 = 1078 := ⟨rfl, rfl⟩

/-- 18:90 (Pym 53, 4631). -/
def v0_89 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Mim, .Tta, .Lam, .Ain],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Jim, .Dal, .Ha, .Alif],
    [.Ta, .Tta, .Lam, .Ain],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Mim],
    [.Nun, .Jim, .Ain, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha, .Alif],
    [.Seen, .Ta, .Ra, .Alif]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 53 ∧ verseTotal .Arabic v0_89 = 4631 := ⟨rfl, rfl⟩

/-- 18:91 (Pym 23, 1844). -/
def v0_90 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Hha, .Tta, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Lam, .Dal, .Ya, .Ha],
    [.Kha, .Ba, .Ra, .Alif]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 23 ∧ verseTotal .Arabic v0_90 = 1844 := ⟨rfl, rfl⟩

/-- 18:92 (Pym 10, 1078). -/
def v0_91 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ta, .Ba, .Ain],
    [.Seen, .Ba, .Ba, .Alif]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 10 ∧ verseTotal .Arabic v0_91 = 1078 := ⟨rfl, rfl⟩

/-- 18:93 (Pym 51, 3235). -/
def v0_92 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Seen, .Dal, .Ya, .Nun],
    [.Waw, .Jim, .Dal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha, .Mim, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Alif, .Dal, .Waw, .Nun],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun],
    [.Qaf, .Waw, .Lam, .Alif]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 51 ∧ verseTotal .Arabic v0_92 = 3235 := ⟨rfl, rfl⟩

/-- 18:94 (Pym 78, 4863). -/
def v0_93 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Nun, .Ya, .Nun],
    [.Alif, .Nun],
    [.Ya, .Alif, .Jim, .Waw, .Jim],
    [.Waw, .Mim, .Alif, .Jim, .Waw, .Jim],
    [.Mim, .Fa, .Seen, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ha, .Lam],
    [.Nun, .Jim, .Ain, .Lam],
    [.Lam, .Kaf],
    [.Kha, .Ra, .Jim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ta, .Jim, .Ain, .Lam],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Ha, .Mim],
    [.Seen, .Dal, .Alif]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 78 ∧ verseTotal .Arabic v0_93 = 4863 := ⟨rfl, rfl⟩

/-- 18:95 (Pym 49, 2383). -/
def v0_94 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Mim, .Alif],
    [.Mim, .Kaf, .Nun, .Ya],
    [.Fa, .Ya, .Ha],
    [.Ra, .Ba, .Ya],
    [.Kha, .Ya, .Ra],
    [.Fa, .Alif, .Ain, .Ya, .Nun, .Waw, .Nun, .Ya],
    [.Ba, .Qaf, .Waw, .Ha],
    [.Alif, .Jim, .Ain, .Lam],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ra, .Dal, .Mim, .Alif]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 49 ∧ verseTotal .Arabic v0_94 = 2383 := ⟨rfl, rfl⟩

/-- 18:96 (Pym 77, 6910). -/
def v0_95 : VerseOf .Arabic := [
    [.Alif, .Ta, .Waw, .Nun, .Ya],
    [.Zay, .Ba, .Ra],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Dal],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Seen, .Alif, .Waw, .Ya],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Sad, .Dal, .Fa, .Ya, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Fa, .Kha, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Ain, .Lam, .Ha],
    [.Nun, .Alif, .Ra, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ta, .Waw, .Nun, .Ya],
    [.Alif, .Fa, .Ra, .Ghain],
    [.Ain, .Lam, .Ya, .Ha],
    [.Qaf, .Tta, .Ra, .Alif]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 77 ∧ verseTotal .Arabic v0_95 = 6910 := ⟨rfl, rfl⟩

/-- 18:97 (Pym 35, 2229). -/
def v0_96 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Alif, .Seen, .Tta, .Alif, .Ain, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Zah, .Ha, .Ra, .Waw, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Tta, .Alif, .Ain, .Waw, .Alif],
    [.Lam, .Ha],
    [.Nun, .Qaf, .Ba, .Alif]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 35 ∧ verseTotal .Arabic v0_96 = 2229 := ⟨rfl, rfl⟩

/-- 18:98 (Pym 49, 3083). -/
def v0_97 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ya],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Waw, .Ain, .Dal],
    [.Ra, .Ba, .Ya],
    [.Jim, .Ain, .Lam, .Ha],
    [.Dal, .Kaf, .Alif, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Ra, .Ba, .Ya],
    [.Hha, .Qaf, .Alif]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 49 ∧ verseTotal .Arabic v0_97 = 3083 := ⟨rfl, rfl⟩

/-- 18:99 (Pym 48, 4937). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Mim, .Waw, .Jim],
    [.Fa, .Ya],
    [.Ba, .Ain, .Dad],
    [.Waw, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Fa, .Jim, .Mim, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Jim, .Mim, .Ain, .Alif]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 48 ∧ verseTotal .Arabic v0_98 = 4937 := ⟨rfl, rfl⟩

/-- 18:100 (Pym 27, 3483). -/
def v0_99 : VerseOf .Arabic := [
    [.Waw, .Ain, .Ra, .Dad, .Nun, .Alif],
    [.Jim, .Ha, .Nun, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Ra, .Dad, .Alif]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 27 ∧ verseTotal .Arabic v0_99 = 3483 := ⟨rfl, rfl⟩

/-- 18:101 (Pym 47, 4490). -/
def v0_100 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Ain, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ghain, .Tta, .Alif, .Alif],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Seen, .Mim, .Ain, .Alif]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 47 ∧ verseTotal .Arabic v0_100 = 4490 := ⟨rfl, rfl⟩

/-- 18:102 (Pym 65, 4498). -/
def v0_101 : VerseOf .Arabic := [
    [.Alif, .Fa, .Hha, .Seen, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ya],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Jim, .Ha, .Nun, .Mim],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Nun, .Zay, .Lam, .Alif]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 65 ∧ verseTotal .Arabic v0_101 = 4498 := ⟨rfl, rfl⟩

/-- 18:103 (Pym 25, 1434). -/
def v0_102 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Nun, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Seen, .Ra, .Ya, .Nun],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Alif]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 25 ∧ verseTotal .Arabic v0_102 = 1434 := ⟨rfl, rfl⟩

/-- 18:104 (Pym 49, 2725). -/
def v0_103 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Dad, .Lam],
    [.Seen, .Ain, .Ya, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ya, .Hha, .Seen, .Nun, .Waw, .Nun],
    [.Sad, .Nun, .Ain, .Alif]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 49 ∧ verseTotal .Arabic v0_103 = 2725 := ⟨rfl, rfl⟩

/-- 18:105 (Pym 66, 3357). -/
def v0_104 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Qaf, .Alif, .Ya, .Ha],
    [.Fa, .Hha, .Ba, .Tta, .Ta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Nun, .Qaf, .Ya, .Mim],
    [.Lam, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Zay, .Nun, .Alif]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 66 ∧ verseTotal .Arabic v0_104 = 3357 := ⟨rfl, rfl⟩

/-- 18:106 (Pym 42, 3721). -/
def v0_105 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Waw, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Waw, .Ra, .Seen, .Lam, .Ya],
    [.Ha, .Zay, .Waw, .Alif]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 42 ∧ verseTotal .Arabic v0_105 = 3721 := ⟨rfl, rfl⟩

/-- 18:107 (Pym 48, 3123). -/
def v0_106 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Fa, .Ra, .Dal, .Waw, .Seen],
    [.Nun, .Zay, .Lam, .Alif]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 48 ∧ verseTotal .Arabic v0_106 = 3123 := ⟨rfl, rfl⟩

/-- 18:108 (Pym 25, 2061). -/
def v0_107 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ba, .Ghain, .Waw, .Nun],
    [.Ain, .Nun, .Ha, .Alif],
    [.Hha, .Waw, .Lam, .Alif]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 25 ∧ verseTotal .Arabic v0_107 = 2061 := ⟨rfl, rfl⟩

/-- 18:109 (Pym 68, 3818). -/
def v0_108 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Mim, .Dal, .Alif, .Dal, .Alif],
    [.Lam, .Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Ra, .Ba, .Ya],
    [.Lam, .Nun, .Fa, .Dal],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Nun, .Fa, .Dal],
    [.Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Ra, .Ba, .Ya],
    [.Waw, .Lam, .Waw],
    [.Jim, .Ya, .Nun, .Alif],
    [.Ba, .Mim, .Tha, .Lam, .Ha],
    [.Mim, .Dal, .Dal, .Alif]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 68 ∧ verseTotal .Arabic v0_108 = 3818 := ⟨rfl, rfl⟩

/-- 18:110 (Pym 92, 3926). -/
def v0_109 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Kaf, .Mim],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Fa, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Jim, .Waw],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Ra, .Ba, .Ha],
    [.Fa, .Lam, .Ya, .Ain, .Mim, .Lam],
    [.Ain, .Mim, .Lam, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Ra, .Ba, .Ha],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 92 ∧ verseTotal .Arabic v0_109 = 3926 := ⟨rfl, rfl⟩
