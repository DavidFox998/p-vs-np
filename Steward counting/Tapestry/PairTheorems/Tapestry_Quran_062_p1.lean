/-!
# The Tapestry — Quran 062, part 1 of 1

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


/-- 62:1 (Pym 71, 3326). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Seen, .Ba, .Hha],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Dal, .Waw, .Seen],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 71 ∧ verseTotal .Arabic v0_0 = 3326 := ⟨rfl, rfl⟩

/-- 62:2 (Pym 92, 5309). -/
def v0_1 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ain, .Tha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ya, .Ya, .Nun],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Ya, .Zay, .Kaf, .Ya, .Ha, .Mim],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 92 ∧ verseTotal .Arabic v0_1 = 5309 := ⟨rfl, rfl⟩

/-- 62:3 (Pym 37, 1526). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ra, .Ya, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Mim, .Alif],
    [.Ya, .Lam, .Hha, .Qaf, .Waw, .Alif],
    [.Ba, .Ha, .Mim],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 37 ∧ verseTotal .Arabic v0_2 = 1526 := ⟨rfl, rfl⟩

/-- 62:4 (Pym 39, 5329). -/
def v0_3 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ta, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 39 ∧ verseTotal .Arabic v0_3 = 5329 := ⟨rfl, rfl⟩

/-- 62:5 (Pym 105, 8290). -/
def v0_4 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Hha, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Tha, .Mim],
    [.Lam, .Mim],
    [.Ya, .Hha, .Mim, .Lam, .Waw, .Ha, .Alif],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Alif, .Ra],
    [.Ya, .Hha, .Mim, .Lam],
    [.Alif, .Seen, .Fa, .Alif, .Ra, .Alif],
    [.Ba, .Ya, .Seen],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 105 ∧ verseTotal .Arabic v0_4 = 8290 := ⟨rfl, rfl⟩

/-- 62:6 (Pym 71, 3961). -/
def v0_5 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Zay, .Ain, .Mim, .Ta, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ta, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 71 ∧ verseTotal .Arabic v0_5 = 3961 := ⟨rfl, rfl⟩

/-- 62:7 (Pym 45, 2549). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Ta, .Mim, .Nun, .Waw, .Nun, .Ha],
    [.Alif, .Ba, .Dal, .Alif],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 45 ∧ verseTotal .Arabic v0_6 = 2549 := ⟨rfl, rfl⟩

/-- 62:8 (Pym 79, 6745). -/
def v0_7 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Fa, .Ra, .Waw, .Nun],
    [.Mim, .Nun, .Ha],
    [.Fa, .Alif, .Nun, .Ha],
    [.Mim, .Lam, .Alif, .Qaf, .Ya, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ta, .Ra, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 79 ∧ verseTotal .Arabic v0_7 = 6745 := ⟨rfl, rfl⟩

/-- 62:9 (Pym 88, 7288). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Nun, .Waw, .Dal, .Ya],
    [.Lam, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Jim, .Mim, .Ain, .Ha],
    [.Fa, .Alif, .Seen, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Dhal, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Ya, .Ain],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 88 ∧ verseTotal .Arabic v0_8 = 7288 := ⟨rfl, rfl⟩

/-- 62:10 (Pym 72, 9386). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya, .Ta],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Fa, .Alif, .Nun, .Ta, .Shin, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 72 ∧ verseTotal .Arabic v0_9 = 9386 := ⟨rfl, rfl⟩

/-- 62:11 (Pym 88, 6713). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Ta, .Jim, .Alif, .Ra, .Ha],
    [.Alif, .Waw],
    [.Lam, .Ha, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Dad, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Ta, .Ra, .Kaf, .Waw, .Kaf],
    [.Qaf, .Alif, .Ya, .Mim, .Alif],
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha, .Waw],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Ta, .Jim, .Alif, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ra, .Alif, .Zay, .Qaf, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 88 ∧ verseTotal .Arabic v0_10 = 6713 := ⟨rfl, rfl⟩
