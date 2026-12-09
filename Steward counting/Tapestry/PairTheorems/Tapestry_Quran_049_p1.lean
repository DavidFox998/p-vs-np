/-!
# The Tapestry — Quran 049, part 1 of 1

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


/-- 49:1 (Pym 83, 3771). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Dal, .Mim, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 83 ∧ verseTotal .Arabic v0_0 = 3771 := ⟨rfl, rfl⟩

/-- 49:2 (Pym 98, 8182). -/
def v0_1 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ra, .Fa, .Ain, .Waw, .Alif],
    [.Alif, .Sad, .Waw, .Alif, .Ta, .Kaf, .Mim],
    [.Fa, .Waw, .Qaf],
    [.Sad, .Waw, .Ta],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ha, .Ra, .Waw, .Alif],
    [.Lam, .Ha],
    [.Ba, .Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Kaf, .Jim, .Ha, .Ra],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Alif, .Nun],
    [.Ta, .Hha, .Ba, .Tta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 98 ∧ verseTotal .Arabic v0_1 = 8182 := ⟨rfl, rfl⟩

/-- 49:3 (Pym 77, 8549). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ghain, .Dad, .Waw, .Nun],
    [.Alif, .Sad, .Waw, .Alif, .Ta, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Ta, .Hha, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Lam, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Alif, .Jim, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 77 ∧ verseTotal .Arabic v0_2 = 8549 := ⟨rfl, rfl⟩

/-- 49:4 (Pym 41, 2987). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Alif, .Dal, .Waw, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Waw, .Ra, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Jim, .Ra, .Alif, .Ta],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 41 ∧ verseTotal .Arabic v0_3 = 2987 := ⟨rfl, rfl⟩

/-- 49:5 (Pym 48, 4747). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ta, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 48 ∧ verseTotal .Arabic v0_4 = 4747 := ⟨rfl, rfl⟩

/-- 49:6 (Pym 79, 4144). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Qaf],
    [.Ba, .Nun, .Ba, .Alif],
    [.Fa, .Ta, .Ba, .Ya, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Sad, .Ya, .Ba, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ba, .Jim, .Ha, .Alif, .Lam, .Ha],
    [.Fa, .Ta, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Fa, .Ain, .Lam, .Ta, .Mim],
    [.Nun, .Alif, .Dal, .Mim, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 79 ∧ verseTotal .Arabic v0_5 = 4144 := ⟨rfl, rfl⟩

/-- 49:7 (Pym 127, 5376). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Waw],
    [.Ya, .Tta, .Ya, .Ain, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Lam, .Ain, .Nun, .Ta, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Ba, .Ba],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Zay, .Ya, .Nun, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Waw, .Alif, .Lam, .Fa, .Seen, .Waw, .Qaf],
    [.Waw, .Alif, .Lam, .Ain, .Sad, .Ya, .Alif, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ra, .Alif, .Shin, .Dal, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 127 ∧ verseTotal .Arabic v0_6 = 5376 := ⟨rfl, rfl⟩

/-- 49:8 (Pym 28, 1538). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Dad, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Nun, .Ain, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 28 ∧ verseTotal .Arabic v0_7 = 1538 := ⟨rfl, rfl⟩

/-- 49:9 (Pym 144, 10154). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Tta, .Alif, .Ya, .Fa, .Ta, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Qaf, .Ta, .Ta, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Fa, .Alif, .Nun],
    [.Ba, .Ghain, .Ta],
    [.Alif, .Hha, .Dal, .Alif, .Ha, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya],
    [.Fa, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ta, .Ba, .Ghain, .Ya],
    [.Hha, .Ta, .Ya],
    [.Ta, .Fa, .Ya, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Fa, .Alif, .Alif, .Ta],
    [.Fa, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Ba, .Alif, .Lam, .Ain, .Dal, .Lam],
    [.Waw, .Alif, .Qaf, .Seen, .Tta, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Qaf, .Seen, .Tta, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 144 ∧ verseTotal .Arabic v0_8 = 10154 := ⟨rfl, rfl⟩

/-- 49:10 (Pym 53, 3356). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Kha, .Waw, .Ha],
    [.Fa, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Kha, .Waw, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 53 ∧ verseTotal .Arabic v0_9 = 3356 := ⟨rfl, rfl⟩

/-- 49:11 (Pym 159, 8969). -/
def v0_10 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Kha, .Ra],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Nun, .Seen, .Alif, .Alif],
    [.Mim, .Nun],
    [.Nun, .Seen, .Alif, .Alif],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Lam, .Mim, .Zay, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Alif, .Ba, .Zay, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Alif, .Lam, .Qaf, .Alif, .Ba],
    [.Ba, .Ya, .Seen],
    [.Alif, .Lam, .Alif, .Seen, .Mim],
    [.Alif, .Lam, .Fa, .Seen, .Waw, .Qaf],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ta, .Ba],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 159 ∧ verseTotal .Arabic v0_10 = 8969 := ⟨rfl, rfl⟩

/-- 49:12 (Pym 129, 12919). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Jim, .Ta, .Nun, .Ba, .Waw, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Nun],
    [.Alif, .Nun],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Zah, .Nun],
    [.Alif, .Tha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Seen, .Seen, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ghain, .Ta, .Ba],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ba, .Ain, .Dad, .Alif],
    [.Alif, .Ya, .Hha, .Ba],
    [.Alif, .Hha, .Dal, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Alif, .Kaf, .Lam],
    [.Lam, .Hha, .Mim],
    [.Alif, .Kha, .Ya, .Ha],
    [.Mim, .Ya, .Ta, .Alif],
    [.Fa, .Kaf, .Ra, .Ha, .Ta, .Mim, .Waw, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Waw, .Alif, .Ba],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 129 ∧ verseTotal .Arabic v0_11 = 12919 := ⟨rfl, rfl⟩

/-- 49:13 (Pym 93, 6379). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Waw, .Alif, .Nun, .Tha, .Ya],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Kaf, .Mim],
    [.Shin, .Ain, .Waw, .Ba, .Alif],
    [.Waw, .Qaf, .Ba, .Alif, .Ya, .Lam],
    [.Lam, .Ta, .Ain, .Alif, .Ra, .Fa, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Ra, .Mim, .Kaf, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ta, .Qaf, .Alif, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 93 ∧ verseTotal .Arabic v0_12 = 6379 := ⟨rfl, rfl⟩

/-- 49:14 (Pym 116, 6935). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Alif, .Mim, .Nun, .Alif],
    [.Qaf, .Lam],
    [.Lam, .Mim],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Seen, .Lam, .Mim, .Nun, .Alif],
    [.Waw, .Lam, .Mim, .Alif],
    [.Ya, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Lam, .Ta, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 116 ∧ verseTotal .Arabic v0_13 = 6935 := ⟨rfl, rfl⟩

/-- 49:15 (Pym 91, 3854). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Tha, .Mim],
    [.Lam, .Mim],
    [.Ya, .Ra, .Ta, .Alif, .Ba, .Waw, .Alif],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 91 ∧ verseTotal .Arabic v0_14 = 3854 := ⟨rfl, rfl⟩

/-- 49:16 (Pym 65, 3565). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Dal, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 65 ∧ verseTotal .Arabic v0_15 = 3565 := ⟨rfl, rfl⟩

/-- 49:17 (Pym 76, 2902). -/
def v0_16 : VerseOf .Arabic := [
    [.Ya, .Mim, .Nun, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Nun],
    [.Alif, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Ta, .Mim, .Nun, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Seen, .Lam, .Alif, .Mim, .Kaf, .Mim],
    [.Ba, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Mim, .Nun],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ha, .Dal, .Alif, .Kaf, .Mim],
    [.Lam, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 76 ∧ verseTotal .Arabic v0_16 = 2902 := ⟨rfl, rfl⟩

/-- 49:18 (Pym 45, 3869). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Ghain, .Ya, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Sad, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 45 ∧ verseTotal .Arabic v0_17 = 3869 := ⟨rfl, rfl⟩
