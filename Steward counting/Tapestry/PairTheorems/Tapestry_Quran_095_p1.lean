/-!
# The Tapestry — Quran 095, part 1 of 1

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


/-- 95:1 (Pym 33, 1793). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Ta, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Zay, .Ya, .Ta, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 33 ∧ verseTotal .Arabic v0_0 = 1793 := ⟨rfl, rfl⟩

/-- 95:2 (Pym 9, 401). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Tta, .Waw, .Ra],
    [.Seen, .Ya, .Nun, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 9 ∧ verseTotal .Arabic v0_1 = 401 := ⟨rfl, rfl⟩

/-- 95:3 (Pym 15, 911). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Dal],
    [.Alif, .Lam, .Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 15 ∧ verseTotal .Arabic v0_2 = 911 := ⟨rfl, rfl⟩

/-- 95:4 (Pym 26, 1873). -/
def v0_3 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Ta, .Qaf, .Waw, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 26 ∧ verseTotal .Arabic v0_3 = 1873 := ⟨rfl, rfl⟩

/-- 95:5 (Pym 18, 1206). -/
def v0_4 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ra, .Dal, .Dal, .Nun, .Alif, .Ha],
    [.Alif, .Seen, .Fa, .Lam],
    [.Seen, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 18 ∧ verseTotal .Arabic v0_4 = 1206 := ⟨rfl, rfl⟩

/-- 95:6 (Pym 42, 3390). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 42 ∧ verseTotal .Arabic v0_5 = 3390 := ⟨rfl, rfl⟩

/-- 95:7 (Pym 17, 1046). -/
def v0_6 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Ya, .Kaf, .Dhal, .Ba, .Kaf],
    [.Ba, .Ain, .Dal],
    [.Ba, .Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 17 ∧ verseTotal .Arabic v0_6 = 1046 := ⟨rfl, rfl⟩

/-- 95:8 (Pym 21, 398). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Alif, .Kaf, .Mim, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 21 ∧ verseTotal .Arabic v0_7 = 398 := ⟨rfl, rfl⟩
