/-!
# The Tapestry — Quran 109, part 1 of 1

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


/-- 109:1 (Pym 35, 1332). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 35 ∧ verseTotal .Arabic v0_0 = 1332 := ⟨rfl, rfl⟩

/-- 109:2 (Pym 14, 681). -/
def v0_1 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Alif, .Ain, .Ba, .Dal],
    [.Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 14 ∧ verseTotal .Arabic v0_1 = 681 := ⟨rfl, rfl⟩

/-- 109:3 (Pym 19, 779). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ain, .Alif, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Ain, .Ba, .Dal]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 19 ∧ verseTotal .Arabic v0_2 = 779 := ⟨rfl, rfl⟩

/-- 109:4 (Pym 17, 723). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ain, .Alif, .Ba, .Dal],
    [.Mim, .Alif],
    [.Ain, .Ba, .Dal, .Ta, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 17 ∧ verseTotal .Arabic v0_3 = 723 := ⟨rfl, rfl⟩

/-- 109:5 (Pym 19, 779). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ain, .Alif, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Ain, .Ba, .Dal]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 19 ∧ verseTotal .Arabic v0_4 = 779 := ⟨rfl, rfl⟩

/-- 109:6 (Pym 14, 324). -/
def v0_5 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Mim],
    [.Dal, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Ya],
    [.Dal, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 14 ∧ verseTotal .Arabic v0_5 = 324 := ⟨rfl, rfl⟩
