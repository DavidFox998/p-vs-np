/-!
# The Tapestry — Quran 093, part 1 of 1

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


/-- 93:1 (Pym 25, 1641). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Dad, .Hha, .Ya]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 25 ∧ verseTotal .Arabic v0_0 = 1641 := ⟨rfl, rfl⟩

/-- 93:2 (Pym 12, 882). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Seen, .Jim, .Ya]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 12 ∧ verseTotal .Arabic v0_1 = 882 := ⟨rfl, rfl⟩

/-- 93:3 (Pym 15, 550). -/
def v0_2 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Waw, .Dal, .Ain, .Kaf],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Qaf, .Lam, .Ya]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 15 ∧ verseTotal .Arabic v0_2 = 550 := ⟨rfl, rfl⟩

/-- 93:4 (Pym 20, 1900). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 20 ∧ verseTotal .Arabic v0_3 = 1900 := ⟨rfl, rfl⟩

/-- 93:5 (Pym 18, 2013). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Lam, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Tta, .Ya, .Kaf],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Ta, .Ra, .Dad, .Ya]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 18 ∧ verseTotal .Arabic v0_4 = 2013 := ⟨rfl, rfl⟩

/-- 93:6 (Pym 16, 666). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Jim, .Dal, .Kaf],
    [.Ya, .Ta, .Ya, .Mim, .Alif],
    [.Fa, .Alif, .Waw, .Ya]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 16 ∧ verseTotal .Arabic v0_5 = 666 := ⟨rfl, rfl⟩

/-- 93:7 (Pym 13, 970). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Waw, .Jim, .Dal, .Kaf],
    [.Dad, .Alif, .Lam, .Alif],
    [.Fa, .Ha, .Dal, .Ya]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 13 ∧ verseTotal .Arabic v0_6 = 970 := ⟨rfl, rfl⟩

/-- 93:8 (Pym 15, 1292). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Waw, .Jim, .Dal, .Kaf],
    [.Ain, .Alif, .Ya, .Lam, .Alif],
    [.Fa, .Alif, .Ghain, .Nun, .Ya]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 15 ∧ verseTotal .Arabic v0_7 = 1292 := ⟨rfl, rfl⟩

/-- 93:9 (Pym 17, 1429). -/
def v0_8 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Ya, .Ta, .Ya, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Qaf, .Ha, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 17 ∧ verseTotal .Arabic v0_8 = 1429 := ⟨rfl, rfl⟩

/-- 93:10 (Pym 17, 946). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Seen, .Alif, .Ya, .Lam],
    [.Fa, .Lam, .Alif],
    [.Ta, .Nun, .Ha, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 17 ∧ verseTotal .Arabic v0_9 = 946 := ⟨rfl, rfl⟩

/-- 93:11 (Pym 16, 1029). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Ba, .Nun, .Ain, .Mim, .Ha],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Hha, .Dal, .Tha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 16 ∧ verseTotal .Arabic v0_10 = 1029 := ⟨rfl, rfl⟩
