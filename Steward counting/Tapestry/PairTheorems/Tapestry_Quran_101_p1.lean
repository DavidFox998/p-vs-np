/-!
# The Tapestry — Quran 101, part 1 of 1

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


/-- 101:1 (Pym 26, 1193). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Qaf, .Alif, .Ra, .Ain, .Ha]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 26 ∧ verseTotal .Arabic v0_0 = 1193 := ⟨rfl, rfl⟩

/-- 101:2 (Pym 9, 448). -/
def v0_1 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Lam, .Qaf, .Alif, .Ra, .Ain, .Ha]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 9 ∧ verseTotal .Arabic v0_1 = 448 := ⟨rfl, rfl⟩

/-- 101:3 (Pym 17, 721). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Alif, .Lam, .Qaf, .Alif, .Ra, .Ain, .Ha]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 17 ∧ verseTotal .Arabic v0_2 = 721 := ⟨rfl, rfl⟩

/-- 101:4 (Pym 26, 1995). -/
def v0_3 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Alif, .Lam, .Fa, .Ra, .Alif, .Shin],
    [.Alif, .Lam, .Mim, .Ba, .Tha, .Waw, .Tha]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 26 ∧ verseTotal .Arabic v0_3 = 1995 := ⟨rfl, rfl⟩

/-- 101:5 (Pym 24, 1232). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Ta, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Kaf, .Alif, .Lam, .Ain, .Ha, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Fa, .Waw, .Shin]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 24 ∧ verseTotal .Arabic v0_4 = 1232 := ⟨rfl, rfl⟩

/-- 101:6 (Pym 17, 1361). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Tha, .Qaf, .Lam, .Ta],
    [.Mim, .Waw, .Alif, .Zay, .Ya, .Nun, .Ha]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 17 ∧ verseTotal .Arabic v0_5 = 1361 := ⟨rfl, rfl⟩

/-- 101:7 (Pym 14, 1582). -/
def v0_6 : VerseOf .Arabic := [
    [.Fa, .Ha, .Waw],
    [.Fa, .Ya],
    [.Ain, .Ya, .Shin, .Ha],
    [.Ra, .Alif, .Dad, .Ya, .Ha]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 14 ∧ verseTotal .Arabic v0_6 = 1582 := ⟨rfl, rfl⟩

/-- 101:8 (Pym 16, 1337). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Kha, .Fa, .Ta],
    [.Mim, .Waw, .Alif, .Zay, .Ya, .Nun, .Ha]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 16 ∧ verseTotal .Arabic v0_7 = 1337 := ⟨rfl, rfl⟩

/-- 101:9 (Pym 9, 153). -/
def v0_8 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Ha],
    [.Ha, .Alif, .Waw, .Ya, .Ha]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 9 ∧ verseTotal .Arabic v0_8 = 153 := ⟨rfl, rfl⟩

/-- 101:10 (Pym 13, 334). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Ha, .Ya, .Ha]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 13 ∧ verseTotal .Arabic v0_9 = 334 := ⟨rfl, rfl⟩

/-- 101:11 (Pym 8, 315). -/
def v0_10 : VerseOf .Arabic := [
    [.Nun, .Alif, .Ra],
    [.Hha, .Alif, .Mim, .Ya, .Ha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 8 ∧ verseTotal .Arabic v0_10 = 315 := ⟨rfl, rfl⟩
