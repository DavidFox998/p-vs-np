/-!
# The Tapestry — Quran 063, part 1 of 1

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


/-- 63:1 (Pym 101, 5068). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Shin, .Ha, .Dal],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Shin, .Ha, .Dal],
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 101 ∧ verseTotal .Arabic v0_0 = 5068 := ⟨rfl, rfl⟩

/-- 63:2 (Pym 51, 2865). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Jim, .Nun, .Ha],
    [.Fa, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 51 ∧ verseTotal .Arabic v0_1 = 2865 := ⟨rfl, rfl⟩

/-- 63:3 (Pym 44, 2654). -/
def v0_2 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Tha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Tta, .Ba, .Ain],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 44 ∧ verseTotal .Arabic v0_2 = 2654 := ⟨rfl, rfl⟩

/-- 63:4 (Pym 104, 6696). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Ya, .Ta, .Ha, .Mim],
    [.Ta, .Ain, .Jim, .Ba, .Kaf],
    [.Alif, .Jim, .Seen, .Alif, .Mim, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ta, .Seen, .Mim, .Ain],
    [.Lam, .Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Kha, .Shin, .Ba],
    [.Mim, .Seen, .Nun, .Dal, .Ha],
    [.Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Kaf, .Lam],
    [.Sad, .Ya, .Hha, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dal, .Waw],
    [.Fa, .Alif, .Hha, .Dhal, .Ra, .Ha, .Mim],
    [.Qaf, .Alif, .Ta, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Ya, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 104 ∧ verseTotal .Arabic v0_3 = 6696 := ⟨rfl, rfl⟩

/-- 63:5 (Pym 66, 5639). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Ta, .Ain, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Waw, .Waw, .Alif],
    [.Ra, .Alif, .Waw, .Seen, .Ha, .Mim],
    [.Waw, .Ra, .Alif, .Ya, .Ta, .Ha, .Mim],
    [.Ya, .Sad, .Dal, .Waw, .Nun],
    [.Waw, .Ha, .Mim],
    [.Mim, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 66 ∧ verseTotal .Arabic v0_4 = 5639 := ⟨rfl, rfl⟩

/-- 63:6 (Pym 70, 6962). -/
def v0_5 : VerseOf .Arabic := [
    [.Seen, .Waw, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Ta],
    [.Lam, .Ha, .Mim],
    [.Alif, .Mim],
    [.Lam, .Mim],
    [.Ta, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Lam, .Nun],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 70 ∧ verseTotal .Arabic v0_5 = 6962 := ⟨rfl, rfl⟩

/-- 63:7 (Pym 90, 6823). -/
def v0_6 : VerseOf .Arabic := [
    [.Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ya, .Nun, .Fa, .Dad, .Waw, .Alif],
    [.Waw, .Lam, .Lam, .Ha],
    [.Kha, .Zay, .Alif, .Ya, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 90 ∧ verseTotal .Arabic v0_6 = 6823 := ⟨rfl, rfl⟩

/-- 63:8 (Pym 90, 4145). -/
def v0_7 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Ya, .Nun],
    [.Ra, .Jim, .Ain, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Lam, .Ya, .Kha, .Ra, .Jim, .Nun],
    [.Alif, .Lam, .Alif, .Ain, .Zay],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Dhal, .Lam],
    [.Waw, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Waw, .Lam, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 90 ∧ verseTotal .Arabic v0_7 = 4145 := ⟨rfl, rfl⟩

/-- 63:9 (Pym 75, 5002). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Fa, .Ain, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 75 ∧ verseTotal .Arabic v0_8 = 5002 := ⟨rfl, rfl⟩

/-- 63:10 (Pym 85, 4842). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Alif, .Hha, .Dal, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Ra, .Ba],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Kha, .Ra, .Ta, .Nun, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Qaf, .Ra, .Ya, .Ba],
    [.Fa, .Alif, .Sad, .Dal, .Qaf],
    [.Waw, .Alif, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 85 ∧ verseTotal .Arabic v0_9 = 4842 := ⟨rfl, rfl⟩

/-- 63:11 (Pym 44, 3429). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun],
    [.Ya, .Waw, .Kha, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Fa, .Seen, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Jim, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 44 ∧ verseTotal .Arabic v0_10 = 3429 := ⟨rfl, rfl⟩
