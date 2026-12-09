/-!
# The Tapestry — Quran 014, part 1 of 1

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


/-- 14:1 (Pym 91, 6399). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Ra],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Lam, .Ta, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 91 ∧ verseTotal .Arabic v0_0 = 6399 := ⟨rfl, rfl⟩

/-- 14:2 (Pym 54, 4335). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 54 ∧ verseTotal .Arabic v0_1 = 4335 := ⟨rfl, rfl⟩

/-- 14:3 (Pym 76, 5143). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Ta, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ba, .Ghain, .Waw, .Nun, .Ha, .Alif],
    [.Ain, .Waw, .Jim, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 76 ∧ verseTotal .Arabic v0_2 = 5143 := ⟨rfl, rfl⟩

/-- 14:4 (Pym 75, 3354). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Ba, .Lam, .Seen, .Alif, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Lam, .Ya, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 75 ∧ verseTotal .Arabic v0_3 = 3354 := ⟨rfl, rfl⟩

/-- 14:5 (Pym 86, 7227). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Nun],
    [.Alif, .Kha, .Ra, .Jim],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Waw, .Dhal, .Kaf, .Ra, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Alif, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Kaf, .Lam],
    [.Sad, .Ba, .Alif, .Ra],
    [.Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 86 ∧ verseTotal .Arabic v0_4 = 7227 := ⟨rfl, rfl⟩

/-- 14:6 (Pym 117, 8821). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Jim, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ya, .Seen, .Waw, .Mim, .Waw, .Nun, .Kaf, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Ya, .Dhal, .Ba, .Hha, .Waw, .Nun],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Ya, .Seen, .Ta, .Hha, .Ya, .Waw, .Nun],
    [.Nun, .Seen, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Fa, .Ya],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Ba, .Lam, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 117 ∧ verseTotal .Arabic v0_5 = 8821 := ⟨rfl, rfl⟩

/-- 14:7 (Pym 48, 5350). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ta, .Alif, .Dhal, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Ya, .Nun],
    [.Shin, .Kaf, .Ra, .Ta, .Mim],
    [.Lam, .Alif, .Zay, .Ya, .Dal, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Lam, .Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 48 ∧ verseTotal .Arabic v0_6 = 5350 := ⟨rfl, rfl⟩

/-- 14:8 (Pym 50, 4193). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ghain, .Nun, .Ya],
    [.Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 50 ∧ verseTotal .Arabic v0_7 = 4193 := ⟨rfl, rfl⟩

/-- 14:9 (Pym 157, 8503). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Nun, .Ba, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Ain, .Alif, .Dal],
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Ra, .Dal, .Waw, .Alif],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Fa, .Ra, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta, .Mim],
    [.Ba, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Ra, .Ya, .Ba]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 157 ∧ verseTotal .Arabic v0_8 = 8503 := ⟨rfl, rfl⟩

/-- 14:10 (Pym 143, 11013). -/
def v0_9 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Alif, .Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Kaf],
    [.Fa, .Alif, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Dal, .Ain, .Waw, .Kaf, .Mim],
    [.Lam, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Waw, .Kha, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Nun, .Alif],
    [.Ta, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Sad, .Dal, .Waw, .Nun, .Alif],
    [.Ain, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ain, .Ba, .Dal],
    [.Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Fa, .Alif, .Ta, .Waw, .Nun, .Alif],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 143 ∧ verseTotal .Arabic v0_9 = 11013 := ⟨rfl, rfl⟩

/-- 14:11 (Pym 112, 5975). -/
def v0_10 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Lam, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Mim, .Nun],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 112 ∧ verseTotal .Arabic v0_10 = 5975 := ⟨rfl, rfl⟩

/-- 14:12 (Pym 78, 4284). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Nun, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Ha, .Dal, .Alif, .Nun, .Alif],
    [.Seen, .Ba, .Lam, .Nun, .Alif],
    [.Waw, .Lam, .Nun, .Sad, .Ba, .Ra, .Nun],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Dhal, .Ya, .Ta, .Mim, .Waw, .Nun, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 78 ∧ verseTotal .Arabic v0_11 = 4284 := ⟨rfl, rfl⟩

/-- 14:13 (Pym 78, 6598). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Ra, .Seen, .Lam, .Ha, .Mim],
    [.Lam, .Nun, .Kha, .Ra, .Jim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ra, .Dad, .Nun, .Alif],
    [.Alif, .Waw],
    [.Lam, .Ta, .Ain, .Waw, .Dal, .Nun],
    [.Fa, .Ya],
    [.Mim, .Lam, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Nun, .Ha, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 78 ∧ verseTotal .Arabic v0_12 = 6598 := ⟨rfl, rfl⟩

/-- 14:14 (Pym 43, 4088). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun, .Seen, .Kaf, .Nun, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Kha, .Alif, .Fa],
    [.Mim, .Qaf, .Alif, .Mim, .Ya],
    [.Waw, .Kha, .Alif, .Fa],
    [.Waw, .Ain, .Ya, .Dal]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 43 ∧ verseTotal .Arabic v0_13 = 4088 := ⟨rfl, rfl⟩

/-- 14:15 (Pym 23, 1961). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Fa, .Ta, .Hha, .Waw, .Alif],
    [.Waw, .Kha, .Alif, .Ba],
    [.Kaf, .Lam],
    [.Jim, .Ba, .Alif, .Ra],
    [.Ain, .Nun, .Ya, .Dal]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 23 ∧ verseTotal .Arabic v0_14 = 1961 := ⟨rfl, rfl⟩

/-- 14:16 (Pym 25, 836). -/
def v0_15 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Waw, .Ra, .Alif, .Ya, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ya, .Seen, .Qaf, .Ya],
    [.Mim, .Nun],
    [.Mim, .Alif, .Alif],
    [.Sad, .Dal, .Ya, .Dal]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 25 ∧ verseTotal .Arabic v0_15 = 836 := ⟨rfl, rfl⟩

/-- 14:17 (Pym 62, 6546). -/
def v0_16 : VerseOf .Arabic := [
    [.Ya, .Ta, .Jim, .Ra, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kaf, .Alif, .Dal],
    [.Ya, .Seen, .Ya, .Ghain, .Ha],
    [.Waw, .Ya, .Alif, .Ta, .Ya, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Ba, .Mim, .Ya, .Ta],
    [.Waw, .Mim, .Nun],
    [.Waw, .Ra, .Alif, .Ya, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ghain, .Lam, .Ya, .Zah]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 62 ∧ verseTotal .Arabic v0_16 = 6546 := ⟨rfl, rfl⟩

/-- 14:18 (Pym 90, 6879). -/
def v0_17 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Kaf, .Ra, .Mim, .Alif, .Dal],
    [.Alif, .Shin, .Ta, .Dal, .Ta],
    [.Ba, .Ha],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ain, .Alif, .Sad, .Fa],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Dal, .Ra, .Waw, .Nun],
    [.Mim, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam],
    [.Alif, .Lam, .Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 90 ∧ verseTotal .Arabic v0_17 = 6879 := ⟨rfl, rfl⟩

/-- 14:19 (Pym 56, 5545). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Dhal, .Ha, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Alif, .Ta],
    [.Ba, .Kha, .Lam, .Qaf],
    [.Jim, .Dal, .Ya, .Dal]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 56 ∧ verseTotal .Arabic v0_18 = 5545 := ⟨rfl, rfl⟩

/-- 14:20 (Pym 18, 1069). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 18 ∧ verseTotal .Arabic v0_19 = 1069 := ⟨rfl, rfl⟩

/-- 14:21 (Pym 138, 8570). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Ba, .Ra, .Zay, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dad, .Ain, .Fa, .Alif, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ta, .Ba, .Ain, .Alif],
    [.Fa, .Ha, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Ghain, .Nun, .Waw, .Nun],
    [.Ain, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw],
    [.Ha, .Dal, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Dal, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Jim, .Zay, .Ain, .Nun, .Alif],
    [.Alif, .Mim],
    [.Sad, .Ba, .Ra, .Nun, .Alif],
    [.Mim, .Alif],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Mim, .Hha, .Ya, .Sad]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 138 ∧ verseTotal .Arabic v0_20 = 8570 := ⟨rfl, rfl⟩

/-- 14:22 (Pym 187, 13924). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Mim, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Dal, .Kaf, .Mim],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Waw, .Ain, .Dal, .Ta, .Kaf, .Mim],
    [.Fa, .Alif, .Kha, .Lam, .Fa, .Ta, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Dal, .Ain, .Waw, .Ta, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Ba, .Ta, .Mim],
    [.Lam, .Ya],
    [.Fa, .Lam, .Alif],
    [.Ta, .Lam, .Waw, .Mim, .Waw, .Nun, .Ya],
    [.Waw, .Lam, .Waw, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Mim, .Sad, .Ra, .Kha, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Mim, .Sad, .Ra, .Kha, .Ya],
    [.Alif, .Nun, .Ya],
    [.Kaf, .Fa, .Ra, .Ta],
    [.Ba, .Mim, .Alif],
    [.Alif, .Shin, .Ra, .Kaf, .Ta, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 187 ∧ verseTotal .Arabic v0_21 = 13924 := ⟨rfl, rfl⟩

/-- 14:23 (Pym 83, 7384). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ta, .Hha, .Ya, .Ta, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Lam, .Alif, .Mim]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 83 ∧ verseTotal .Arabic v0_22 = 7384 := ⟨rfl, rfl⟩

/-- 14:24 (Pym 59, 4710). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Tta, .Ya, .Ba, .Ha],
    [.Kaf, .Shin, .Jim, .Ra, .Ha],
    [.Tta, .Ya, .Ba, .Ha],
    [.Alif, .Sad, .Lam, .Ha, .Alif],
    [.Tha, .Alif, .Ba, .Ta],
    [.Waw, .Fa, .Ra, .Ain, .Ha, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 59 ∧ verseTotal .Arabic v0_23 = 4710 := ⟨rfl, rfl⟩

/-- 14:25 (Pym 55, 5371). -/
def v0_24 : VerseOf .Arabic := [
    [.Ta, .Waw, .Ta, .Ya],
    [.Alif, .Kaf, .Lam, .Ha, .Alif],
    [.Kaf, .Lam],
    [.Hha, .Ya, .Nun],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Ra, .Ba, .Ha, .Alif],
    [.Waw, .Ya, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 55 ∧ verseTotal .Arabic v0_24 = 5371 := ⟨rfl, rfl⟩

/-- 14:26 (Pym 49, 6713). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Mim, .Tha, .Lam],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Kha, .Ba, .Ya, .Tha, .Ha],
    [.Kaf, .Shin, .Jim, .Ra, .Ha],
    [.Kha, .Ba, .Ya, .Tha, .Ha],
    [.Alif, .Jim, .Ta, .Tha, .Ta],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Alif],
    [.Lam, .Ha, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Alif, .Ra]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 49 ∧ verseTotal .Arabic v0_25 = 6713 := ⟨rfl, rfl⟩

/-- 14:27 (Pym 84, 6733). -/
def v0_26 : VerseOf .Arabic := [
    [.Ya, .Tha, .Ba, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Tha, .Alif, .Ba, .Ta],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Ya, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Waw, .Ya, .Fa, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 84 ∧ verseTotal .Arabic v0_26 = 6733 := ⟨rfl, rfl⟩

/-- 14:28 (Pym 50, 3161). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ba, .Dal, .Lam, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Fa, .Ra, .Alif],
    [.Waw, .Alif, .Hha, .Lam, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Ba, .Waw, .Alif, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 50 ∧ verseTotal .Arabic v0_27 = 3161 := ⟨rfl, rfl⟩

/-- 14:29 (Pym 21, 900). -/
def v0_28 : VerseOf .Arabic := [
    [.Jim, .Ha, .Nun, .Mim],
    [.Ya, .Sad, .Lam, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Ra]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 21 ∧ verseTotal .Arabic v0_28 = 900 := ⟨rfl, rfl⟩

/-- 14:30 (Pym 53, 3247). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Nun, .Dal, .Alif, .Dal, .Alif],
    [.Lam, .Ya, .Dad, .Lam, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Mim, .Sad, .Ya, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 53 ∧ verseTotal .Arabic v0_29 = 3247 := ⟨rfl, rfl⟩

/-- 14:31 (Pym 86, 4286). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Ain, .Ba, .Alif, .Dal, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ya, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Ya, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Seen, .Ra, .Alif],
    [.Waw, .Ain, .Lam, .Alif, .Nun, .Ya, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ba, .Ya, .Ain],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Alif],
    [.Kha, .Lam, .Alif, .Lam]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 86 ∧ verseTotal .Arabic v0_30 = 4286 := ⟨rfl, rfl⟩

/-- 14:32 (Pym 107, 9607). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Lam, .Ta, .Jim, .Ra, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Waw, .Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 107 ∧ verseTotal .Arabic v0_31 = 9607 := ⟨rfl, rfl⟩

/-- 14:33 (Pym 43, 3191). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Dal, .Alif, .Ya, .Ba, .Ya, .Nun],
    [.Waw, .Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 43 ∧ verseTotal .Arabic v0_32 = 3191 := ⟨rfl, rfl⟩

/-- 14:34 (Pym 61, 4447). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Alif],
    [.Seen, .Alif, .Lam, .Ta, .Mim, .Waw, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Dal, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ta, .Hha, .Sad, .Waw, .Ha, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Lam, .Zah, .Lam, .Waw, .Mim],
    [.Kaf, .Fa, .Alif, .Ra]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 61 ∧ verseTotal .Arabic v0_33 = 4447 := ⟨rfl, rfl⟩

/-- 14:35 (Pym 55, 2848). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ra, .Ba],
    [.Alif, .Jim, .Ain, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Dal],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Jim, .Nun, .Ba, .Nun, .Ya],
    [.Waw, .Ba, .Nun, .Ya],
    [.Alif, .Nun],
    [.Nun, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Alif, .Sad, .Nun, .Alif, .Mim]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 55 ∧ verseTotal .Arabic v0_34 = 2848 := ⟨rfl, rfl⟩

/-- 14:36 (Pym 58, 5132). -/
def v0_35 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Nun, .Ha, .Nun],
    [.Alif, .Dad, .Lam, .Lam, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Mim, .Nun],
    [.Ta, .Ba, .Ain, .Nun, .Ya],
    [.Fa, .Alif, .Nun, .Ha],
    [.Mim, .Nun, .Ya],
    [.Waw, .Mim, .Nun],
    [.Ain, .Sad, .Alif, .Nun, .Ya],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 58 ∧ verseTotal .Arabic v0_35 = 5132 := ⟨rfl, rfl⟩

/-- 14:37 (Pym 114, 9352). -/
def v0_36 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Ya],
    [.Alif, .Seen, .Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ta, .Ya],
    [.Ba, .Waw, .Alif, .Dal],
    [.Ghain, .Ya, .Ra],
    [.Dhal, .Ya],
    [.Zay, .Ra, .Ain],
    [.Ain, .Nun, .Dal],
    [.Ba, .Ya, .Ta, .Kaf],
    [.Alif, .Lam, .Mim, .Hha, .Ra, .Mim],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Ya, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Fa, .Alif, .Jim, .Ain, .Lam],
    [.Alif, .Fa, .Ya, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ta, .Ha, .Waw, .Ya],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 114 ∧ verseTotal .Arabic v0_36 = 9352 := ⟨rfl, rfl⟩

/-- 14:38 (Pym 61, 4598). -/
def v0_37 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Ta, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Nun, .Kha, .Fa, .Ya],
    [.Waw, .Mim, .Alif],
    [.Nun, .Ain, .Lam, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ya, .Kha, .Fa, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 61 ∧ verseTotal .Arabic v0_37 = 4598 := ⟨rfl, rfl⟩

/-- 14:39 (Pym 54, 2273). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Waw, .Ha, .Ba],
    [.Lam, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ra],
    [.Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Dal, .Ain, .Alif, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 54 ∧ verseTotal .Arabic v0_38 = 2273 := ⟨rfl, rfl⟩

/-- 14:40 (Pym 39, 2996). -/
def v0_39 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Mim, .Qaf, .Ya, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ta, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Ta, .Qaf, .Ba, .Lam],
    [.Dal, .Ain, .Alif, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 39 ∧ verseTotal .Arabic v0_39 = 2996 := ⟨rfl, rfl⟩

/-- 14:41 (Pym 39, 2237). -/
def v0_40 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Waw, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya],
    [.Waw, .Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ya, .Waw, .Mim],
    [.Ya, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 39 ∧ verseTotal .Arabic v0_40 = 2237 := ⟨rfl, rfl⟩

/-- 14:42 (Pym 60, 5903). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Alif, .Fa, .Lam, .Alif],
    [.Ain, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Waw, .Kha, .Ra, .Ha, .Mim],
    [.Lam, .Ya, .Waw, .Mim],
    [.Ta, .Shin, .Kha, .Sad],
    [.Fa, .Ya, .Ha],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 60 ∧ verseTotal .Arabic v0_41 = 5903 := ⟨rfl, rfl⟩

/-- 14:43 (Pym 45, 2390). -/
def v0_42 : VerseOf .Arabic := [
    [.Mim, .Ha, .Tta, .Ain, .Ya, .Nun],
    [.Mim, .Qaf, .Nun, .Ain, .Ya],
    [.Ra, .Alif, .Waw, .Seen, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ra, .Ta, .Dal],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Tta, .Ra, .Fa, .Ha, .Mim],
    [.Waw, .Alif, .Fa, .Ya, .Dal, .Ta, .Ha, .Mim],
    [.Ha, .Waw, .Alif, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 45 ∧ verseTotal .Arabic v0_42 = 2390 := ⟨rfl, rfl⟩

/-- 14:44 (Pym 109, 9003). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ya, .Waw, .Mim],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Kha, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Qaf, .Ra, .Ya, .Ba],
    [.Nun, .Jim, .Ba],
    [.Dal, .Ain, .Waw, .Ta, .Kaf],
    [.Waw, .Nun, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Alif, .Qaf, .Seen, .Mim, .Ta, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Zay, .Waw, .Alif, .Lam]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 109 ∧ verseTotal .Arabic v0_43 = 9003 := ⟨rfl, rfl⟩

/-- 14:45 (Pym 64, 5539). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Seen, .Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya],
    [.Mim, .Seen, .Alif, .Kaf, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Ta, .Ba, .Ya, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Kaf, .Ya, .Fa],
    [.Fa, .Ain, .Lam, .Nun, .Alif],
    [.Ba, .Ha, .Mim],
    [.Waw, .Dad, .Ra, .Ba, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 64 ∧ verseTotal .Arabic v0_44 = 5539 := ⟨rfl, rfl⟩

/-- 14:46 (Pym 51, 2251). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal],
    [.Mim, .Kaf, .Ra, .Waw, .Alif],
    [.Mim, .Kaf, .Ra, .Ha, .Mim],
    [.Waw, .Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kaf, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Kaf, .Ra, .Ha, .Mim],
    [.Lam, .Ta, .Zay, .Waw, .Lam],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 51 ∧ verseTotal .Arabic v0_45 = 2251 := ⟨rfl, rfl⟩

/-- 14:47 (Pym 42, 3336). -/
def v0_46 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Fa],
    [.Waw, .Ain, .Dal, .Ha],
    [.Ra, .Seen, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Dhal, .Waw],
    [.Alif, .Nun, .Ta, .Qaf, .Alif, .Mim]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 42 ∧ verseTotal .Arabic v0_46 = 3336 := ⟨rfl, rfl⟩

/-- 14:48 (Pym 50, 4985). -/
def v0_47 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Ba, .Dal, .Lam],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Ba, .Ra, .Zay, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Waw, .Alif, .Hha, .Dal],
    [.Alif, .Lam, .Qaf, .Ha, .Alif, .Ra]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 50 ∧ verseTotal .Arabic v0_47 = 4985 := ⟨rfl, rfl⟩

/-- 14:49 (Pym 32, 2503). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Mim, .Qaf, .Ra, .Nun, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Sad, .Fa, .Alif, .Dal]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 32 ∧ verseTotal .Arabic v0_48 = 2503 := ⟨rfl, rfl⟩

/-- 14:50 (Pym 31, 2861). -/
def v0_49 : VerseOf .Arabic := [
    [.Seen, .Ra, .Alif, .Ba, .Ya, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Tta, .Ra, .Alif, .Nun],
    [.Waw, .Ta, .Ghain, .Shin, .Ya],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 31 ∧ verseTotal .Arabic v0_49 = 2861 := ⟨rfl, rfl⟩

/-- 14:51 (Pym 36, 1448). -/
def v0_50 : VerseOf .Arabic := [
    [.Lam, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 36 ∧ verseTotal .Arabic v0_50 = 1448 := ⟨rfl, rfl⟩

/-- 14:52 (Pym 60, 4347). -/
def v0_51 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ba, .Lam, .Alif, .Ghain],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Ya, .Nun, .Dhal, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Waw, .Lam, .Ya, .Dhal, .Kaf, .Ra],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 60 ∧ verseTotal .Arabic v0_51 = 4347 := ⟨rfl, rfl⟩
