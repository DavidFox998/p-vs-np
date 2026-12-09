/-!
# The Tapestry — Quran 013, part 1 of 1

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


/-- 13:1 (Pym 79, 4882). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim, .Ra],
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 79 ∧ verseTotal .Arabic v0_0 = 4882 := ⟨rfl, rfl⟩

/-- 13:2 (Pym 115, 9912). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ra, .Fa, .Ain],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Mim, .Dal],
    [.Ta, .Ra, .Waw, .Nun, .Ha, .Alif],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Waw, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Waw, .Seen, .Kha, .Ra],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Kaf, .Lam],
    [.Ya, .Jim, .Ra, .Ya],
    [.Lam, .Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Ya, .Dal, .Ba, .Ra],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Ya, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ba, .Lam, .Qaf, .Alif, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ta, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 115 ∧ verseTotal .Arabic v0_1 = 9912 := ⟨rfl, rfl⟩

/-- 13:3 (Pym 101, 8767). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Mim, .Dal],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Jim, .Ain, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Waw, .Alif, .Nun, .Ha, .Alif, .Ra, .Alif],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Jim, .Ain, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Zay, .Waw, .Jim, .Ya, .Nun],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Ya, .Ghain, .Shin, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 101 ∧ verseTotal .Arabic v0_2 = 8767 := ⟨rfl, rfl⟩

/-- 13:4 (Pym 111, 10637). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Tta, .Ain],
    [.Mim, .Ta, .Jim, .Alif, .Waw, .Ra, .Alif, .Ta],
    [.Waw, .Jim, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Ain, .Nun, .Alif, .Ba],
    [.Waw, .Zay, .Ra, .Ain],
    [.Waw, .Nun, .Kha, .Ya, .Lam],
    [.Sad, .Nun, .Waw, .Alif, .Nun],
    [.Waw, .Ghain, .Ya, .Ra],
    [.Sad, .Nun, .Waw, .Alif, .Nun],
    [.Ya, .Seen, .Qaf, .Ya],
    [.Ba, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Hha, .Dal],
    [.Waw, .Nun, .Fa, .Dad, .Lam],
    [.Ba, .Ain, .Dad, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kaf, .Lam],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 111 ∧ verseTotal .Arabic v0_3 = 10637 := ⟨rfl, rfl⟩

/-- 13:5 (Pym 112, 7396). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Jim, .Ba],
    [.Fa, .Ain, .Jim, .Ba],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Alif, .Alif, .Dhal, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ta, .Ra, .Alif, .Ba, .Alif],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Fa, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Jim, .Dal, .Ya, .Dal],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Alif, .Ghain, .Lam, .Alif, .Lam],
    [.Fa, .Ya],
    [.Alif, .Ain, .Nun, .Alif, .Qaf, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 112 ∧ verseTotal .Arabic v0_4 = 7396 := ⟨rfl, rfl⟩

/-- 13:6 (Pym 90, 7935). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun, .Kaf],
    [.Ba, .Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Tha, .Lam, .Alif, .Ta],
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Dhal, .Waw],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Ya],
    [.Zah, .Lam, .Mim, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 90 ∧ verseTotal .Arabic v0_5 = 7935 := ⟨rfl, rfl⟩

/-- 13:7 (Pym 56, 3608). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Nun, .Dhal, .Ra],
    [.Waw, .Lam, .Kaf, .Lam],
    [.Qaf, .Waw, .Mim],
    [.Ha, .Alif, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 56 ∧ verseTotal .Arabic v0_6 = 3608 := ⟨rfl, rfl⟩

/-- 13:8 (Pym 58, 5190). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Hha, .Mim, .Lam],
    [.Kaf, .Lam],
    [.Alif, .Nun, .Tha, .Ya],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ghain, .Ya, .Dad],
    [.Alif, .Lam, .Alif, .Ra, .Hha, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Zay, .Dal, .Alif, .Dal],
    [.Waw, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Nun, .Dal, .Ha],
    [.Ba, .Mim, .Qaf, .Dal, .Alif, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 58 ∧ verseTotal .Arabic v0_7 = 5190 := ⟨rfl, rfl⟩

/-- 13:9 (Pym 30, 2371). -/
def v0_8 : VerseOf .Arabic := [
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra],
    [.Alif, .Lam, .Mim, .Ta, .Ain, .Alif, .Lam]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 30 ∧ verseTotal .Arabic v0_8 = 2371 := ⟨rfl, rfl⟩

/-- 13:10 (Pym 54, 2995). -/
def v0_9 : VerseOf .Arabic := [
    [.Seen, .Waw, .Alif, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ra],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Mim, .Nun],
    [.Jim, .Ha, .Ra],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ha, .Waw],
    [.Mim, .Seen, .Ta, .Kha, .Fa],
    [.Ba, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Seen, .Alif, .Ra, .Ba],
    [.Ba, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 54 ∧ verseTotal .Arabic v0_9 = 2995 := ⟨rfl, rfl⟩

/-- 13:11 (Pym 121, 8567). -/
def v0_10 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Ain, .Qaf, .Ba, .Alif, .Ta],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha],
    [.Ya, .Hha, .Fa, .Zah, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Ya, .Ra],
    [.Mim, .Alif],
    [.Ba, .Qaf, .Waw, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ghain, .Ya, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ba, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Ra, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Qaf, .Waw, .Mim],
    [.Seen, .Waw, .Alif, .Alif],
    [.Fa, .Lam, .Alif],
    [.Mim, .Ra, .Dal],
    [.Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Waw, .Alif, .Lam]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 121 ∧ verseTotal .Arabic v0_10 = 8567 := ⟨rfl, rfl⟩

/-- 13:12 (Pym 42, 3318). -/
def v0_11 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ba, .Ra, .Qaf],
    [.Kha, .Waw, .Fa, .Alif],
    [.Waw, .Tta, .Mim, .Ain, .Alif],
    [.Waw, .Ya, .Nun, .Shin, .Ya],
    [.Alif, .Lam, .Seen, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Tha, .Qaf, .Alif, .Lam]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 42 ∧ verseTotal .Arabic v0_11 = 3318 := ⟨rfl, rfl⟩

/-- 13:13 (Pym 86, 3740). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ba, .Hha],
    [.Alif, .Lam, .Ra, .Ain, .Dal],
    [.Ba, .Hha, .Mim, .Dal, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Mim, .Nun],
    [.Kha, .Ya, .Fa, .Ta, .Ha],
    [.Waw, .Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Sad, .Waw, .Alif, .Ain, .Qaf],
    [.Fa, .Ya, .Sad, .Ya, .Ba],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Mim, .Hha, .Alif, .Lam]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 86 ∧ verseTotal .Arabic v0_12 = 3740 := ⟨rfl, rfl⟩

/-- 13:14 (Pym 107, 6418). -/
def v0_13 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Dal, .Ain, .Waw, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Ba, .Shin, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Ba, .Alif, .Seen, .Tta],
    [.Kaf, .Fa, .Ya, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Lam, .Ya, .Ba, .Lam, .Ghain],
    [.Fa, .Alif, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Ba, .Ba, .Alif, .Lam, .Ghain, .Ha],
    [.Waw, .Mim, .Alif],
    [.Dal, .Ain, .Alif, .Alif],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 107 ∧ verseTotal .Arabic v0_13 = 6418 := ⟨rfl, rfl⟩

/-- 13:15 (Pym 55, 4437). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Jim, .Dal],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Tta, .Waw, .Ain, .Alif],
    [.Waw, .Kaf, .Ra, .Ha, .Alif],
    [.Waw, .Zah, .Lam, .Alif, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ghain, .Dal, .Waw],
    [.Waw, .Alif, .Lam, .Alif, .Sad, .Alif, .Lam]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 55 ∧ verseTotal .Arabic v0_14 = 4437 := ⟨rfl, rfl⟩

/-- 13:16 (Pym 188, 15858). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Fa, .Alif, .Ta, .Kha, .Dhal, .Ta, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Nun, .Fa, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Dad, .Ra, .Alif],
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Ba, .Sad, .Ya, .Ra],
    [.Alif, .Mim],
    [.Ha, .Lam],
    [.Ta, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Nun, .Waw, .Ra],
    [.Alif, .Mim],
    [.Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Kha, .Lam, .Qaf, .Waw, .Alif],
    [.Kaf, .Kha, .Lam, .Qaf, .Ha],
    [.Fa, .Ta, .Shin, .Alif, .Ba, .Ha],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Alif, .Lam, .Qaf],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Waw, .Alif, .Hha, .Dal],
    [.Alif, .Lam, .Qaf, .Ha, .Alif, .Ra]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 188 ∧ verseTotal .Arabic v0_15 = 15858 := ⟨rfl, rfl⟩

/-- 13:17 (Pym 182, 13272). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Seen, .Alif, .Lam, .Ta],
    [.Alif, .Waw, .Dal, .Ya, .Ha],
    [.Ba, .Qaf, .Dal, .Ra, .Ha, .Alif],
    [.Fa, .Alif, .Hha, .Ta, .Mim, .Lam],
    [.Alif, .Lam, .Seen, .Ya, .Lam],
    [.Zay, .Ba, .Dal, .Alif],
    [.Ra, .Alif, .Ba, .Ya, .Alif],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ya, .Waw, .Qaf, .Dal, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Hha, .Lam, .Ya, .Ha],
    [.Alif, .Waw],
    [.Mim, .Ta, .Alif, .Ain],
    [.Zay, .Ba, .Dal],
    [.Mim, .Tha, .Lam, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Zay, .Ba, .Dal],
    [.Fa, .Ya, .Dhal, .Ha, .Ba],
    [.Jim, .Fa, .Alif, .Alif],
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Alif],
    [.Ya, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ya, .Mim, .Kaf, .Tha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 182 ∧ verseTotal .Arabic v0_16 = 13272 := ⟨rfl, rfl⟩

/-- 13:18 (Pym 118, 6465). -/
def v0_17 : VerseOf .Arabic := [
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Jim, .Alif, .Ba, .Waw, .Alif],
    [.Lam, .Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Ha],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Mim, .Tha, .Lam, .Ha],
    [.Mim, .Ain, .Ha],
    [.Lam, .Alif, .Fa, .Ta, .Dal, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Ha, .Alif, .Dal]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 118 ∧ verseTotal .Arabic v0_17 = 6465 := ⟨rfl, rfl⟩

/-- 13:19 (Pym 58, 2787). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Kaf, .Mim, .Nun],
    [.Ha, .Waw],
    [.Alif, .Ain, .Mim, .Ya],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 58 ∧ verseTotal .Arabic v0_18 = 2787 := ⟨rfl, rfl⟩

/-- 13:20 (Pym 34, 2825). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Fa, .Waw, .Nun],
    [.Ba, .Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Qaf, .Dad, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Ya, .Tha, .Alif, .Qaf]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 34 ∧ verseTotal .Arabic v0_19 = 2825 := ⟨rfl, rfl⟩

/-- 13:21 (Pym 54, 3666). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Sad, .Lam, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Ya, .Waw, .Sad, .Lam],
    [.Waw, .Ya, .Kha, .Shin, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 54 ∧ verseTotal .Arabic v0_20 = 3666 := ⟨rfl, rfl⟩

/-- 13:22 (Pym 101, 5344). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Waw, .Jim, .Ha],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Seen, .Ra, .Alif],
    [.Waw, .Ain, .Lam, .Alif, .Nun, .Ya, .Ha],
    [.Waw, .Ya, .Dal, .Ra, .Alif, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Qaf, .Ba, .Ya],
    [.Alif, .Lam, .Dal, .Alif, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 101 ∧ verseTotal .Arabic v0_21 = 5344 := ⟨rfl, rfl⟩

/-- 13:23 (Pym 72, 4231). -/
def v0_22 : VerseOf .Arabic := [
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Sad, .Lam, .Hha],
    [.Mim, .Nun],
    [.Alif, .Ba, .Alif, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Waw, .Dhal, .Ra, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Ba, .Alif, .Ba]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 72 ∧ verseTotal .Arabic v0_22 = 4231 := ⟨rfl, rfl⟩

/-- 13:24 (Pym 30, 1734). -/
def v0_23 : VerseOf .Arabic := [
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Ta, .Mim],
    [.Fa, .Nun, .Ain, .Mim],
    [.Ain, .Qaf, .Ba, .Ya],
    [.Alif, .Lam, .Dal, .Alif, .Ra]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 30 ∧ verseTotal .Arabic v0_23 = 1734 := ⟨rfl, rfl⟩

/-- 13:25 (Pym 94, 5623). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Qaf, .Dad, .Waw, .Nun],
    [.Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Ha],
    [.Waw, .Ya, .Qaf, .Tta, .Ain, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Ya, .Waw, .Sad, .Lam],
    [.Waw, .Ya, .Fa, .Seen, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ain, .Nun, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Dal, .Alif, .Ra]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 94 ∧ verseTotal .Arabic v0_24 = 5623 := ⟨rfl, rfl⟩

/-- 13:26 (Pym 74, 3359). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Waw, .Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ta, .Alif, .Ain]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 74 ∧ verseTotal .Arabic v0_25 = 3359 := ⟨rfl, rfl⟩

/-- 13:27 (Pym 67, 3547). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dad, .Lam],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Nun, .Alif, .Ba]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 67 ∧ verseTotal .Arabic v0_26 = 3547 := ⟨rfl, rfl⟩

/-- 13:28 (Pym 52, 4273). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ta, .Tta, .Mim, .Ya, .Nun],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Ba, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Tta, .Mim, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Lam, .Waw, .Ba]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 52 ∧ verseTotal .Arabic v0_27 = 4273 := ⟨rfl, rfl⟩

/-- 13:29 (Pym 38, 1872). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Tta, .Waw, .Ba, .Ya],
    [.Lam, .Ha, .Mim],
    [.Waw, .Hha, .Seen, .Nun],
    [.Mim, .Alif, .Ba]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 38 ∧ verseTotal .Arabic v0_28 = 1872 := ⟨rfl, rfl⟩

/-- 13:30 (Pym 106, 7287). -/
def v0_29 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Mim, .Ha],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Alif],
    [.Alif, .Mim, .Mim],
    [.Lam, .Ta, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Ha, .Mim],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Ra, .Ba, .Ya],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Ta],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Mim, .Ta, .Alif, .Ba]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 106 ∧ verseTotal .Arabic v0_29 = 7287 := ⟨rfl, rfl⟩

/-- 13:31 (Pym 193, 11272). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Seen, .Ya, .Ra, .Ta],
    [.Ba, .Ha],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Alif, .Waw],
    [.Qaf, .Tta, .Ain, .Ta],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Waw],
    [.Kaf, .Lam, .Mim],
    [.Ba, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Ba, .Lam],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Ya, .Alif, .Seen],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Lam, .Waw],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ta, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Sad, .Nun, .Ain, .Waw, .Alif],
    [.Qaf, .Alif, .Ra, .Ain, .Ha],
    [.Alif, .Waw],
    [.Ta, .Hha, .Lam],
    [.Qaf, .Ra, .Ya, .Ba, .Alif],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ra, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Alif, .Ta, .Ya],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Mim, .Ya, .Ain, .Alif, .Dal]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 193 ∧ verseTotal .Arabic v0_30 = 11272 := ⟨rfl, rfl⟩

/-- 13:32 (Pym 55, 5565). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Seen, .Ta, .Ha, .Zay, .Ya],
    [.Ba, .Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Alif, .Mim, .Lam, .Ya, .Ta],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Tha, .Mim],
    [.Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 55 ∧ verseTotal .Arabic v0_31 = 5565 := ⟨rfl, rfl⟩

/-- 13:33 (Pym 139, 8687). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Ha, .Waw],
    [.Qaf, .Alif, .Ya, .Mim],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Qaf, .Lam],
    [.Seen, .Mim, .Waw, .Ha, .Mim],
    [.Alif, .Mim],
    [.Ta, .Nun, .Ba, .Ya, .Waw, .Nun, .Ha],
    [.Ba, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Mim],
    [.Ba, .Zah, .Alif, .Ha, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ba, .Lam],
    [.Zay, .Ya, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Kaf, .Ra, .Ha, .Mim],
    [.Waw, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ha, .Alif, .Dal]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 139 ∧ verseTotal .Arabic v0_32 = 8687 := ⟨rfl, rfl⟩

/-- 13:34 (Pym 53, 3611). -/
def v0_33 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Shin, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Alif, .Qaf]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 53 ∧ verseTotal .Arabic v0_33 = 3611 := ⟨rfl, rfl⟩

/-- 13:35 (Pym 89, 7459). -/
def v0_34 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Waw, .Nun],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Kaf, .Lam, .Ha, .Alif],
    [.Dal, .Alif, .Ya, .Mim],
    [.Waw, .Zah, .Lam, .Ha, .Alif],
    [.Ta, .Lam, .Kaf],
    [.Ain, .Qaf, .Ba, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Ain, .Qaf, .Ba, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 89 ∧ verseTotal .Arabic v0_34 = 7459 := ⟨rfl, rfl⟩

/-- 13:36 (Pym 101, 5541). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Fa, .Ra, .Hha, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ya, .Nun, .Kaf, .Ra],
    [.Ba, .Ain, .Dad, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Alif, .Shin, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Dal, .Ain, .Waw],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Mim, .Alif, .Ba]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 101 ∧ verseTotal .Arabic v0_35 = 5541 := ⟨rfl, rfl⟩

/-- 13:37 (Pym 74, 3230). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Ta],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Ain, .Dal, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Waw, .Alif, .Qaf]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 74 ∧ verseTotal .Arabic v0_36 = 3230 := ⟨rfl, rfl⟩

/-- 13:38 (Pym 82, 4512). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ra, .Seen, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Waw, .Dhal, .Ra, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ba, .Alif, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Lam],
    [.Alif, .Jim, .Lam],
    [.Kaf, .Ta, .Alif, .Ba]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 82 ∧ verseTotal .Arabic v0_37 = 4512 := ⟨rfl, rfl⟩

/-- 13:39 (Pym 32, 2031). -/
def v0_38 : VerseOf .Arabic := [
    [.Ya, .Mim, .Hha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Tha, .Ba, .Ta],
    [.Waw, .Ain, .Nun, .Dal, .Ha],
    [.Alif, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 32 ∧ verseTotal .Arabic v0_38 = 2031 := ⟨rfl, rfl⟩

/-- 13:40 (Pym 58, 4468). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Alif],
    [.Nun, .Ra, .Ya, .Nun, .Kaf],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Waw],
    [.Nun, .Ta, .Waw, .Fa, .Ya, .Nun, .Kaf],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Waw, .Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 58 ∧ verseTotal .Arabic v0_39 = 4468 := ⟨rfl, rfl⟩

/-- 13:41 (Pym 68, 3477). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Nun, .Nun, .Qaf, .Sad, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Tta, .Ra, .Alif, .Fa, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Mim, .Ain, .Qaf, .Ba],
    [.Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Ha, .Waw],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 68 ∧ verseTotal .Arabic v0_40 = 3477 := ⟨rfl, rfl⟩

/-- 13:42 (Pym 71, 3987). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal],
    [.Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Kaf, .Ra],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Kaf, .Seen, .Ba],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Waw, .Seen, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Lam, .Mim, .Nun],
    [.Ain, .Qaf, .Ba, .Ya],
    [.Alif, .Lam, .Dal, .Alif, .Ra]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 71 ∧ verseTotal .Arabic v0_41 = 3987 := ⟨rfl, rfl⟩

/-- 13:43 (Pym 64, 3718). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Seen, .Ta],
    [.Mim, .Ra, .Seen, .Lam, .Alif],
    [.Qaf, .Lam],
    [.Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ain, .Nun, .Dal, .Ha],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 64 ∧ verseTotal .Arabic v0_42 = 3718 := ⟨rfl, rfl⟩
