/-!
# The Tapestry — Quran 033, part 1 of 1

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


/-- 33:1 (Pym 80, 3168). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Alif, .Ta, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ain],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 80 ∧ verseTotal .Arabic v0_0 = 3168 := ⟨rfl, rfl⟩

/-- 33:2 (Pym 43, 2567). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 43 ∧ verseTotal .Arabic v0_1 = 2567 := ⟨rfl, rfl⟩

/-- 33:3 (Pym 26, 889). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 26 ∧ verseTotal .Arabic v0_2 = 889 := ⟨rfl, rfl⟩

/-- 33:4 (Pym 127, 5552). -/
def v0_3 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ra, .Jim, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Lam, .Ba, .Ya, .Nun],
    [.Fa, .Ya],
    [.Jim, .Waw, .Fa, .Ha],
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Alif, .Ya, .Ya],
    [.Ta, .Zah, .Alif, .Ha, .Ra, .Waw, .Nun],
    [.Mim, .Nun, .Ha, .Nun],
    [.Alif, .Mim, .Ha, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam],
    [.Alif, .Dal, .Ain, .Ya, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Kaf, .Mim],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Qaf, .Waw, .Lam, .Kaf, .Mim],
    [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Waw],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 127 ∧ verseTotal .Arabic v0_3 = 5552 := ⟨rfl, rfl⟩

/-- 33:5 (Pym 126, 6995). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Lam, .Alif, .Ba, .Alif, .Ya, .Ha, .Mim],
    [.Ha, .Waw],
    [.Alif, .Qaf, .Seen, .Tta],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Ha, .Mim],
    [.Fa, .Alif, .Kha, .Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Mim, .Waw, .Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Jim, .Nun, .Alif, .Hha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Alif, .Kha, .Tta, .Alif, .Ta, .Mim],
    [.Ba, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Mim, .Alif],
    [.Ta, .Ain, .Mim, .Dal, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 126 ∧ verseTotal .Arabic v0_4 = 6995 := ⟨rfl, rfl⟩

/-- 33:6 (Pym 143, 7533). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Alif, .Waw, .Lam, .Ya],
    [.Ba, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim, .Ha],
    [.Alif, .Mim, .Ha, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Ra, .Hha, .Alif, .Mim],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya],
    [.Ba, .Ba, .Ain, .Dad],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Ha, .Alif, .Jim, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Ya, .Kaf, .Mim],
    [.Mim, .Ain, .Ra, .Waw, .Fa, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Seen, .Tta, .Waw, .Ra, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 143 ∧ verseTotal .Arabic v0_5 = 7533 := ⟨rfl, rfl⟩

/-- 33:7 (Pym 80, 8246). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Ha, .Mim],
    [.Waw, .Mim, .Nun, .Kaf],
    [.Waw, .Mim, .Nun],
    [.Nun, .Waw, .Hha],
    [.Waw, .Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Alif],
    [.Ghain, .Lam, .Ya, .Zah, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 80 ∧ verseTotal .Arabic v0_6 = 8246 := ⟨rfl, rfl⟩

/-- 33:8 (Pym 42, 2134). -/
def v0_7 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen, .Alif, .Lam],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun],
    [.Ain, .Nun],
    [.Sad, .Dal, .Qaf, .Ha, .Mim],
    [.Waw, .Alif, .Ain, .Dal],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 42 ∧ verseTotal .Arabic v0_7 = 2134 := ⟨rfl, rfl⟩

/-- 33:9 (Pym 98, 6108). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ta, .Kaf, .Mim],
    [.Jim, .Nun, .Waw, .Dal],
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Ya, .Hha, .Alif],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Alif],
    [.Lam, .Mim],
    [.Ta, .Ra, .Waw, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 98 ∧ verseTotal .Arabic v0_8 = 6108 := ⟨rfl, rfl⟩

/-- 33:10 (Pym 76, 8383). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Alif, .Seen, .Fa, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Dhal],
    [.Zay, .Alif, .Ghain, .Ta],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Ba, .Lam, .Ghain, .Ta],
    [.Alif, .Lam, .Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Hha, .Nun, .Alif, .Jim, .Ra],
    [.Waw, .Ta, .Zah, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Zah, .Nun, .Waw, .Nun, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 76 ∧ verseTotal .Arabic v0_9 = 8383 := ⟨rfl, rfl⟩

/-- 33:11 (Pym 36, 1254). -/
def v0_10 : VerseOf .Arabic := [
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Alif, .Ba, .Ta, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Zay, .Lam, .Zay, .Lam, .Waw, .Alif],
    [.Zay, .Lam, .Zay, .Alif, .Lam, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 36 ∧ verseTotal .Arabic v0_10 = 1254 := ⟨rfl, rfl⟩

/-- 33:12 (Pym 58, 5305). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Mim, .Alif],
    [.Waw, .Ain, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ghain, .Ra, .Waw, .Ra, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 58 ∧ verseTotal .Arabic v0_11 = 5305 := ⟨rfl, rfl⟩

/-- 33:13 (Pym 105, 6938). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Ya, .Tha, .Ra, .Ba],
    [.Lam, .Alif],
    [.Mim, .Qaf, .Alif, .Mim],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Ra, .Jim, .Ain, .Waw, .Alif],
    [.Waw, .Ya, .Seen, .Ta, .Alif, .Dhal, .Nun],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ba, .Ya, .Waw, .Ta, .Nun, .Alif],
    [.Ain, .Waw, .Ra, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ha, .Ya],
    [.Ba, .Ain, .Waw, .Ra, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ra, .Alif, .Ra, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 105 ∧ verseTotal .Arabic v0_12 = 6938 := ⟨rfl, rfl⟩

/-- 33:14 (Pym 60, 4601). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Dal, .Kha, .Lam, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Qaf, .Tta, .Alif, .Ra, .Ha, .Alif],
    [.Tha, .Mim],
    [.Seen, .Ya, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Fa, .Ta, .Nun, .Ha],
    [.Lam, .Alif, .Ta, .Waw, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ta, .Lam, .Ba, .Tha, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ya, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 60 ∧ verseTotal .Arabic v0_13 = 4601 := ⟨rfl, rfl⟩

/-- 33:15 (Pym 55, 1334). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Lam, .Alif],
    [.Ya, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Dal, .Ba, .Alif, .Ra],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Seen, .Ya, .Waw, .Lam, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 55 ∧ verseTotal .Arabic v0_14 = 1334 := ⟨rfl, rfl⟩

/-- 33:16 (Pym 57, 5006). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Nun],
    [.Ya, .Nun, .Fa, .Ain, .Kaf, .Mim],
    [.Alif, .Lam, .Fa, .Ra, .Alif, .Ra],
    [.Alif, .Nun],
    [.Fa, .Ra, .Ra, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Waw],
    [.Alif, .Lam, .Qaf, .Ta, .Lam],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Alif],
    [.Ta, .Mim, .Ta, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 57 ∧ verseTotal .Arabic v0_15 = 5006 := ⟨rfl, rfl⟩

/-- 33:17 (Pym 80, 3839). -/
def v0_16 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ain, .Sad, .Mim, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ra, .Alif, .Dal],
    [.Ba, .Kaf, .Mim],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Waw],
    [.Alif, .Ra, .Alif, .Dal],
    [.Ba, .Kaf, .Mim],
    [.Ra, .Hha, .Mim, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 80 ∧ verseTotal .Arabic v0_16 = 3839 := ⟨rfl, rfl⟩

/-- 33:18 (Pym 68, 2716). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Ain, .Waw, .Qaf, .Ya, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Qaf, .Alif, .Ya, .Lam, .Ya, .Nun],
    [.Lam, .Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Mim],
    [.Ha, .Lam, .Mim],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Ba, .Alif, .Seen],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 68 ∧ verseTotal .Arabic v0_17 = 2716 := ⟨rfl, rfl⟩

/-- 33:19 (Pym 155, 13249). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Shin, .Hha, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam, .Kha, .Waw, .Fa],
    [.Ra, .Alif, .Ya, .Ta, .Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Ta, .Dal, .Waw, .Ra],
    [.Alif, .Ain, .Ya, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ghain, .Shin, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Dhal, .Ha, .Ba],
    [.Alif, .Lam, .Kha, .Waw, .Fa],
    [.Seen, .Lam, .Qaf, .Waw, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Seen, .Nun, .Ha],
    [.Hha, .Dal, .Alif, .Dal],
    [.Alif, .Shin, .Hha, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Alif, .Hha, .Ba, .Tta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 155 ∧ verseTotal .Arabic v0_18 = 13249 := ⟨rfl, rfl⟩

/-- 33:20 (Pym 102, 3568). -/
def v0_19 : VerseOf .Arabic := [
    [.Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Lam, .Mim],
    [.Ya, .Dhal, .Ha, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Alif, .Ta],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Ya, .Waw, .Dal, .Waw, .Alif],
    [.Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Ba],
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 102 ∧ verseTotal .Arabic v0_19 = 3568 := ⟨rfl, rfl⟩

/-- 33:21 (Pym 65, 4066). -/
def v0_20 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Seen, .Waw, .Ha],
    [.Hha, .Seen, .Nun, .Ha],
    [.Lam, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Jim, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 65 ∧ verseTotal .Arabic v0_20 = 4066 := ⟨rfl, rfl⟩

/-- 33:22 (Pym 85, 3309). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Waw, .Ain, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Sad, .Dal, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Zay, .Alif, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Alif],
    [.Waw, .Ta, .Seen, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 85 ∧ verseTotal .Arabic v0_21 = 3309 := ⟨rfl, rfl⟩

/-- 33:23 (Pym 75, 4669). -/
def v0_22 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ra, .Jim, .Alif, .Lam],
    [.Sad, .Dal, .Qaf, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ain, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Dad, .Ya],
    [.Nun, .Hha, .Ba, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Nun, .Ta, .Zah, .Ra],
    [.Waw, .Mim, .Alif],
    [.Ba, .Dal, .Lam, .Waw, .Alif],
    [.Ta, .Ba, .Dal, .Ya, .Lam, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 75 ∧ verseTotal .Arabic v0_22 = 4669 := ⟨rfl, rfl⟩

/-- 33:24 (Pym 72, 4470). -/
def v0_23 : VerseOf .Arabic := [
    [.Lam, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun],
    [.Ba, .Sad, .Dal, .Qaf, .Ha, .Mim],
    [.Waw, .Ya, .Ain, .Dhal, .Ba],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Waw],
    [.Ya, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 72 ∧ verseTotal .Arabic v0_23 = 4470 := ⟨rfl, rfl⟩

/-- 33:25 (Pym 74, 5636). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Ra, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ghain, .Ya, .Zah, .Ha, .Mim],
    [.Lam, .Mim],
    [.Ya, .Nun, .Alif, .Lam, .Waw, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Waw, .Ya, .Alif],
    [.Ain, .Zay, .Ya, .Zay, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 74 ∧ verseTotal .Arabic v0_24 = 5636 := ⟨rfl, rfl⟩

/-- 33:26 (Pym 77, 6911). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Alif, .Ha, .Ra, .Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Sad, .Ya, .Alif, .Sad, .Ya, .Ha, .Mim],
    [.Waw, .Qaf, .Dhal, .Fa],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Ain, .Ba],
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Waw, .Ta, .Alif, .Seen, .Ra, .Waw, .Nun],
    [.Fa, .Ra, .Ya, .Qaf, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 77 ∧ verseTotal .Arabic v0_25 = 6911 := ⟨rfl, rfl⟩

/-- 33:27 (Pym 61, 4652). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Ra, .Tha, .Kaf, .Mim],
    [.Alif, .Ra, .Dad, .Ha, .Mim],
    [.Waw, .Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Ra, .Dad, .Alif],
    [.Lam, .Mim],
    [.Ta, .Tta, .Ya, .Waw, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 61 ∧ verseTotal .Arabic v0_26 = 4652 := ⟨rfl, rfl⟩

/-- 33:28 (Pym 79, 4095). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Qaf, .Lam],
    [.Lam, .Alif, .Zay, .Waw, .Alif, .Jim, .Kaf],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Nun],
    [.Ta, .Ra, .Dal, .Nun],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Zay, .Ya, .Nun, .Ta, .Ha, .Alif],
    [.Fa, .Ta, .Ain, .Alif, .Lam, .Ya, .Nun],
    [.Alif, .Mim, .Ta, .Ain, .Kaf, .Nun],
    [.Waw, .Alif, .Seen, .Ra, .Hha, .Kaf, .Nun],
    [.Seen, .Ra, .Alif, .Hha, .Alif],
    [.Jim, .Mim, .Ya, .Lam, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 79 ∧ verseTotal .Arabic v0_27 = 4095 := ⟨rfl, rfl⟩

/-- 33:29 (Pym 64, 4960). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Nun],
    [.Ta, .Ra, .Dal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Dal],
    [.Lam, .Lam, .Mim, .Hha, .Seen, .Nun, .Alif, .Ta],
    [.Mim, .Nun, .Kaf, .Nun],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 64 ∧ verseTotal .Arabic v0_28 = 4960 := ⟨rfl, rfl⟩

/-- 33:30 (Pym 69, 5475). -/
def v0_29 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Mim, .Nun],
    [.Ya, .Alif, .Ta],
    [.Mim, .Nun, .Kaf, .Nun],
    [.Ba, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Mim, .Ba, .Ya, .Nun, .Ha],
    [.Ya, .Dad, .Alif, .Ain, .Fa],
    [.Lam, .Ha, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Dad, .Ain, .Fa, .Ya, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 69 ∧ verseTotal .Arabic v0_29 = 5475 := ⟨rfl, rfl⟩

/-- 33:31 (Pym 64, 4383). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Qaf, .Nun, .Ta],
    [.Mim, .Nun, .Kaf, .Nun],
    [.Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ta, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Nun, .Waw, .Ta, .Ha, .Alif],
    [.Alif, .Jim, .Ra, .Ha, .Alif],
    [.Mim, .Ra, .Ta, .Ya, .Nun],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Ha, .Alif],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Kaf, .Ra, .Ya, .Mim, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 64 ∧ verseTotal .Arabic v0_30 = 4383 := ⟨rfl, rfl⟩

/-- 33:32 (Pym 81, 7171). -/
def v0_31 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Lam, .Seen, .Ta, .Nun],
    [.Kaf, .Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ta, .Qaf, .Ya, .Ta, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kha, .Dad, .Ain, .Nun],
    [.Ba, .Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Fa, .Ya, .Tta, .Mim, .Ain],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Ba, .Ha],
    [.Mim, .Ra, .Dad],
    [.Waw, .Qaf, .Lam, .Nun],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Mim, .Ain, .Ra, .Waw, .Fa, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 81 ∧ verseTotal .Arabic v0_31 = 7171 := ⟨rfl, rfl⟩

/-- 33:33 (Pym 122, 6785). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ra, .Nun],
    [.Fa, .Ya],
    [.Ba, .Ya, .Waw, .Ta, .Kaf, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Ra, .Jim, .Nun],
    [.Ta, .Ba, .Ra, .Jim],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya],
    [.Waw, .Alif, .Qaf, .Mim, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Ya, .Nun],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Tta, .Ain, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Dhal, .Ha, .Ba],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Ra, .Jim, .Seen],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Waw, .Ya, .Tta, .Ha, .Ra, .Kaf, .Mim],
    [.Ta, .Tta, .Ha, .Ya, .Ra, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 122 ∧ verseTotal .Arabic v0_32 = 6785 := ⟨rfl, rfl⟩

/-- 33:34 (Pym 56, 3855). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Nun],
    [.Mim, .Alif],
    [.Ya, .Ta, .Lam, .Ya],
    [.Fa, .Ya],
    [.Ba, .Ya, .Waw, .Ta, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Tta, .Ya, .Fa, .Alif],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 56 ∧ verseTotal .Arabic v0_33 = 3855 := ⟨rfl, rfl⟩

/-- 33:35 (Pym 223, 19301) — word-decomposed (long verse). -/
def v0_34_w0 : WordOf .Arabic := [.Alif, .Nun]
def v0_34_w1 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
def v0_34_w2 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Alif, .Ta]
def v0_34_w3 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
def v0_34_w4 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta]
def v0_34_w5 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Qaf, .Alif, .Nun, .Ta, .Ya, .Nun]
def v0_34_w6 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Qaf, .Alif, .Nun, .Ta, .Alif, .Ta]
def v0_34_w7 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
def v0_34_w8 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Alif, .Ta]
def v0_34_w9 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
def v0_34_w10 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Alif, .Ta]
def v0_34_w11 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Kha, .Alif, .Shin, .Ain, .Ya, .Nun]
def v0_34_w12 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Kha, .Alif, .Shin, .Ain, .Alif, .Ta]
def v0_34_w13 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Ta, .Sad, .Dal, .Qaf, .Ya, .Nun]
def v0_34_w14 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Ta, .Sad, .Dal, .Qaf, .Alif, .Ta]
def v0_34_w15 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Sad, .Alif, .Ya, .Mim, .Ya, .Nun]
def v0_34_w16 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Sad, .Alif, .Ya, .Mim, .Alif, .Ta]
def v0_34_w17 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Hha, .Alif, .Fa, .Zah, .Ya, .Nun]
def v0_34_w18 : WordOf .Arabic := [.Fa, .Ra, .Waw, .Jim, .Ha, .Mim]
def v0_34_w19 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Hha, .Alif, .Fa, .Zah, .Alif, .Ta]
def v0_34_w20 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Alif, .Kaf, .Ra, .Ya, .Nun]
def v0_34_w21 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_34_w22 : WordOf .Arabic := [.Kaf, .Tha, .Ya, .Ra, .Alif]
def v0_34_w23 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Alif, .Kaf, .Ra, .Alif, .Ta]
def v0_34_w24 : WordOf .Arabic := [.Alif, .Ain, .Dal]
def v0_34_w25 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_34_w26 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_34_w27 : WordOf .Arabic := [.Mim, .Ghain, .Fa, .Ra, .Ha]
def v0_34_w28 : WordOf .Arabic := [.Waw, .Alif, .Jim, .Ra, .Alif]
def v0_34_w29 : WordOf .Arabic := [.Ain, .Zah, .Ya, .Mim, .Alif]
def v0_34 : VerseOf .Arabic := [v0_34_w0, v0_34_w1, v0_34_w2, v0_34_w3, v0_34_w4, v0_34_w5, v0_34_w6, v0_34_w7, v0_34_w8, v0_34_w9, v0_34_w10, v0_34_w11, v0_34_w12, v0_34_w13, v0_34_w14, v0_34_w15, v0_34_w16, v0_34_w17, v0_34_w18, v0_34_w19, v0_34_w20, v0_34_w21, v0_34_w22, v0_34_w23, v0_34_w24, v0_34_w25, v0_34_w26, v0_34_w27, v0_34_w28, v0_34_w29]
theorem v0_34_pair : verseCount .Arabic v0_34 = 223 ∧ verseTotal .Arabic v0_34 = 19301 := ⟨rfl, rfl⟩

/-- 33:36 (Pym 92, 6741). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim, .Waw, .Mim, .Nun],
    [.Waw, .Lam, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Mim, .Ra, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Sad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Dad, .Lam],
    [.Dad, .Lam, .Alif, .Lam, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 92 ∧ verseTotal .Arabic v0_35 = 6741 := ⟨rfl, rfl⟩

/-- 33:37 (Pym 196, 13499). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Nun, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Mim, .Seen, .Kaf],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Zay, .Waw, .Jim, .Kaf],
    [.Waw, .Alif, .Ta, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ta, .Kha, .Fa, .Ya],
    [.Fa, .Ya],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ba, .Dal, .Ya, .Ha],
    [.Waw, .Ta, .Kha, .Shin, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Ta, .Kha, .Shin, .Alif, .Ha],
    [.Fa, .Lam, .Mim, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Zay, .Ya, .Dal],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Tta, .Ra, .Alif],
    [.Zay, .Waw, .Jim, .Nun, .Alif, .Kaf, .Ha, .Alif],
    [.Lam, .Kaf, .Ya],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Hha, .Ra, .Jim],
    [.Fa, .Ya],
    [.Alif, .Zay, .Waw, .Alif, .Jim],
    [.Alif, .Dal, .Ain, .Ya, .Alif, .Ya, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Nun],
    [.Waw, .Tta, .Ra, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Fa, .Ain, .Waw, .Lam, .Alif]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 196 ∧ verseTotal .Arabic v0_36 = 13499 := ⟨rfl, rfl⟩

/-- 33:38 (Pym 75, 4889). -/
def v0_37 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Mim, .Nun],
    [.Hha, .Ra, .Jim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Fa, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha],
    [.Seen, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal, .Ra, .Alif],
    [.Mim, .Qaf, .Dal, .Waw, .Ra, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 75 ∧ verseTotal .Arabic v0_37 = 4889 := ⟨rfl, rfl⟩

/-- 33:39 (Pym 61, 5004). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ba, .Lam, .Ghain, .Waw, .Nun],
    [.Ra, .Seen, .Alif, .Lam, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Kha, .Shin, .Waw, .Nun, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kha, .Shin, .Waw, .Nun],
    [.Alif, .Hha, .Dal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Hha, .Seen, .Ya, .Ba, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 61 ∧ verseTotal .Arabic v0_38 = 5004 := ⟨rfl, rfl⟩

/-- 33:40 (Pym 66, 2930). -/
def v0_39 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Hha, .Mim, .Dal],
    [.Alif, .Ba, .Alif],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Ra, .Jim, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kha, .Alif, .Ta, .Mim],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 66 ∧ verseTotal .Arabic v0_39 = 2930 := ⟨rfl, rfl⟩

/-- 33:41 (Pym 35, 3563). -/
def v0_40 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Kaf, .Ra, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 35 ∧ verseTotal .Arabic v0_40 = 3563 := ⟨rfl, rfl⟩

/-- 33:42 (Pym 16, 452). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Seen, .Ba, .Hha, .Waw, .Ha],
    [.Ba, .Kaf, .Ra, .Ha],
    [.Waw, .Alif, .Sad, .Ya, .Lam, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 16 ∧ verseTotal .Arabic v0_41 = 452 := ⟨rfl, rfl⟩

/-- 33:43 (Pym 65, 4862). -/
def v0_42 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Sad, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ta, .Ha],
    [.Lam, .Ya, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 65 ∧ verseTotal .Arabic v0_42 = 4862 := ⟨rfl, rfl⟩

/-- 33:44 (Pym 35, 1883). -/
def v0_43 : VerseOf .Arabic := [
    [.Ta, .Hha, .Ya, .Ta, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Ya, .Lam, .Qaf, .Waw, .Nun, .Ha],
    [.Seen, .Lam, .Alif, .Mim],
    [.Waw, .Alif, .Ain, .Dal],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Alif],
    [.Kaf, .Ra, .Ya, .Mim, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 35 ∧ verseTotal .Arabic v0_43 = 1883 := ⟨rfl, rfl⟩

/-- 33:45 (Pym 38, 2362). -/
def v0_44 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Shin, .Alif, .Ha, .Dal, .Alif],
    [.Waw, .Mim, .Ba, .Shin, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 38 ∧ verseTotal .Arabic v0_44 = 2362 := ⟨rfl, rfl⟩

/-- 33:46 (Pym 29, 1529). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Dal, .Alif, .Ain, .Ya, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Waw, .Seen, .Ra, .Alif, .Jim, .Alif],
    [.Mim, .Nun, .Ya, .Ra, .Alif]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 29 ∧ verseTotal .Arabic v0_45 = 1529 := ⟨rfl, rfl⟩

/-- 33:47 (Pym 33, 2163). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ba, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Dad, .Lam, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 33 ∧ verseTotal .Arabic v0_46 = 2163 := ⟨rfl, rfl⟩

/-- 33:48 (Pym 58, 2992). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ain],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Dal, .Ain],
    [.Alif, .Dhal, .Alif, .Ha, .Mim],
    [.Waw, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 58 ∧ verseTotal .Arabic v0_47 = 2992 := ⟨rfl, rfl⟩

/-- 33:49 (Pym 103, 7540). -/
def v0_48 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Nun, .Kaf, .Hha, .Ta, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Tha, .Mim],
    [.Tta, .Lam, .Qaf, .Ta, .Mim, .Waw, .Ha, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Mim, .Seen, .Waw, .Ha, .Nun],
    [.Fa, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Mim, .Nun],
    [.Ain, .Dal, .Ha],
    [.Ta, .Ain, .Ta, .Dal, .Waw, .Nun, .Ha, .Alif],
    [.Fa, .Mim, .Ta, .Ain, .Waw, .Ha, .Nun],
    [.Waw, .Seen, .Ra, .Hha, .Waw, .Ha, .Nun],
    [.Seen, .Ra, .Alif, .Hha, .Alif],
    [.Jim, .Mim, .Ya, .Lam, .Alif]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 103 ∧ verseTotal .Arabic v0_48 = 7540 := ⟨rfl, rfl⟩

/-- 33:50 (Pym 267, 15967) — word-decomposed (long verse). -/
def v0_49_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_49_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_49_w2 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Ba, .Ya]
def v0_49_w3 : WordOf .Arabic := [.Alif, .Nun, .Alif]
def v0_49_w4 : WordOf .Arabic := [.Alif, .Hha, .Lam, .Lam, .Nun, .Alif]
def v0_49_w5 : WordOf .Arabic := [.Lam, .Kaf]
def v0_49_w6 : WordOf .Arabic := [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf]
def v0_49_w7 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya]
def v0_49_w8 : WordOf .Arabic := [.Alif, .Ta, .Ya, .Ta]
def v0_49_w9 : WordOf .Arabic := [.Alif, .Jim, .Waw, .Ra, .Ha, .Nun]
def v0_49_w10 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_49_w11 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Ta]
def v0_49_w12 : WordOf .Arabic := [.Ya, .Mim, .Ya, .Nun, .Kaf]
def v0_49_w13 : WordOf .Arabic := [.Mim, .Mim, .Alif]
def v0_49_w14 : WordOf .Arabic := [.Alif, .Fa, .Alif, .Alif]
def v0_49_w15 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_49_w16 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf]
def v0_49_w17 : WordOf .Arabic := [.Waw, .Ba, .Nun, .Alif, .Ta]
def v0_49_w18 : WordOf .Arabic := [.Ain, .Mim, .Kaf]
def v0_49_w19 : WordOf .Arabic := [.Waw, .Ba, .Nun, .Alif, .Ta]
def v0_49_w20 : WordOf .Arabic := [.Ain, .Mim, .Alif, .Ta, .Kaf]
def v0_49_w21 : WordOf .Arabic := [.Waw, .Ba, .Nun, .Alif, .Ta]
def v0_49_w22 : WordOf .Arabic := [.Kha, .Alif, .Lam, .Kaf]
def v0_49_w23 : WordOf .Arabic := [.Waw, .Ba, .Nun, .Alif, .Ta]
def v0_49_w24 : WordOf .Arabic := [.Kha, .Alif, .Lam, .Alif, .Ta, .Kaf]
def v0_49_w25 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya]
def v0_49_w26 : WordOf .Arabic := [.Ha, .Alif, .Jim, .Ra, .Nun]
def v0_49_w27 : WordOf .Arabic := [.Mim, .Ain, .Kaf]
def v0_49_w28 : WordOf .Arabic := [.Waw, .Alif, .Mim, .Ra, .Alif, .Ha]
def v0_49_w29 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun, .Ha]
def v0_49_w30 : WordOf .Arabic := [.Alif, .Nun]
def v0_49_w31 : WordOf .Arabic := [.Waw, .Ha, .Ba, .Ta]
def v0_49_w32 : WordOf .Arabic := [.Nun, .Fa, .Seen, .Ha, .Alif]
def v0_49_w33 : WordOf .Arabic := [.Lam, .Lam, .Nun, .Ba, .Ya]
def v0_49_w34 : WordOf .Arabic := [.Alif, .Nun]
def v0_49_w35 : WordOf .Arabic := [.Alif, .Ra, .Alif, .Dal]
def v0_49_w36 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Ba, .Ya]
def v0_49_w37 : WordOf .Arabic := [.Alif, .Nun]
def v0_49_w38 : WordOf .Arabic := [.Ya, .Seen, .Ta, .Nun, .Kaf, .Hha, .Ha, .Alif]
def v0_49_w39 : WordOf .Arabic := [.Kha, .Alif, .Lam, .Sad, .Ha]
def v0_49_w40 : WordOf .Arabic := [.Lam, .Kaf]
def v0_49_w41 : WordOf .Arabic := [.Mim, .Nun]
def v0_49_w42 : WordOf .Arabic := [.Dal, .Waw, .Nun]
def v0_49_w43 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
def v0_49_w44 : WordOf .Arabic := [.Qaf, .Dal]
def v0_49_w45 : WordOf .Arabic := [.Ain, .Lam, .Mim, .Nun, .Alif]
def v0_49_w46 : WordOf .Arabic := [.Mim, .Alif]
def v0_49_w47 : WordOf .Arabic := [.Fa, .Ra, .Dad, .Nun, .Alif]
def v0_49_w48 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_49_w49 : WordOf .Arabic := [.Fa, .Ya]
def v0_49_w50 : WordOf .Arabic := [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim]
def v0_49_w51 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_49_w52 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Ta]
def v0_49_w53 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim]
def v0_49_w54 : WordOf .Arabic := [.Lam, .Kaf, .Ya, .Lam, .Alif]
def v0_49_w55 : WordOf .Arabic := [.Ya, .Kaf, .Waw, .Nun]
def v0_49_w56 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf]
def v0_49_w57 : WordOf .Arabic := [.Hha, .Ra, .Jim]
def v0_49_w58 : WordOf .Arabic := [.Waw, .Kaf, .Alif, .Nun]
def v0_49_w59 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_49_w60 : WordOf .Arabic := [.Ghain, .Fa, .Waw, .Ra, .Alif]
def v0_49_w61 : WordOf .Arabic := [.Ra, .Hha, .Ya, .Mim, .Alif]
def v0_49 : VerseOf .Arabic := [v0_49_w0, v0_49_w1, v0_49_w2, v0_49_w3, v0_49_w4, v0_49_w5, v0_49_w6, v0_49_w7, v0_49_w8, v0_49_w9, v0_49_w10, v0_49_w11, v0_49_w12, v0_49_w13, v0_49_w14, v0_49_w15, v0_49_w16, v0_49_w17, v0_49_w18, v0_49_w19, v0_49_w20, v0_49_w21, v0_49_w22, v0_49_w23, v0_49_w24, v0_49_w25, v0_49_w26, v0_49_w27, v0_49_w28, v0_49_w29, v0_49_w30, v0_49_w31, v0_49_w32, v0_49_w33, v0_49_w34, v0_49_w35, v0_49_w36, v0_49_w37, v0_49_w38, v0_49_w39, v0_49_w40, v0_49_w41, v0_49_w42, v0_49_w43, v0_49_w44, v0_49_w45, v0_49_w46, v0_49_w47, v0_49_w48, v0_49_w49, v0_49_w50, v0_49_w51, v0_49_w52, v0_49_w53, v0_49_w54, v0_49_w55, v0_49_w56, v0_49_w57, v0_49_w58, v0_49_w59, v0_49_w60, v0_49_w61]
theorem v0_49_pair : verseCount .Arabic v0_49 = 267 ∧ verseTotal .Arabic v0_49 = 15967 := ⟨rfl, rfl⟩

/-- 33:51 (Pym 137, 10568). -/
def v0_50 : VerseOf .Arabic := [
    [.Ta, .Ra, .Jim, .Ya],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Mim, .Nun, .Ha, .Nun],
    [.Waw, .Ta, .Waw, .Waw, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Ba, .Ta, .Ghain, .Ya, .Ta],
    [.Mim, .Mim, .Nun],
    [.Ain, .Zay, .Lam, .Ta],
    [.Fa, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Dal, .Nun, .Ya],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Ra],
    [.Alif, .Ain, .Ya, .Nun, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Zay, .Nun],
    [.Waw, .Ya, .Ra, .Dad, .Ya, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Ta, .Ha, .Nun],
    [.Kaf, .Lam, .Ha, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 137 ∧ verseTotal .Arabic v0_50 = 10568 := ⟨rfl, rfl⟩

/-- 33:52 (Pym 85, 3058). -/
def v0_51 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Hha, .Lam],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ba, .Dal, .Lam],
    [.Ba, .Ha, .Nun],
    [.Mim, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim],
    [.Waw, .Lam, .Waw],
    [.Alif, .Ain, .Jim, .Ba, .Kaf],
    [.Hha, .Seen, .Nun, .Ha, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Ya, .Mim, .Ya, .Nun, .Kaf],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ra, .Qaf, .Ya, .Ba, .Alif]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 85 ∧ verseTotal .Arabic v0_51 = 3058 := ⟨rfl, rfl⟩

/-- 33:53 (Pym 294, 23481) — word-decomposed (long verse). -/
def v0_52_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_52_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_52_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_52_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_52_w4 : WordOf .Arabic := [.Lam, .Alif]
def v0_52_w5 : WordOf .Arabic := [.Ta, .Dal, .Kha, .Lam, .Waw, .Alif]
def v0_52_w6 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_52_w7 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Ba, .Ya]
def v0_52_w8 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_52_w9 : WordOf .Arabic := [.Alif, .Nun]
def v0_52_w10 : WordOf .Arabic := [.Ya, .Waw, .Dhal, .Nun]
def v0_52_w11 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_52_w12 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_52_w13 : WordOf .Arabic := [.Tta, .Ain, .Alif, .Mim]
def v0_52_w14 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_52_w15 : WordOf .Arabic := [.Nun, .Alif, .Zah, .Ra, .Ya, .Nun]
def v0_52_w16 : WordOf .Arabic := [.Alif, .Nun, .Alif, .Ha]
def v0_52_w17 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_52_w18 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_52_w19 : WordOf .Arabic := [.Dal, .Ain, .Ya, .Ta, .Mim]
def v0_52_w20 : WordOf .Arabic := [.Fa, .Alif, .Dal, .Kha, .Lam, .Waw, .Alif]
def v0_52_w21 : WordOf .Arabic := [.Fa, .Alif, .Dhal, .Alif]
def v0_52_w22 : WordOf .Arabic := [.Tta, .Ain, .Mim, .Ta, .Mim]
def v0_52_w23 : WordOf .Arabic := [.Fa, .Alif, .Nun, .Ta, .Shin, .Ra, .Waw, .Alif]
def v0_52_w24 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_52_w25 : WordOf .Arabic := [.Mim, .Seen, .Ta, .Alif, .Nun, .Seen, .Ya, .Nun]
def v0_52_w26 : WordOf .Arabic := [.Lam, .Hha, .Dal, .Ya, .Tha]
def v0_52_w27 : WordOf .Arabic := [.Alif, .Nun]
def v0_52_w28 : WordOf .Arabic := [.Dhal, .Lam, .Kaf, .Mim]
def v0_52_w29 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_52_w30 : WordOf .Arabic := [.Ya, .Waw, .Dhal, .Ya]
def v0_52_w31 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Ba, .Ya]
def v0_52_w32 : WordOf .Arabic := [.Fa, .Ya, .Seen, .Ta, .Hha, .Ya, .Ya]
def v0_52_w33 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_52_w34 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_52_w35 : WordOf .Arabic := [.Lam, .Alif]
def v0_52_w36 : WordOf .Arabic := [.Ya, .Seen, .Ta, .Hha, .Ya, .Ya]
def v0_52_w37 : WordOf .Arabic := [.Mim, .Nun]
def v0_52_w38 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_52_w39 : WordOf .Arabic := [.Waw, .Alif, .Dhal, .Alif]
def v0_52_w40 : WordOf .Arabic := [.Seen, .Alif, .Lam, .Ta, .Mim, .Waw, .Ha, .Nun]
def v0_52_w41 : WordOf .Arabic := [.Mim, .Ta, .Alif, .Ain, .Alif]
def v0_52_w42 : WordOf .Arabic := [.Fa, .Alif, .Seen, .Alif, .Lam, .Waw, .Ha, .Nun]
def v0_52_w43 : WordOf .Arabic := [.Mim, .Nun]
def v0_52_w44 : WordOf .Arabic := [.Waw, .Ra, .Alif, .Alif]
def v0_52_w45 : WordOf .Arabic := [.Hha, .Jim, .Alif, .Ba]
def v0_52_w46 : WordOf .Arabic := [.Dhal, .Lam, .Kaf, .Mim]
def v0_52_w47 : WordOf .Arabic := [.Alif, .Tta, .Ha, .Ra]
def v0_52_w48 : WordOf .Arabic := [.Lam, .Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim]
def v0_52_w49 : WordOf .Arabic := [.Waw, .Qaf, .Lam, .Waw, .Ba, .Ha, .Nun]
def v0_52_w50 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_52_w51 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_52_w52 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_52_w53 : WordOf .Arabic := [.Alif, .Nun]
def v0_52_w54 : WordOf .Arabic := [.Ta, .Waw, .Dhal, .Waw, .Alif]
def v0_52_w55 : WordOf .Arabic := [.Ra, .Seen, .Waw, .Lam]
def v0_52_w56 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_52_w57 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_52_w58 : WordOf .Arabic := [.Alif, .Nun]
def v0_52_w59 : WordOf .Arabic := [.Ta, .Nun, .Kaf, .Hha, .Waw, .Alif]
def v0_52_w60 : WordOf .Arabic := [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha]
def v0_52_w61 : WordOf .Arabic := [.Mim, .Nun]
def v0_52_w62 : WordOf .Arabic := [.Ba, .Ain, .Dal, .Ha]
def v0_52_w63 : WordOf .Arabic := [.Alif, .Ba, .Dal, .Alif]
def v0_52_w64 : WordOf .Arabic := [.Alif, .Nun]
def v0_52_w65 : WordOf .Arabic := [.Dhal, .Lam, .Kaf, .Mim]
def v0_52_w66 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_52_w67 : WordOf .Arabic := [.Ain, .Nun, .Dal]
def v0_52_w68 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_52_w69 : WordOf .Arabic := [.Ain, .Zah, .Ya, .Mim, .Alif]
def v0_52 : VerseOf .Arabic := [v0_52_w0, v0_52_w1, v0_52_w2, v0_52_w3, v0_52_w4, v0_52_w5, v0_52_w6, v0_52_w7, v0_52_w8, v0_52_w9, v0_52_w10, v0_52_w11, v0_52_w12, v0_52_w13, v0_52_w14, v0_52_w15, v0_52_w16, v0_52_w17, v0_52_w18, v0_52_w19, v0_52_w20, v0_52_w21, v0_52_w22, v0_52_w23, v0_52_w24, v0_52_w25, v0_52_w26, v0_52_w27, v0_52_w28, v0_52_w29, v0_52_w30, v0_52_w31, v0_52_w32, v0_52_w33, v0_52_w34, v0_52_w35, v0_52_w36, v0_52_w37, v0_52_w38, v0_52_w39, v0_52_w40, v0_52_w41, v0_52_w42, v0_52_w43, v0_52_w44, v0_52_w45, v0_52_w46, v0_52_w47, v0_52_w48, v0_52_w49, v0_52_w50, v0_52_w51, v0_52_w52, v0_52_w53, v0_52_w54, v0_52_w55, v0_52_w56, v0_52_w57, v0_52_w58, v0_52_w59, v0_52_w60, v0_52_w61, v0_52_w62, v0_52_w63, v0_52_w64, v0_52_w65, v0_52_w66, v0_52_w67, v0_52_w68, v0_52_w69]
theorem v0_52_pair : verseCount .Arabic v0_52 = 294 ∧ verseTotal .Arabic v0_52 = 23481 := ⟨rfl, rfl⟩

/-- 33:54 (Pym 39, 2665). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Ba, .Dal, .Waw, .Alif],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Waw],
    [.Ta, .Kha, .Fa, .Waw, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 39 ∧ verseTotal .Arabic v0_53 = 2665 := ⟨rfl, rfl⟩

/-- 33:55 (Pym 126, 5833). -/
def v0_54 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ba, .Alif, .Ya, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Nun, .Alif, .Ya, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Nun, .Alif, .Alif],
    [.Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Nun, .Alif, .Alif],
    [.Alif, .Kha, .Waw, .Alif, .Ta, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Nun, .Seen, .Alif, .Ya, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Nun],
    [.Waw, .Alif, .Ta, .Qaf, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 126 ∧ verseTotal .Arabic v0_54 = 5833 := ⟨rfl, rfl⟩

/-- 33:56 (Pym 63, 2861). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ta, .Ha],
    [.Ya, .Sad, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Sad, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Ta, .Seen, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 63 ∧ verseTotal .Arabic v0_55 = 2861 := ⟨rfl, rfl⟩

/-- 33:57 (Pym 63, 4313). -/
def v0_56 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Dhal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Ain, .Dal],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Mim, .Ha, .Ya, .Nun, .Alif]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 63 ∧ verseTotal .Arabic v0_56 = 4313 := ⟨rfl, rfl⟩

/-- 33:58 (Pym 67, 5893). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Dhal, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Mim, .Alif],
    [.Alif, .Kaf, .Ta, .Seen, .Ba, .Waw, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Hha, .Ta, .Mim, .Lam, .Waw, .Alif],
    [.Ba, .Ha, .Ta, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Tha, .Mim, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 67 ∧ verseTotal .Arabic v0_57 = 5893 := ⟨rfl, rfl⟩

/-- 33:59 (Pym 99, 5477). -/
def v0_58 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Qaf, .Lam],
    [.Lam, .Alif, .Zay, .Waw, .Alif, .Jim, .Kaf],
    [.Waw, .Ba, .Nun, .Alif, .Ta, .Kaf],
    [.Waw, .Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ya, .Dal, .Nun, .Ya, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Mim, .Nun],
    [.Jim, .Lam, .Alif, .Ba, .Ya, .Ba, .Ha, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Dal, .Nun, .Ya],
    [.Alif, .Nun],
    [.Ya, .Ain, .Ra, .Fa, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ya, .Waw, .Dhal, .Ya, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 99 ∧ verseTotal .Arabic v0_58 = 5477 := ⟨rfl, rfl⟩

/-- 33:60 (Pym 87, 6312). -/
def v0_59 : VerseOf .Arabic := [
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Nun, .Ta, .Ha],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Mim, .Ra, .Jim, .Fa, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Lam, .Nun, .Ghain, .Ra, .Ya, .Nun, .Kaf],
    [.Ba, .Ha, .Mim],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Jim, .Alif, .Waw, .Ra, .Waw, .Nun, .Kaf],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 87 ∧ verseTotal .Arabic v0_59 = 6312 := ⟨rfl, rfl⟩

/-- 33:61 (Pym 34, 3837). -/
def v0_60 : VerseOf .Arabic := [
    [.Mim, .Lam, .Ain, .Waw, .Nun, .Ya, .Nun],
    [.Alif, .Ya, .Nun, .Mim, .Alif],
    [.Tha, .Qaf, .Fa, .Waw, .Alif],
    [.Alif, .Kha, .Dhal, .Waw, .Alif],
    [.Waw, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Ta, .Qaf, .Ta, .Ya, .Lam, .Alif]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 34 ∧ verseTotal .Arabic v0_60 = 3837 := ⟨rfl, rfl⟩

/-- 33:62 (Pym 43, 3072). -/
def v0_61 : VerseOf .Arabic := [
    [.Seen, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Seen, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ba, .Dal, .Ya, .Lam, .Alif]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 43 ∧ verseTotal .Arabic v0_61 = 3072 := ⟨rfl, rfl⟩

/-- 33:63 (Pym 62, 2485). -/
def v0_62 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Kaf],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ha, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dal, .Ra, .Ya, .Kaf],
    [.Lam, .Ain, .Lam],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Qaf, .Ra, .Ya, .Ba, .Alif]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 62 ∧ verseTotal .Arabic v0_62 = 2485 := ⟨rfl, rfl⟩

/-- 33:64 (Pym 29, 1156). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Waw, .Alif, .Ain, .Dal],
    [.Lam, .Ha, .Mim],
    [.Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 29 ∧ verseTotal .Arabic v0_63 = 1156 := ⟨rfl, rfl⟩

/-- 33:65 (Pym 33, 1338). -/
def v0_64 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 33 ∧ verseTotal .Arabic v0_64 = 1338 := ⟨rfl, rfl⟩

/-- 33:66 (Pym 55, 2391). -/
def v0_65 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Qaf, .Lam, .Ba],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Alif],
    [.Alif, .Tta, .Ain, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ain, .Nun, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam, .Alif]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 55 ∧ verseTotal .Arabic v0_65 = 2391 := ⟨rfl, rfl⟩

/-- 33:67 (Pym 46, 2479). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Tta, .Ain, .Nun, .Alif],
    [.Seen, .Alif, .Dal, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Ba, .Ra, .Alif, .Alif, .Nun, .Alif],
    [.Fa, .Alif, .Dad, .Lam, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 46 ∧ verseTotal .Arabic v0_66 = 2479 := ⟨rfl, rfl⟩

/-- 33:68 (Pym 37, 3189). -/
def v0_67 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ta, .Ha, .Mim],
    [.Dad, .Ain, .Fa, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Ain, .Nun, .Ha, .Mim],
    [.Lam, .Ain, .Nun, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 37 ∧ verseTotal .Arabic v0_67 = 3189 := ⟨rfl, rfl⟩

/-- 33:69 (Pym 71, 3931). -/
def v0_68 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Waw, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Fa, .Ba, .Ra, .Alif, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Mim, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Jim, .Ya, .Ha, .Alif]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 71 ∧ verseTotal .Arabic v0_68 = 3931 := ⟨rfl, rfl⟩

/-- 33:70 (Pym 40, 1856). -/
def v0_69 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Seen, .Dal, .Ya, .Dal, .Alif]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 40 ∧ verseTotal .Arabic v0_69 = 1856 := ⟨rfl, rfl⟩

/-- 33:71 (Pym 59, 4579). -/
def v0_70 : VerseOf .Arabic := [
    [.Ya, .Sad, .Lam, .Hha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Tta, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Fa, .Alif, .Zay],
    [.Fa, .Waw, .Zay, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 59 ∧ verseTotal .Arabic v0_70 = 4579 := ⟨rfl, rfl⟩

/-- 33:72 (Pym 92, 5464). -/
def v0_71 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Ain, .Ra, .Dad, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Mim, .Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Fa, .Alif, .Ba, .Ya, .Nun],
    [.Alif, .Nun],
    [.Ya, .Hha, .Mim, .Lam, .Nun, .Ha, .Alif],
    [.Waw, .Alif, .Shin, .Fa, .Qaf, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Hha, .Mim, .Lam, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Zah, .Lam, .Waw, .Mim, .Alif],
    [.Jim, .Ha, .Waw, .Lam, .Alif]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 92 ∧ verseTotal .Arabic v0_71 = 5464 := ⟨rfl, rfl⟩

/-- 33:73 (Pym 93, 6694). -/
def v0_72 : VerseOf .Arabic := [
    [.Lam, .Ya, .Ain, .Dhal, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Alif, .Ta],
    [.Waw, .Ya, .Ta, .Waw, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 93 ∧ verseTotal .Arabic v0_72 = 6694 := ⟨rfl, rfl⟩
