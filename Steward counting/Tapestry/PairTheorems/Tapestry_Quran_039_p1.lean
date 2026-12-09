/-!
# The Tapestry — Quran 039, part 1 of 1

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


/-- 39:1 (Pym 48, 2127). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 48 ∧ verseTotal .Arabic v0_0 = 2127 := ⟨rfl, rfl⟩

/-- 39:2 (Pym 45, 1961). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Alif, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 45 ∧ verseTotal .Arabic v0_1 = 1961 := ⟨rfl, rfl⟩

/-- 39:3 (Pym 126, 7581). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Sad],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Mim, .Alif],
    [.Nun, .Ain, .Ba, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ya, .Qaf, .Ra, .Ba, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Zay, .Lam, .Fa, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ha, .Waw],
    [.Kaf, .Alif, .Dhal, .Ba],
    [.Kaf, .Fa, .Alif, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 126 ∧ verseTotal .Arabic v0_2 = 7581 := ⟨rfl, rfl⟩

/-- 39:4 (Pym 63, 4094). -/
def v0_3 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Alif, .Ra, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Waw, .Lam, .Dal, .Alif],
    [.Lam, .Alif, .Sad, .Tta, .Fa, .Ya],
    [.Mim, .Mim, .Alif],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Waw, .Alif, .Hha, .Dal],
    [.Alif, .Lam, .Qaf, .Ha, .Alif, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 63 ∧ verseTotal .Arabic v0_3 = 4094 := ⟨rfl, rfl⟩

/-- 39:5 (Pym 105, 7563). -/
def v0_4 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Ya, .Kaf, .Waw, .Ra],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ya, .Kaf, .Waw, .Ra],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Seen, .Kha, .Ra],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Kaf, .Lam],
    [.Ya, .Jim, .Ra, .Ya],
    [.Lam, .Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ghain, .Fa, .Alif, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 105 ∧ verseTotal .Arabic v0_4 = 7563 := ⟨rfl, rfl⟩

/-- 39:6 (Pym 138, 10880). -/
def v0_5 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Fa, .Seen],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam],
    [.Mim, .Nun, .Ha, .Alif],
    [.Zay, .Waw, .Jim, .Ha, .Alif],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Tha, .Mim, .Alif, .Nun, .Ya, .Ha],
    [.Alif, .Zay, .Waw, .Alif, .Jim],
    [.Ya, .Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun],
    [.Alif, .Mim, .Ha, .Alif, .Ta, .Kaf, .Mim],
    [.Kha, .Lam, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Kha, .Lam, .Qaf],
    [.Fa, .Ya],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Tha, .Lam, .Alif, .Tha],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ta, .Sad, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 138 ∧ verseTotal .Arabic v0_5 = 10880 := ⟨rfl, rfl⟩

/-- 39:7 (Pym 126, 11888). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ra, .Dad, .Ya],
    [.Lam, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Waw, .Alif, .Nun],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Alif],
    [.Ya, .Ra, .Dad, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Zay, .Ra],
    [.Waw, .Alif, .Zay, .Ra, .Ha],
    [.Waw, .Zay, .Ra],
    [.Alif, .Kha, .Ra, .Ya],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 126 ∧ verseTotal .Arabic v0_6 = 11888 := ⟨rfl, rfl⟩

/-- 39:8 (Pym 122, 8575). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Seen],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Dad, .Ra],
    [.Dal, .Ain, .Alif],
    [.Ra, .Ba, .Ha],
    [.Mim, .Nun, .Ya, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Kha, .Waw, .Lam, .Ha],
    [.Nun, .Ain, .Mim, .Ha],
    [.Mim, .Nun, .Ha],
    [.Nun, .Seen, .Ya],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Dal, .Ain, .Waw],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Lam, .Ha],
    [.Alif, .Nun, .Dal, .Alif, .Dal, .Alif],
    [.Lam, .Ya, .Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Ta, .Mim, .Ta, .Ain],
    [.Ba, .Kaf, .Fa, .Ra, .Kaf],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 122 ∧ verseTotal .Arabic v0_7 = 8575 := ⟨rfl, rfl⟩

/-- 39:9 (Pym 105, 7688). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Ha, .Waw],
    [.Qaf, .Alif, .Nun, .Ta],
    [.Alif, .Nun, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Seen, .Alif, .Jim, .Dal, .Alif],
    [.Waw, .Qaf, .Alif, .Ya, .Mim, .Alif],
    [.Ya, .Hha, .Dhal, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Ya, .Ra, .Jim, .Waw],
    [.Ra, .Hha, .Mim, .Ha],
    [.Ra, .Ba, .Ha],
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 105 ∧ verseTotal .Arabic v0_8 = 7688 := ⟨rfl, rfl⟩

/-- 39:10 (Pym 95, 7167). -/
def v0_9 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Hha, .Seen, .Nun, .Ha],
    [.Waw, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain, .Ha],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Waw, .Fa, .Ya],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Waw, .Nun],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 95 ∧ verseTotal .Arabic v0_9 = 7167 := ⟨rfl, rfl⟩

/-- 39:11 (Pym 31, 1917). -/
def v0_10 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 31 ∧ verseTotal .Arabic v0_10 = 1917 := ⟨rfl, rfl⟩

/-- 39:12 (Pym 23, 1103). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Ra, .Ta],
    [.Lam, .Alif, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Alif, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 23 ∧ verseTotal .Arabic v0_11 = 1103 := ⟨rfl, rfl⟩

/-- 39:13 (Pym 29, 3555). -/
def v0_12 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ain, .Sad, .Ya, .Ta],
    [.Ra, .Ba, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 29 ∧ verseTotal .Arabic v0_12 = 3555 := ⟨rfl, rfl⟩

/-- 39:14 (Pym 21, 1143). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Ba, .Dal],
    [.Mim, .Kha, .Lam, .Sad, .Alif],
    [.Lam, .Ha],
    [.Dal, .Ya, .Nun, .Ya]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 21 ∧ verseTotal .Arabic v0_13 = 1143 := ⟨rfl, rfl⟩

/-- 39:15 (Pym 85, 6345). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Shin, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Ha, .Lam, .Ya, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Kha, .Seen, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 85 ∧ verseTotal .Arabic v0_14 = 6345 := ⟨rfl, rfl⟩

/-- 39:16 (Pym 61, 5963). -/
def v0_15 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Zah, .Lam, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Mim],
    [.Zah, .Lam, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Kha, .Waw, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Ya, .Alif],
    [.Ain, .Ba, .Alif, .Dal],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 61 ∧ verseTotal .Arabic v0_15 = 5963 := ⟨rfl, rfl⟩

/-- 39:17 (Pym 60, 4307). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Jim, .Ta, .Nun, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Alif, .Nun],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Ha, .Alif],
    [.Waw, .Alif, .Nun, .Alif, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Shin, .Ra, .Ya],
    [.Fa, .Ba, .Shin, .Ra],
    [.Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 60 ∧ verseTotal .Arabic v0_16 = 4307 := ⟨rfl, rfl⟩

/-- 39:18 (Pym 67, 3543). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Fa, .Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Hha, .Seen, .Nun, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Dal, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 67 ∧ verseTotal .Arabic v0_17 = 3543 := ⟨rfl, rfl⟩

/-- 39:19 (Pym 38, 3537). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Ha],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Fa, .Alif, .Nun, .Ta],
    [.Ta, .Nun, .Qaf, .Dhal],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 38 ∧ verseTotal .Arabic v0_18 = 3537 := ⟨rfl, rfl⟩

/-- 39:20 (Pym 80, 7594). -/
def v0_19 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Ha, .Mim],
    [.Ghain, .Ra, .Fa],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Alif],
    [.Ghain, .Ra, .Fa],
    [.Mim, .Ba, .Nun, .Ya, .Ha],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Ya, .Ain, .Alif, .Dal]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 80 ∧ verseTotal .Arabic v0_19 = 7594 := ⟨rfl, rfl⟩

/-- 39:21 (Pym 120, 9860). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Seen, .Lam, .Kaf, .Ha],
    [.Ya, .Nun, .Alif, .Ba, .Ya, .Ain],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Tha, .Mim],
    [.Ya, .Kha, .Ra, .Jim],
    [.Ba, .Ha],
    [.Zay, .Ra, .Ain, .Alif],
    [.Mim, .Kha, .Ta, .Lam, .Fa, .Alif],
    [.Alif, .Lam, .Waw, .Alif, .Nun, .Ha],
    [.Tha, .Mim],
    [.Ya, .Ha, .Ya, .Jim],
    [.Fa, .Ta, .Ra, .Alif, .Ha],
    [.Mim, .Sad, .Fa, .Ra, .Alif],
    [.Tha, .Mim],
    [.Ya, .Jim, .Ain, .Lam, .Ha],
    [.Hha, .Tta, .Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 120 ∧ verseTotal .Arabic v0_20 = 9860 := ⟨rfl, rfl⟩

/-- 39:22 (Pym 77, 4731). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Shin, .Ra, .Hha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Sad, .Dal, .Ra, .Ha],
    [.Lam, .Lam, .Alif, .Seen, .Lam, .Alif, .Mim],
    [.Fa, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Nun, .Waw, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Fa, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Qaf, .Alif, .Seen, .Ya, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 77 ∧ verseTotal .Arabic v0_21 = 4731 := ⟨rfl, rfl⟩

/-- 39:23 (Pym 132, 10706). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Zay, .Lam],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Tha],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Mim, .Ta, .Shin, .Alif, .Ba, .Ha, .Alif],
    [.Mim, .Tha, .Alif, .Nun, .Ya],
    [.Ta, .Qaf, .Shin, .Ain, .Ra],
    [.Mim, .Nun, .Ha],
    [.Jim, .Lam, .Waw, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Shin, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ta, .Lam, .Ya, .Nun],
    [.Jim, .Lam, .Waw, .Dal, .Ha, .Mim],
    [.Waw, .Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ha, .Alif, .Dal]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 132 ∧ verseTotal .Arabic v0_22 = 10706 := ⟨rfl, rfl⟩

/-- 39:24 (Pym 61, 4965). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Ya, .Ta, .Qaf, .Ya],
    [.Ba, .Waw, .Jim, .Ha, .Ha],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 61 ∧ verseTotal .Arabic v0_23 = 4965 := ⟨rfl, rfl⟩

/-- 39:25 (Pym 40, 4386). -/
def v0_24 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 40 ∧ verseTotal .Arabic v0_24 = 4386 := ⟨rfl, rfl⟩

/-- 39:26 (Pym 59, 4071). -/
def v0_25 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif, .Qaf, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kha, .Zay, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 59 ∧ verseTotal .Arabic v0_25 = 4071 := ⟨rfl, rfl⟩

/-- 39:27 (Pym 44, 4813). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Dad, .Ra, .Ba, .Nun, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Tha, .Lam],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 44 ∧ verseTotal .Arabic v0_26 = 4813 := ⟨rfl, rfl⟩

/-- 39:28 (Pym 28, 3375). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Dhal, .Ya],
    [.Ain, .Waw, .Jim],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 28 ∧ verseTotal .Arabic v0_27 = 3375 := ⟨rfl, rfl⟩

/-- 39:29 (Pym 81, 6327). -/
def v0_28 : VerseOf .Arabic := [
    [.Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Ra, .Jim, .Lam, .Alif],
    [.Fa, .Ya, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Mim, .Ta, .Shin, .Alif, .Kaf, .Seen, .Waw, .Nun],
    [.Waw, .Ra, .Jim, .Lam, .Alif],
    [.Seen, .Lam, .Mim, .Alif],
    [.Lam, .Ra, .Jim, .Lam],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Waw, .Ya, .Alif, .Nun],
    [.Mim, .Tha, .Lam, .Alif],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 81 ∧ verseTotal .Arabic v0_28 = 6327 := ⟨rfl, rfl⟩

/-- 39:30 (Pym 16, 1129). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf],
    [.Mim, .Ya, .Ta],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Mim, .Ya, .Ta, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 16 ∧ verseTotal .Arabic v0_29 = 1129 := ⟨rfl, rfl⟩

/-- 39:31 (Pym 30, 2866). -/
def v0_30 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ta, .Kha, .Ta, .Sad, .Mim, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 30 ∧ verseTotal .Arabic v0_30 = 2866 := ⟨rfl, rfl⟩

/-- 39:32 (Pym 58, 5101). -/
def v0_31 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Kaf, .Dhal, .Ba],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Lam, .Sad, .Dal, .Qaf],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ha],
    [.Alif, .Lam, .Ya, .Seen],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Tha, .Waw, .Ya],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 58 ∧ verseTotal .Arabic v0_31 = 5101 := ⟨rfl, rfl⟩

/-- 39:33 (Pym 34, 1925). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Sad, .Dal, .Qaf],
    [.Waw, .Sad, .Dal, .Qaf],
    [.Ba, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 34 ∧ verseTotal .Arabic v0_32 = 1925 := ⟨rfl, rfl⟩

/-- 39:34 (Pym 33, 1866). -/
def v0_33 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif, .Waw, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 33 ∧ verseTotal .Arabic v0_33 = 1866 := ⟨rfl, rfl⟩

/-- 39:35 (Pym 58, 3003). -/
def v0_34 : VerseOf .Arabic := [
    [.Lam, .Ya, .Kaf, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Ya, .Jim, .Zay, .Ya, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ba, .Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 58 ∧ verseTotal .Arabic v0_34 = 3003 := ⟨rfl, rfl⟩

/-- 39:36 (Pym 57, 3365). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Alif, .Fa],
    [.Ain, .Ba, .Dal, .Ha],
    [.Waw, .Ya, .Kha, .Waw, .Fa, .Waw, .Nun, .Kaf],
    [.Ba, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ha, .Alif, .Dal]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 57 ∧ verseTotal .Arabic v0_35 = 3365 := ⟨rfl, rfl⟩

/-- 39:37 (Pym 41, 2862). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Mim, .Dad, .Lam],
    [.Alif, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Zay, .Ya, .Zay],
    [.Dhal, .Ya],
    [.Alif, .Nun, .Ta, .Qaf, .Alif, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 41 ∧ verseTotal .Arabic v0_36 = 2862 := ⟨rfl, rfl⟩

/-- 39:38 (Pym 148, 11524). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ra, .Alif, .Dal, .Nun, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Dad, .Ra],
    [.Ha, .Lam],
    [.Ha, .Nun],
    [.Kaf, .Alif, .Shin, .Fa, .Alif, .Ta],
    [.Dad, .Ra, .Ha],
    [.Alif, .Waw],
    [.Alif, .Ra, .Alif, .Dal, .Nun, .Ya],
    [.Ba, .Ra, .Hha, .Mim, .Ha],
    [.Ha, .Lam],
    [.Ha, .Nun],
    [.Mim, .Mim, .Seen, .Kaf, .Alif, .Ta],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Qaf, .Lam],
    [.Hha, .Seen, .Ba, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 148 ∧ verseTotal .Arabic v0_37 = 11524 := ⟨rfl, rfl⟩

/-- 39:39 (Pym 40, 2140). -/
def v0_38 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Kaf, .Alif, .Nun, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Ain, .Alif, .Mim, .Lam],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 40 ∧ verseTotal .Arabic v0_38 = 2140 := ⟨rfl, rfl⟩

/-- 39:40 (Pym 32, 3053). -/
def v0_39 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Kha, .Zay, .Ya, .Ha],
    [.Waw, .Ya, .Hha, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Qaf, .Ya, .Mim]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 32 ∧ verseTotal .Arabic v0_39 = 3053 := ⟨rfl, rfl⟩

/-- 39:41 (Pym 77, 4757). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Ya],
    [.Fa, .Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Dad, .Lam],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Dad, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 77 ∧ verseTotal .Arabic v0_40 = 4757 := ⟨rfl, rfl⟩

/-- 39:42 (Pym 107, 8700). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ta, .Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Seen],
    [.Hha, .Ya, .Nun],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Ta, .Ya],
    [.Lam, .Mim],
    [.Ta, .Mim, .Ta],
    [.Fa, .Ya],
    [.Mim, .Nun, .Alif, .Mim, .Ha, .Alif],
    [.Fa, .Ya, .Mim, .Seen, .Kaf],
    [.Alif, .Lam, .Ta, .Ya],
    [.Qaf, .Dad, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 107 ∧ verseTotal .Arabic v0_41 = 8700 := ⟨rfl, rfl⟩

/-- 39:43 (Pym 54, 3479). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Fa, .Ain, .Alif, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 54 ∧ verseTotal .Arabic v0_42 = 3479 := ⟨rfl, rfl⟩

/-- 39:44 (Pym 48, 3823). -/
def v0_43 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Shin, .Fa, .Alif, .Ain, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 48 ∧ verseTotal .Arabic v0_43 = 3823 := ⟨rfl, rfl⟩

/-- 39:45 (Pym 76, 8776). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Hha, .Dal, .Ha],
    [.Alif, .Shin, .Mim, .Alif, .Zay, .Ta],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ba, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 76 ∧ verseTotal .Arabic v0_44 = 8776 := ⟨rfl, rfl⟩

/-- 39:46 (Pym 76, 6197). -/
def v0_45 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Alif, .Nun, .Ta],
    [.Ta, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Kaf],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 76 ∧ verseTotal .Arabic v0_45 = 6197 := ⟨rfl, rfl⟩

/-- 39:47 (Pym 97, 6590). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Mim, .Tha, .Lam, .Ha],
    [.Mim, .Ain, .Ha],
    [.Lam, .Alif, .Fa, .Ta, .Dal, .Waw, .Alif],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Ba, .Dal, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ya, .Hha, .Ta, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 97 ∧ verseTotal .Arabic v0_46 = 6590 := ⟨rfl, rfl⟩

/-- 39:48 (Pym 43, 1535). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Ba, .Dal, .Alif],
    [.Lam, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Hha, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 43 ∧ verseTotal .Arabic v0_47 = 1535 := ⟨rfl, rfl⟩

/-- 39:49 (Pym 83, 7377). -/
def v0_48 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Mim, .Seen],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Dad, .Ra],
    [.Dal, .Ain, .Alif, .Nun, .Alif],
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Kha, .Waw, .Lam, .Nun, .Alif, .Ha],
    [.Nun, .Ain, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya, .Ta, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ain, .Lam, .Mim],
    [.Ba, .Lam],
    [.Ha, .Ya],
    [.Fa, .Ta, .Nun, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 83 ∧ verseTotal .Arabic v0_48 = 7377 := ⟨rfl, rfl⟩

/-- 39:50 (Pym 43, 2913). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Qaf, .Alif, .Lam, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 43 ∧ verseTotal .Arabic v0_49 = 2913 := ⟨rfl, rfl⟩

/-- 39:51 (Pym 68, 3839). -/
def v0_50 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Alif, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Seen, .Ya, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Mim, .Ain, .Jim, .Zay, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 68 ∧ verseTotal .Arabic v0_50 = 3839 := ⟨rfl, rfl⟩

/-- 39:52 (Pym 59, 3193). -/
def v0_51 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 59 ∧ verseTotal .Arabic v0_51 = 3193 := ⟨rfl, rfl⟩

/-- 39:53 (Pym 85, 6712). -/
def v0_52 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ra, .Fa, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Nun, .Tta, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Dhal, .Nun, .Waw, .Ba],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 85 ∧ verseTotal .Arabic v0_52 = 6712 := ⟨rfl, rfl⟩

/-- 39:54 (Pym 52, 3483). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ya, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 52 ∧ verseTotal .Arabic v0_53 = 3483 := ⟨rfl, rfl⟩

/-- 39:55 (Pym 64, 5706). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Hha, .Seen, .Nun],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 64 ∧ verseTotal .Arabic v0_54 = 5706 := ⟨rfl, rfl⟩

/-- 39:56 (Pym 51, 4107). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ya, .Alif],
    [.Hha, .Seen, .Ra, .Ta, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Fa, .Ra, .Tta, .Ta],
    [.Fa, .Ya],
    [.Jim, .Nun, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 51 ∧ verseTotal .Arabic v0_55 = 4107 := ⟨rfl, rfl⟩

/-- 39:57 (Pym 32, 1987). -/
def v0_56 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Dal, .Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 32 ∧ verseTotal .Arabic v0_56 = 1987 := ⟨rfl, rfl⟩

/-- 39:58 (Pym 42, 2873). -/
def v0_57 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Hha, .Ya, .Nun],
    [.Ta, .Ra, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Ya],
    [.Kaf, .Ra, .Ha],
    [.Fa, .Alif, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 42 ∧ verseTotal .Arabic v0_57 = 2873 := ⟨rfl, rfl⟩

/-- 39:59 (Pym 45, 4250). -/
def v0_58 : VerseOf .Arabic := [
    [.Ba, .Lam, .Ya],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta, .Kaf],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Fa, .Kaf, .Dhal, .Ba, .Ta],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Ta],
    [.Waw, .Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 45 ∧ verseTotal .Arabic v0_58 = 4250 := ⟨rfl, rfl⟩

/-- 39:60 (Pym 65, 4362). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ta, .Ra, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Mim, .Seen, .Waw, .Dal, .Ha],
    [.Alif, .Lam, .Ya, .Seen],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Tha, .Waw, .Ya],
    [.Lam, .Lam, .Mim, .Ta, .Kaf, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 65 ∧ verseTotal .Arabic v0_59 = 4362 := ⟨rfl, rfl⟩

/-- 39:61 (Pym 50, 2516). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Ya, .Nun, .Jim, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ba, .Mim, .Fa, .Alif, .Zay, .Ta, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Mim, .Seen, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 50 ∧ verseTotal .Arabic v0_60 = 2516 := ⟨rfl, rfl⟩

/-- 39:62 (Pym 28, 1712). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Alif, .Lam, .Qaf],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 28 ∧ verseTotal .Arabic v0_61 = 1712 := ⟨rfl, rfl⟩

/-- 39:63 (Pym 57, 4441). -/
def v0_62 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Qaf, .Alif, .Lam, .Ya, .Dal],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 57 ∧ verseTotal .Arabic v0_62 = 4441 := ⟨rfl, rfl⟩

/-- 39:64 (Pym 34, 2414). -/
def v0_63 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Fa, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Alif, .Mim, .Ra, .Waw, .Nun, .Ya],
    [.Alif, .Ain, .Ba, .Dal],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 34 ∧ verseTotal .Arabic v0_63 = 2414 := ⟨rfl, rfl⟩

/-- 39:65 (Pym 62, 4190). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Lam, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Ta],
    [.Lam, .Ya, .Hha, .Ba, .Tta, .Nun],
    [.Ain, .Mim, .Lam, .Kaf],
    [.Waw, .Lam, .Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 62 ∧ verseTotal .Arabic v0_64 = 4190 := ⟨rfl, rfl⟩

/-- 39:66 (Pym 24, 1033). -/
def v0_65 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Ain, .Ba, .Dal],
    [.Waw, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 24 ∧ verseTotal .Arabic v0_65 = 1033 := ⟨rfl, rfl⟩

/-- 39:67 (Pym 86, 6021). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Qaf, .Dal, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Qaf, .Dal, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Qaf, .Ba, .Dad, .Ta, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Mim, .Tta, .Waw, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Mim, .Ya, .Nun, .Ha],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Waw, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 86 ∧ verseTotal .Arabic v0_66 = 6021 := ⟨rfl, rfl⟩

/-- 39:68 (Pym 77, 8290). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Fa, .Sad, .Ain, .Qaf],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Nun, .Fa, .Kha],
    [.Fa, .Ya, .Ha],
    [.Alif, .Kha, .Ra, .Ya],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Qaf, .Ya, .Alif, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 77 ∧ verseTotal .Arabic v0_67 = 8290 := ⟨rfl, rfl⟩

/-- 39:69 (Pym 74, 6646). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Alif, .Shin, .Ra, .Qaf, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Nun, .Waw, .Ra],
    [.Ra, .Ba, .Ha, .Alif],
    [.Waw, .Waw, .Dad, .Ain],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Jim, .Ya, .Alif],
    [.Ba, .Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Dal, .Alif, .Alif],
    [.Waw, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 74 ∧ verseTotal .Arabic v0_68 = 6646 := ⟨rfl, rfl⟩

/-- 39:70 (Pym 32, 1770). -/
def v0_69 : VerseOf .Arabic := [
    [.Waw, .Waw, .Fa, .Ya, .Ta],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Ta],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 32 ∧ verseTotal .Arabic v0_69 = 1770 := ⟨rfl, rfl⟩

/-- 39:71 (Pym 151, 11532). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Seen, .Ya, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Zay, .Mim, .Ra, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Ha, .Alif],
    [.Fa, .Ta, .Hha, .Ta],
    [.Alif, .Ba, .Waw, .Alif, .Ba, .Ha, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Kha, .Zay, .Nun, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Mim],
    [.Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Ra, .Seen, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ya, .Ta, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Nun, .Dhal, .Ra, .Waw, .Nun, .Kaf, .Mim],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Ya, .Waw, .Mim, .Kaf, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Hha, .Qaf, .Ta],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 151 ∧ verseTotal .Arabic v0_70 = 11532 := ⟨rfl, rfl⟩

/-- 39:72 (Pym 45, 3144). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Ya, .Lam],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Ba, .Ya, .Seen],
    [.Mim, .Tha, .Waw, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Kaf, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 45 ∧ verseTotal .Arabic v0_71 = 3144 := ⟨rfl, rfl⟩

/-- 39:73 (Pym 94, 7598). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Seen, .Ya, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Zay, .Mim, .Ra, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Ha, .Alif],
    [.Waw, .Fa, .Ta, .Hha, .Ta],
    [.Alif, .Ba, .Waw, .Alif, .Ba, .Ha, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Kha, .Zay, .Nun, .Ta, .Ha, .Alif],
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Tta, .Ba, .Ta, .Mim],
    [.Fa, .Alif, .Dal, .Kha, .Lam, .Waw, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 94 ∧ verseTotal .Arabic v0_72 = 7598 := ⟨rfl, rfl⟩

/-- 39:74 (Pym 73, 5343). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Sad, .Dal, .Qaf, .Nun, .Alif],
    [.Waw, .Ain, .Dal, .Ha],
    [.Waw, .Alif, .Waw, .Ra, .Tha, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Nun, .Ta, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Hha, .Ya, .Tha],
    [.Nun, .Shin, .Alif, .Alif],
    [.Fa, .Nun, .Ain, .Mim],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Ain, .Alif, .Mim, .Lam, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 73 ∧ verseTotal .Arabic v0_73 = 5343 := ⟨rfl, rfl⟩

/-- 39:75 (Pym 77, 3966). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Hha, .Alif, .Fa, .Ya, .Nun],
    [.Mim, .Nun],
    [.Hha, .Waw, .Lam],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Ya, .Seen, .Ba, .Hha, .Waw, .Nun],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 77 ∧ verseTotal .Arabic v0_74 = 3966 := ⟨rfl, rfl⟩
