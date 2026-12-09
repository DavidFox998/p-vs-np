/-!
# The Tapestry — Quran 058, part 1 of 1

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


/-- 58:1 (Pym 92, 5043). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Qaf, .Dal],
    [.Seen, .Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ta, .Jim, .Alif, .Dal, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Zay, .Waw, .Jim, .Ha, .Alif],
    [.Waw, .Ta, .Shin, .Ta, .Kaf, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Mim, .Ain],
    [.Ta, .Hha, .Alif, .Waw, .Ra, .Kaf, .Mim, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 92 ∧ verseTotal .Arabic v0_0 = 5043 := ⟨rfl, rfl⟩

/-- 58:2 (Pym 103, 6466). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Zah, .Alif, .Ha, .Ra, .Waw, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Seen, .Alif, .Ya, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ha, .Nun],
    [.Alif, .Mim, .Ha, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Mim, .Ha, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Alif, .Ya, .Ya],
    [.Waw, .Lam, .Dal, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Nun, .Kaf, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Zay, .Waw, .Ra, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Fa, .Waw],
    [.Ghain, .Fa, .Waw, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 103 ∧ verseTotal .Arabic v0_1 = 6466 := ⟨rfl, rfl⟩

/-- 58:3 (Pym 90, 8862). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Zah, .Alif, .Ha, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Nun, .Seen, .Alif, .Ya, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ya, .Ain, .Waw, .Dal, .Waw, .Nun],
    [.Lam, .Mim, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Fa, .Ta, .Hha, .Ra, .Ya, .Ra],
    [.Ra, .Qaf, .Ba, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Ta, .Mim, .Alif, .Seen, .Alif],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Ta, .Waw, .Ain, .Zah, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 90 ∧ verseTotal .Arabic v0_2 = 8862 := ⟨rfl, rfl⟩

/-- 58:4 (Pym 115, 7975). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Jim, .Dal],
    [.Fa, .Sad, .Ya, .Alif, .Mim],
    [.Shin, .Ha, .Ra, .Ya, .Nun],
    [.Mim, .Ta, .Ta, .Alif, .Ba, .Ain, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Ta, .Mim, .Alif, .Seen, .Alif],
    [.Fa, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Seen, .Ta, .Tta, .Ain],
    [.Fa, .Alif, .Tta, .Ain, .Alif, .Mim],
    [.Seen, .Ta, .Ya, .Nun],
    [.Mim, .Seen, .Kaf, .Ya, .Nun, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ta, .Lam, .Kaf],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 115 ∧ verseTotal .Arabic v0_3 = 7975 := ⟨rfl, rfl⟩

/-- 58:5 (Pym 81, 5693). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Hha, .Alif, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Kaf, .Ba, .Ta, .Waw, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Kaf, .Ba, .Ta],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 81 ∧ verseTotal .Arabic v0_4 = 5693 := ⟨rfl, rfl⟩

/-- 58:6 (Pym 64, 2420). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Hha, .Sad, .Alif, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Nun, .Seen, .Waw, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 64 ∧ verseTotal .Arabic v0_5 = 2420 := ⟨rfl, rfl⟩

/-- 58:7 (Pym 163, 9213). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Nun, .Jim, .Waw, .Ya],
    [.Tha, .Lam, .Alif, .Tha, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ra, .Alif, .Ba, .Ain, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Kha, .Mim, .Seen, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Seen, .Alif, .Dal, .Seen, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Dal, .Nun, .Ya],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Mim, .Ain, .Ha, .Mim],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Tha, .Mim],
    [.Ya, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 163 ∧ verseTotal .Arabic v0_6 = 9213 := ⟨rfl, rfl⟩

/-- 58:8 (Pym 167, 8614). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Nun, .Ha, .Waw, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Ya],
    [.Tha, .Mim],
    [.Ya, .Ain, .Waw, .Dal, .Waw, .Nun],
    [.Lam, .Mim, .Alif],
    [.Nun, .Ha, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Waw, .Ya, .Ta, .Nun, .Alif, .Jim, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Lam, .Ain, .Dal, .Waw, .Alif, .Nun],
    [.Waw, .Mim, .Ain, .Sad, .Ya, .Ta],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Kaf],
    [.Hha, .Ya, .Waw, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Hha, .Ya, .Kaf],
    [.Ba, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Lam, .Waw, .Lam, .Alif],
    [.Ya, .Ain, .Dhal, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Hha, .Seen, .Ba, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Ya, .Sad, .Lam, .Waw, .Nun, .Ha, .Alif],
    [.Fa, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 167 ∧ verseTotal .Arabic v0_7 = 8614 := ⟨rfl, rfl⟩

/-- 58:9 (Pym 105, 8766). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Nun, .Alif, .Jim, .Ya, .Ta, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ta, .Nun, .Alif, .Jim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Lam, .Ain, .Dal, .Waw, .Alif, .Nun],
    [.Waw, .Mim, .Ain, .Sad, .Ya, .Ta],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Ta, .Nun, .Alif, .Jim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 105 ∧ verseTotal .Arabic v0_8 = 8766 := ⟨rfl, rfl⟩

/-- 58:10 (Pym 82, 4984). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Ya, .Hha, .Zay, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Lam, .Ya, .Seen],
    [.Ba, .Dad, .Alif, .Ra, .Ha, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 82 ∧ verseTotal .Arabic v0_9 = 4984 := ⟨rfl, rfl⟩

/-- 58:11 (Pym 139, 9845). -/
def v0_10 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Seen, .Hha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Jim, .Alif, .Lam, .Seen],
    [.Fa, .Alif, .Fa, .Seen, .Hha, .Waw, .Alif],
    [.Ya, .Fa, .Seen, .Hha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Alif, .Nun, .Shin, .Zay, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Shin, .Zay, .Waw, .Alif],
    [.Ya, .Ra, .Fa, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 139 ∧ verseTotal .Arabic v0_10 = 9845 := ⟨rfl, rfl⟩

/-- 58:12 (Pym 92, 7313). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Nun, .Alif, .Jim, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Qaf, .Dal, .Mim, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Nun, .Jim, .Waw, .Alif, .Kaf, .Mim],
    [.Sad, .Dal, .Qaf, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Tta, .Ha, .Ra],
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Jim, .Dal, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 92 ∧ verseTotal .Arabic v0_11 = 7313 := ⟨rfl, rfl⟩

/-- 58:13 (Pym 115, 7280). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Alif, .Shin, .Fa, .Qaf, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Dal, .Mim, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Nun, .Jim, .Waw, .Alif, .Kaf, .Mim],
    [.Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Fa, .Alif, .Dhal],
    [.Lam, .Mim],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Waw, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 115 ∧ verseTotal .Arabic v0_12 = 7280 := ⟨rfl, rfl⟩

/-- 58:14 (Pym 73, 5834). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ghain, .Dad, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 73 ∧ verseTotal .Arabic v0_13 = 5834 := ⟨rfl, rfl⟩

/-- 58:15 (Pym 40, 1792). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 40 ∧ verseTotal .Arabic v0_14 = 1792 := ⟨rfl, rfl⟩

/-- 58:16 (Pym 43, 3415). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Jim, .Nun, .Ha],
    [.Fa, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 43 ∧ verseTotal .Arabic v0_15 = 3415 := ⟨rfl, rfl⟩

/-- 58:17 (Pym 64, 3712). -/
def v0_16 : VerseOf .Arabic := [
    [.Lam, .Nun],
    [.Ta, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 64 ∧ verseTotal .Arabic v0_16 = 3712 := ⟨rfl, rfl⟩

/-- 58:18 (Pym 73, 3149). -/
def v0_17 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Fa, .Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Lam, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 73 ∧ verseTotal .Arabic v0_17 = 3149 := ⟨rfl, rfl⟩

/-- 58:19 (Pym 72, 4933). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Seen, .Ta, .Hha, .Waw, .Dhal],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Fa, .Alif, .Nun, .Seen, .Alif, .Ha, .Mim],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Hha, .Zay, .Ba],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Hha, .Zay, .Ba],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 72 ∧ verseTotal .Arabic v0_18 = 4933 := ⟨rfl, rfl⟩

/-- 58:20 (Pym 37, 2273). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Hha, .Alif, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Dhal, .Lam, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 37 ∧ verseTotal .Arabic v0_19 = 2273 := ⟨rfl, rfl⟩

/-- 58:21 (Pym 34, 2286). -/
def v0_20 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif, .Ghain, .Lam, .Ba, .Nun],
    [.Alif, .Nun, .Alif],
    [.Waw, .Ra, .Seen, .Lam, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Waw, .Ya],
    [.Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 34 ∧ verseTotal .Arabic v0_20 = 2286 := ⟨rfl, rfl⟩

/-- 58:22 (Pym 221, 12314) — word-decomposed (long verse). -/
def v0_21_w0 : WordOf .Arabic := [.Lam, .Alif]
def v0_21_w1 : WordOf .Arabic := [.Ta, .Jim, .Dal]
def v0_21_w2 : WordOf .Arabic := [.Qaf, .Waw, .Mim, .Alif]
def v0_21_w3 : WordOf .Arabic := [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
def v0_21_w4 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_21_w5 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim]
def v0_21_w6 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ra]
def v0_21_w7 : WordOf .Arabic := [.Ya, .Waw, .Alif, .Dal, .Waw, .Nun]
def v0_21_w8 : WordOf .Arabic := [.Mim, .Nun]
def v0_21_w9 : WordOf .Arabic := [.Hha, .Alif, .Dal]
def v0_21_w10 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_21_w11 : WordOf .Arabic := [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha]
def v0_21_w12 : WordOf .Arabic := [.Waw, .Lam, .Waw]
def v0_21_w13 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Waw, .Alif]
def v0_21_w14 : WordOf .Arabic := [.Alif, .Ba, .Alif, .Alif, .Ha, .Mim]
def v0_21_w15 : WordOf .Arabic := [.Alif, .Waw]
def v0_21_w16 : WordOf .Arabic := [.Alif, .Ba, .Nun, .Alif, .Alif, .Ha, .Mim]
def v0_21_w17 : WordOf .Arabic := [.Alif, .Waw]
def v0_21_w18 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Mim]
def v0_21_w19 : WordOf .Arabic := [.Alif, .Waw]
def v0_21_w20 : WordOf .Arabic := [.Ain, .Shin, .Ya, .Ra, .Ta, .Ha, .Mim]
def v0_21_w21 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_21_w22 : WordOf .Arabic := [.Kaf, .Ta, .Ba]
def v0_21_w23 : WordOf .Arabic := [.Fa, .Ya]
def v0_21_w24 : WordOf .Arabic := [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim]
def v0_21_w25 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun]
def v0_21_w26 : WordOf .Arabic := [.Waw, .Alif, .Ya, .Dal, .Ha, .Mim]
def v0_21_w27 : WordOf .Arabic := [.Ba, .Ra, .Waw, .Hha]
def v0_21_w28 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_21_w29 : WordOf .Arabic := [.Waw, .Ya, .Dal, .Kha, .Lam, .Ha, .Mim]
def v0_21_w30 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Ta]
def v0_21_w31 : WordOf .Arabic := [.Ta, .Jim, .Ra, .Ya]
def v0_21_w32 : WordOf .Arabic := [.Mim, .Nun]
def v0_21_w33 : WordOf .Arabic := [.Ta, .Hha, .Ta, .Ha, .Alif]
def v0_21_w34 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra]
def v0_21_w35 : WordOf .Arabic := [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun]
def v0_21_w36 : WordOf .Arabic := [.Fa, .Ya, .Ha, .Alif]
def v0_21_w37 : WordOf .Arabic := [.Ra, .Dad, .Ya]
def v0_21_w38 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_21_w39 : WordOf .Arabic := [.Ain, .Nun, .Ha, .Mim]
def v0_21_w40 : WordOf .Arabic := [.Waw, .Ra, .Dad, .Waw, .Alif]
def v0_21_w41 : WordOf .Arabic := [.Ain, .Nun, .Ha]
def v0_21_w42 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_21_w43 : WordOf .Arabic := [.Hha, .Zay, .Ba]
def v0_21_w44 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_21_w45 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_21_w46 : WordOf .Arabic := [.Alif, .Nun]
def v0_21_w47 : WordOf .Arabic := [.Hha, .Zay, .Ba]
def v0_21_w48 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_21_w49 : WordOf .Arabic := [.Ha, .Mim]
def v0_21_w50 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
def v0_21 : VerseOf .Arabic := [v0_21_w0, v0_21_w1, v0_21_w2, v0_21_w3, v0_21_w4, v0_21_w5, v0_21_w6, v0_21_w7, v0_21_w8, v0_21_w9, v0_21_w10, v0_21_w11, v0_21_w12, v0_21_w13, v0_21_w14, v0_21_w15, v0_21_w16, v0_21_w17, v0_21_w18, v0_21_w19, v0_21_w20, v0_21_w21, v0_21_w22, v0_21_w23, v0_21_w24, v0_21_w25, v0_21_w26, v0_21_w27, v0_21_w28, v0_21_w29, v0_21_w30, v0_21_w31, v0_21_w32, v0_21_w33, v0_21_w34, v0_21_w35, v0_21_w36, v0_21_w37, v0_21_w38, v0_21_w39, v0_21_w40, v0_21_w41, v0_21_w42, v0_21_w43, v0_21_w44, v0_21_w45, v0_21_w46, v0_21_w47, v0_21_w48, v0_21_w49, v0_21_w50]
theorem v0_21_pair : verseCount .Arabic v0_21 = 221 ∧ verseTotal .Arabic v0_21 = 12314 := ⟨rfl, rfl⟩
