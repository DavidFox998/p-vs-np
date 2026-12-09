/-!
# The Tapestry — Quran 040, part 1 of 1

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


/-- 40:1 (Pym 21, 834). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Hha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 834 := ⟨rfl, rfl⟩

/-- 40:2 (Pym 29, 1413). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 29 ∧ verseTotal .Arabic v0_1 = 1413 := ⟨rfl, rfl⟩

/-- 40:3 (Pym 56, 4477). -/
def v0_2 : VerseOf .Arabic := [
    [.Ghain, .Alif, .Fa, .Ra],
    [.Alif, .Lam, .Dhal, .Nun, .Ba],
    [.Waw, .Qaf, .Alif, .Ba, .Lam],
    [.Alif, .Lam, .Ta, .Waw, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Tta, .Waw, .Lam],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 56 ∧ verseTotal .Arabic v0_2 = 4477 := ⟨rfl, rfl⟩

/-- 40:4 (Pym 52, 4063). -/
def v0_3 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Jim, .Alif, .Dal, .Lam],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ya, .Ghain, .Ra, .Ra, .Kaf],
    [.Ta, .Qaf, .Lam, .Ba, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Dal]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 52 ∧ verseTotal .Arabic v0_3 = 4063 := ⟨rfl, rfl⟩

/-- 40:5 (Pym 98, 7409). -/
def v0_4 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Waw, .Ha, .Mim, .Ta],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Ba, .Ra, .Seen, .Waw, .Lam, .Ha, .Mim],
    [.Lam, .Ya, .Alif, .Kha, .Dhal, .Waw, .Ha],
    [.Waw, .Jim, .Alif, .Dal, .Lam, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Lam, .Ya, .Dal, .Hha, .Dad, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 98 ∧ verseTotal .Arabic v0_4 = 7409 := ⟨rfl, rfl⟩

/-- 40:6 (Pym 42, 3684). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Hha, .Qaf, .Ta],
    [.Kaf, .Lam, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 42 ∧ verseTotal .Arabic v0_5 = 3684 := ⟨rfl, rfl⟩

/-- 40:7 (Pym 128, 10788). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Hha, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Waw, .Mim, .Nun],
    [.Hha, .Waw, .Lam, .Ha],
    [.Ya, .Seen, .Ba, .Hha, .Waw, .Nun],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Ya, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Seen, .Ain, .Ta],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Waw, .Ain, .Lam, .Mim, .Alif],
    [.Fa, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Seen, .Ba, .Ya, .Lam, .Kaf],
    [.Waw, .Qaf, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 128 ∧ verseTotal .Arabic v0_6 = 10788 := ⟨rfl, rfl⟩

/-- 40:8 (Pym 76, 5043). -/
def v0_7 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Alif, .Lam, .Ta, .Ya],
    [.Waw, .Ain, .Dal, .Ta, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Sad, .Lam, .Hha],
    [.Mim, .Nun],
    [.Alif, .Ba, .Alif, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Waw, .Dhal, .Ra, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 76 ∧ verseTotal .Arabic v0_7 = 5043 := ⟨rfl, rfl⟩

/-- 40:9 (Pym 53, 5316). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Waw, .Mim, .Nun],
    [.Ta, .Qaf],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Fa, .Qaf, .Dal],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 53 ∧ verseTotal .Arabic v0_8 = 5316 := ⟨rfl, rfl⟩

/-- 40:10 (Pym 67, 5311). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Nun, .Alif, .Dal, .Waw, .Nun],
    [.Lam, .Mim, .Qaf, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Mim, .Nun],
    [.Mim, .Qaf, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Fa, .Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 67 ∧ verseTotal .Arabic v0_9 = 5311 := ⟨rfl, rfl⟩

/-- 40:11 (Pym 65, 6241). -/
def v0_10 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Mim, .Ta, .Nun, .Alif],
    [.Alif, .Tha, .Nun, .Ta, .Ya, .Nun],
    [.Waw, .Alif, .Hha, .Ya, .Ya, .Ta, .Nun, .Alif],
    [.Alif, .Tha, .Nun, .Ta, .Ya, .Nun],
    [.Fa, .Alif, .Ain, .Ta, .Ra, .Fa, .Nun, .Alif],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Nun, .Alif],
    [.Fa, .Ha, .Lam],
    [.Alif, .Lam, .Ya],
    [.Kha, .Ra, .Waw, .Jim],
    [.Mim, .Nun],
    [.Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 65 ∧ verseTotal .Arabic v0_10 = 6241 := ⟨rfl, rfl⟩

/-- 40:12 (Pym 62, 4208). -/
def v0_11 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Ba, .Alif, .Nun, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Ain, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Hha, .Dal, .Ha],
    [.Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 62 ∧ verseTotal .Arabic v0_11 = 4208 := ⟨rfl, rfl⟩

/-- 40:13 (Pym 53, 3744). -/
def v0_12 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Ya, .Nun, .Zay, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ya, .Nun, .Ya, .Ba]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 53 ∧ verseTotal .Arabic v0_12 = 3744 := ⟨rfl, rfl⟩

/-- 40:14 (Pym 37, 1833). -/
def v0_13 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 37 ∧ verseTotal .Arabic v0_13 = 1833 := ⟨rfl, rfl⟩

/-- 40:15 (Pym 63, 5329). -/
def v0_14 : VerseOf .Arabic := [
    [.Ra, .Fa, .Ya, .Ain],
    [.Alif, .Lam, .Dal, .Ra, .Jim, .Alif, .Ta],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Ya, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Ra, .Waw, .Hha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Lam, .Ya, .Nun, .Dhal, .Ra],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ta, .Lam, .Alif, .Qaf]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 63 ∧ verseTotal .Arabic v0_14 = 5329 := ⟨rfl, rfl⟩

/-- 40:16 (Pym 59, 2500). -/
def v0_15 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ha, .Mim],
    [.Ba, .Alif, .Ra, .Zay, .Waw, .Nun],
    [.Lam, .Alif],
    [.Ya, .Kha, .Fa, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Shin, .Ya, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Waw, .Alif, .Hha, .Dal],
    [.Alif, .Lam, .Qaf, .Ha, .Alif, .Ra]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 59 ∧ verseTotal .Arabic v0_15 = 2500 := ⟨rfl, rfl⟩

/-- 40:17 (Pym 47, 2919). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ta, .Jim, .Zay, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Lam, .Alif],
    [.Zah, .Lam, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 47 ∧ verseTotal .Arabic v0_16 = 2919 := ⟨rfl, rfl⟩

/-- 40:18 (Pym 67, 5317). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Dhal, .Ra, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Zay, .Fa, .Ha],
    [.Alif, .Dhal],
    [.Alif, .Lam, .Qaf, .Lam, .Waw, .Ba],
    [.Lam, .Dal, .Ya],
    [.Alif, .Lam, .Hha, .Nun, .Alif, .Jim, .Ra],
    [.Kaf, .Alif, .Zah, .Mim, .Ya, .Nun],
    [.Mim, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Hha, .Mim, .Ya, .Mim],
    [.Waw, .Lam, .Alif],
    [.Shin, .Fa, .Ya, .Ain],
    [.Ya, .Tta, .Alif, .Ain]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 67 ∧ verseTotal .Arabic v0_17 = 5317 := ⟨rfl, rfl⟩

/-- 40:19 (Pym 28, 2446). -/
def v0_18 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim],
    [.Kha, .Alif, .Ya, .Nun, .Ha],
    [.Alif, .Lam, .Alif, .Ain, .Ya, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Kha, .Fa, .Ya],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 28 ∧ verseTotal .Arabic v0_18 = 2446 := ⟨rfl, rfl⟩

/-- 40:20 (Pym 62, 4207). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Qaf, .Dad, .Ya],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Dad, .Waw, .Nun],
    [.Ba, .Shin, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 62 ∧ verseTotal .Arabic v0_19 = 4207 := ⟨rfl, rfl⟩

/-- 40:21 (Pym 119, 9576). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ha, .Mim],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Tha, .Alif, .Ra, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Alif, .Qaf]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 119 ∧ verseTotal .Arabic v0_20 = 9576 := ⟨rfl, rfl⟩

/-- 40:22 (Pym 63, 5579). -/
def v0_21 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Qaf, .Waw, .Ya],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 63 ∧ verseTotal .Arabic v0_21 = 5579 := ⟨rfl, rfl⟩

/-- 40:23 (Pym 31, 1321). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 31 ∧ verseTotal .Arabic v0_22 = 1321 := ⟨rfl, rfl⟩

/-- 40:24 (Pym 34, 2123). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Ha, .Alif, .Mim, .Alif, .Nun],
    [.Waw, .Qaf, .Alif, .Ra, .Waw, .Nun],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Alif, .Hha, .Ra],
    [.Kaf, .Dhal, .Alif, .Ba]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 34 ∧ verseTotal .Arabic v0_23 = 2123 := ⟨rfl, rfl⟩

/-- 40:25 (Pym 87, 4447). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Nun, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Waw, .Alif, .Seen, .Ta, .Hha, .Ya, .Waw, .Alif],
    [.Nun, .Seen, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Ya, .Dal],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 87 ∧ verseTotal .Arabic v0_24 = 4447 := ⟨rfl, rfl⟩

/-- 40:26 (Pym 69, 5918). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Dhal, .Ra, .Waw, .Nun, .Ya],
    [.Alif, .Qaf, .Ta, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Lam, .Ya, .Dal, .Ain],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Ba, .Dal, .Lam],
    [.Dal, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Alif, .Nun],
    [.Ya, .Zah, .Ha, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Fa, .Seen, .Alif, .Dal]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 69 ∧ verseTotal .Arabic v0_25 = 5918 := ⟨rfl, rfl⟩

/-- 40:27 (Pym 48, 3065). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Ya],
    [.Ain, .Dhal, .Ta],
    [.Ba, .Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Ta, .Kaf, .Ba, .Ra],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 48 ∧ verseTotal .Arabic v0_26 = 3065 := ⟨rfl, rfl⟩

/-- 40:28 (Pym 146, 9645). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ra, .Jim, .Lam],
    [.Mim, .Waw, .Mim, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ya, .Kaf, .Ta, .Mim],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha],
    [.Alif, .Ta, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Ra, .Jim, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Ra, .Ba, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf],
    [.Kaf, .Alif, .Dhal, .Ba, .Alif],
    [.Fa, .Ain, .Lam, .Ya, .Ha],
    [.Kaf, .Dhal, .Ba, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf],
    [.Sad, .Alif, .Dal, .Qaf, .Alif],
    [.Ya, .Sad, .Ba, .Kaf, .Mim],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ain, .Dal, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ha, .Waw],
    [.Mim, .Seen, .Ra, .Fa],
    [.Kaf, .Dhal, .Alif, .Ba]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 146 ∧ verseTotal .Arabic v0_27 = 9645 := ⟨rfl, rfl⟩

/-- 40:29 (Pym 101, 5570). -/
def v0_28 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Zah, .Alif, .Ha, .Ra, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Mim, .Nun],
    [.Ya, .Nun, .Sad, .Ra, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Alif, .Seen],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ra, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ha, .Dal, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Ra, .Shin, .Alif, .Dal]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 101 ∧ verseTotal .Arabic v0_28 = 5570 := ⟨rfl, rfl⟩

/-- 40:30 (Pym 41, 2715). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Mim, .Nun],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Tha, .Lam],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Hha, .Zay, .Alif, .Ba]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 41 ∧ verseTotal .Arabic v0_29 = 2715 := ⟨rfl, rfl⟩

/-- 40:31 (Pym 55, 3877). -/
def v0_30 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Dal, .Alif, .Ba],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Ain, .Alif, .Dal],
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Ya, .Dal],
    [.Zah, .Lam, .Mim, .Alif],
    [.Lam, .Lam, .Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 55 ∧ verseTotal .Arabic v0_30 = 3877 := ⟨rfl, rfl⟩

/-- 40:32 (Pym 27, 1618). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ta, .Nun, .Alif, .Dal]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 27 ∧ verseTotal .Arabic v0_31 = 1618 := ⟨rfl, rfl⟩

/-- 40:33 (Pym 52, 2720). -/
def v0_32 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Dal, .Ba, .Ra, .Ya, .Nun],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ain, .Alif, .Sad, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ha, .Alif, .Dal]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 52 ∧ verseTotal .Arabic v0_32 = 2720 := ⟨rfl, rfl⟩

/-- 40:34 (Pym 105, 7981). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ya, .Waw, .Seen, .Fa],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Mim, .Alif],
    [.Zay, .Lam, .Ta, .Mim],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Lam, .Kaf],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Lam, .Nun],
    [.Ya, .Ba, .Ain, .Tha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ha, .Waw],
    [.Mim, .Seen, .Ra, .Fa],
    [.Mim, .Ra, .Ta, .Alif, .Ba]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 105 ∧ verseTotal .Arabic v0_33 = 7981 := ⟨rfl, rfl⟩

/-- 40:35 (Pym 93, 7331). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Kaf, .Ba, .Ra],
    [.Mim, .Qaf, .Ta, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Nun, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Tta, .Ba, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Qaf, .Lam, .Ba],
    [.Mim, .Ta, .Kaf, .Ba, .Ra],
    [.Jim, .Ba, .Alif, .Ra]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 93 ∧ verseTotal .Arabic v0_34 = 7331 := ⟨rfl, rfl⟩

/-- 40:36 (Pym 40, 2313). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ya, .Alif],
    [.Ha, .Alif, .Mim, .Alif, .Nun],
    [.Alif, .Ba, .Nun],
    [.Lam, .Ya],
    [.Sad, .Ra, .Hha, .Alif],
    [.Lam, .Ain, .Lam, .Ya],
    [.Alif, .Ba, .Lam, .Ghain],
    [.Alif, .Lam, .Alif, .Seen, .Ba, .Alif, .Ba]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 40 ∧ verseTotal .Arabic v0_35 = 2313 := ⟨rfl, rfl⟩

/-- 40:37 (Pym 94, 5623). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Seen, .Ba, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Fa, .Alif, .Tta, .Lam, .Ain],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Alif, .Nun, .Ya],
    [.Lam, .Alif, .Zah, .Nun, .Ha],
    [.Kaf, .Alif, .Dhal, .Ba, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Zay, .Ya, .Nun],
    [.Lam, .Fa, .Ra, .Ain, .Waw, .Nun],
    [.Seen, .Waw, .Alif],
    [.Ain, .Mim, .Lam, .Ha],
    [.Waw, .Sad, .Dal],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Ya, .Dal],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Ta, .Ba, .Alif, .Ba]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 94 ∧ verseTotal .Arabic v0_36 = 5623 := ⟨rfl, rfl⟩

/-- 40:38 (Pym 37, 2363). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Mim, .Nun],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Ha, .Dal, .Kaf, .Mim],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Ra, .Shin, .Alif, .Dal]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 37 ∧ verseTotal .Arabic v0_37 = 2363 := ⟨rfl, rfl⟩

/-- 40:39 (Pym 48, 3267). -/
def v0_38 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Mim, .Ta, .Alif, .Ain],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Ya],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Ra]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 48 ∧ verseTotal .Arabic v0_38 = 3267 := ⟨rfl, rfl⟩

/-- 40:40 (Pym 88, 5849). -/
def v0_39 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Seen, .Ya, .Ya, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Alif],
    [.Mim, .Tha, .Lam, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Waw],
    [.Alif, .Nun, .Tha, .Ya],
    [.Waw, .Ha, .Waw],
    [.Mim, .Waw, .Mim, .Nun],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ya, .Ra, .Zay, .Qaf, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 88 ∧ verseTotal .Arabic v0_39 = 5849 := ⟨rfl, rfl⟩

/-- 40:41 (Pym 41, 1435). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Alif],
    [.Lam, .Ya],
    [.Alif, .Dal, .Ain, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Jim, .Alif, .Ha],
    [.Waw, .Ta, .Dal, .Ain, .Waw, .Nun, .Nun, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 41 ∧ verseTotal .Arabic v0_40 = 1435 := ⟨rfl, rfl⟩

/-- 40:42 (Pym 61, 3528). -/
def v0_41 : VerseOf .Arabic := [
    [.Ta, .Dal, .Ain, .Waw, .Nun, .Nun, .Ya],
    [.Lam, .Alif, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Shin, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ya],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Dal, .Ain, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ghain, .Fa, .Alif, .Ra]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 61 ∧ verseTotal .Arabic v0_41 = 3528 := ⟨rfl, rfl⟩

/-- 40:43 (Pym 86, 3788). -/
def v0_42 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Jim, .Ra, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun, .Nun, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha],
    [.Dal, .Ain, .Waw, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Nun],
    [.Mim, .Ra, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun],
    [.Ha, .Mim],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 86 ∧ verseTotal .Arabic v0_42 = 3788 := ⟨rfl, rfl⟩

/-- 40:44 (Pym 50, 3564). -/
def v0_43 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Fa, .Waw, .Dad],
    [.Alif, .Mim, .Ra, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Sad, .Ya, .Ra],
    [.Ba, .Alif, .Lam, .Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 50 ∧ verseTotal .Arabic v0_43 = 3564 := ⟨rfl, rfl⟩

/-- 40:45 (Pym 42, 2472). -/
def v0_44 : VerseOf .Arabic := [
    [.Fa, .Waw, .Qaf, .Alif, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ya, .Ya, .Alif, .Ta],
    [.Mim, .Alif],
    [.Mim, .Kaf, .Ra, .Waw, .Alif],
    [.Waw, .Hha, .Alif, .Qaf],
    [.Ba, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 42 ∧ verseTotal .Arabic v0_44 = 2472 := ⟨rfl, rfl⟩

/-- 40:46 (Pym 61, 5895). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ya, .Ain, .Ra, .Dad, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Ghain, .Dal, .Waw, .Alif],
    [.Waw, .Ain, .Shin, .Ya, .Alif],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Shin, .Dal],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 61 ∧ verseTotal .Arabic v0_45 = 5895 := ⟨rfl, rfl⟩

/-- 40:47 (Pym 82, 7360). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ya, .Ta, .Hha, .Alif, .Jim, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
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
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 82 ∧ verseTotal .Arabic v0_46 = 7360 := ⟨rfl, rfl⟩

/-- 40:48 (Pym 45, 2269). -/
def v0_47 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal],
    [.Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 45 ∧ verseTotal .Arabic v0_47 = 2269 := ⟨rfl, rfl⟩

/-- 40:49 (Pym 53, 4276). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Lam, .Kha, .Zay, .Nun, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ya, .Kha, .Fa, .Fa],
    [.Ain, .Nun, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 53 ∧ verseTotal .Arabic v0_48 = 4276 := ⟨rfl, rfl⟩

/-- 40:50 (Pym 73, 4330). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ta, .Kaf],
    [.Ta, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ra, .Seen, .Lam, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Dal, .Ain, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Dal, .Ain, .Alif, .Alif],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 73 ∧ verseTotal .Arabic v0_49 = 4330 := ⟨rfl, rfl⟩

/-- 40:51 (Pym 53, 2509). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Lam, .Nun, .Nun, .Sad, .Ra],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Shin, .Ha, .Alif, .Dal]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 53 ∧ verseTotal .Arabic v0_50 = 2509 := ⟨rfl, rfl⟩

/-- 40:52 (Pym 46, 3465). -/
def v0_51 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Ain, .Dhal, .Ra, .Ta, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ain, .Nun, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Dal, .Alif, .Ra]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 46 ∧ verseTotal .Arabic v0_51 = 3465 := ⟨rfl, rfl⟩

/-- 40:53 (Pym 41, 2360). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Alif, .Waw, .Ra, .Tha, .Nun, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 41 ∧ verseTotal .Arabic v0_52 = 2360 := ⟨rfl, rfl⟩

/-- 40:54 (Pym 20, 1099). -/
def v0_53 : VerseOf .Arabic := [
    [.Ha, .Dal, .Ya],
    [.Waw, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 20 ∧ verseTotal .Arabic v0_53 = 1099 := ⟨rfl, rfl⟩

/-- 40:55 (Pym 53, 4253). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Dhal, .Nun, .Ba, .Kaf],
    [.Waw, .Seen, .Ba, .Hha],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Alif, .Lam, .Ain, .Shin, .Ya],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Kaf, .Alif, .Ra]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 53 ∧ verseTotal .Arabic v0_54 = 4253 := ⟨rfl, rfl⟩

/-- 40:56 (Pym 93, 7189). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Ba, .Ra],
    [.Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Ba, .Alif, .Lam, .Ghain, .Ya, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Ain, .Dhal],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 93 ∧ verseTotal .Arabic v0_55 = 7189 := ⟨rfl, rfl⟩

/-- 40:57 (Pym 53, 4728). -/
def v0_56 : VerseOf .Arabic := [
    [.Lam, .Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 53 ∧ verseTotal .Arabic v0_56 = 4728 := ⟨rfl, rfl⟩

/-- 40:58 (Pym 69, 4800). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Ba, .Sad, .Ya, .Ra],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 69 ∧ verseTotal .Arabic v0_57 = 4800 := ⟨rfl, rfl⟩

/-- 40:59 (Pym 43, 2165). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Lam, .Alif, .Ta, .Ya, .Ha],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 43 ∧ verseTotal .Arabic v0_58 = 2165 := ⟨rfl, rfl⟩

/-- 40:60 (Pym 62, 5016). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Dal, .Ain, .Waw, .Nun, .Ya],
    [.Alif, .Seen, .Ta, .Jim, .Ba],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun],
    [.Ain, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ta, .Ya],
    [.Seen, .Ya, .Dal, .Kha, .Lam, .Waw, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Dal, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 62 ∧ verseTotal .Arabic v0_59 = 5016 := ⟨rfl, rfl⟩

/-- 40:61 (Pym 82, 5990). -/
def v0_60 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Lam, .Ta, .Seen, .Kaf, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Ba, .Sad, .Ra, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Dhal, .Waw],
    [.Fa, .Dad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 82 ∧ verseTotal .Arabic v0_60 = 5990 := ⟨rfl, rfl⟩

/-- 40:62 (Pym 41, 3023). -/
def v0_61 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Kha, .Alif, .Lam, .Qaf],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ta, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 41 ∧ verseTotal .Arabic v0_61 = 3023 := ⟨rfl, rfl⟩

/-- 40:63 (Pym 33, 2316). -/
def v0_62 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Fa, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Hha, .Dal, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 33 ∧ verseTotal .Arabic v0_62 = 2316 := ⟨rfl, rfl⟩

/-- 40:64 (Pym 98, 6881). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Ra, .Alif, .Ra, .Alif],
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Nun, .Alif, .Alif],
    [.Waw, .Sad, .Waw, .Ra, .Kaf, .Mim],
    [.Fa, .Alif, .Hha, .Seen, .Nun],
    [.Sad, .Waw, .Ra, .Kaf, .Mim],
    [.Waw, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 98 ∧ verseTotal .Arabic v0_63 = 6881 := ⟨rfl, rfl⟩

/-- 40:65 (Pym 53, 1868). -/
def v0_64 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Ya],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Fa, .Alif, .Dal, .Ain, .Waw, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 53 ∧ verseTotal .Arabic v0_64 = 1868 := ⟨rfl, rfl⟩

/-- 40:66 (Pym 76, 4546). -/
def v0_65 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Nun, .Ha, .Ya, .Ta],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Nun, .Ya],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ya],
    [.Waw, .Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Seen, .Lam, .Mim],
    [.Lam, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 76 ∧ verseTotal .Arabic v0_65 = 4546 := ⟨rfl, rfl⟩

/-- 40:67 (Pym 118, 13207). -/
def v0_66 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ta, .Ra, .Alif, .Ba],
    [.Tha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Tha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Lam, .Qaf, .Ha],
    [.Tha, .Mim],
    [.Ya, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Tta, .Fa, .Lam, .Alif],
    [.Tha, .Mim],
    [.Lam, .Ta, .Ba, .Lam, .Ghain, .Waw, .Alif],
    [.Alif, .Shin, .Dal, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Lam, .Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Shin, .Ya, .Waw, .Kha, .Alif],
    [.Waw, .Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ta, .Waw, .Fa, .Ya],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Ta, .Ba, .Lam, .Ghain, .Waw, .Alif],
    [.Alif, .Jim, .Lam, .Alif],
    [.Mim, .Seen, .Mim, .Ya],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 118 ∧ verseTotal .Arabic v0_66 = 13207 := ⟨rfl, rfl⟩

/-- 40:68 (Pym 44, 3779). -/
def v0_67 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Mim, .Ra, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Ha],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 44 ∧ verseTotal .Arabic v0_67 = 3779 := ⟨rfl, rfl⟩

/-- 40:69 (Pym 39, 2672). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Ya, .Sad, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 39 ∧ verseTotal .Arabic v0_68 = 2672 := ⟨rfl, rfl⟩

/-- 40:70 (Pym 44, 3147). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Ba, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ba, .Ha],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 44 ∧ verseTotal .Arabic v0_69 = 3147 := ⟨rfl, rfl⟩

/-- 40:71 (Pym 32, 2505). -/
def v0_70 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Alif, .Lam, .Alif, .Ghain, .Lam, .Alif, .Lam],
    [.Fa, .Ya],
    [.Alif, .Ain, .Nun, .Alif, .Qaf, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Seen, .Lam, .Alif, .Seen, .Lam],
    [.Ya, .Seen, .Hha, .Ba, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 32 ∧ verseTotal .Arabic v0_70 = 2505 := ⟨rfl, rfl⟩

/-- 40:72 (Pym 23, 1460). -/
def v0_71 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Mim],
    [.Tha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ya, .Seen, .Jim, .Ra, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 23 ∧ verseTotal .Arabic v0_71 = 1460 := ⟨rfl, rfl⟩

/-- 40:73 (Pym 23, 2343). -/
def v0_72 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 23 ∧ verseTotal .Arabic v0_72 = 2343 := ⟨rfl, rfl⟩

/-- 40:74 (Pym 60, 4275). -/
def v0_73 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Dad, .Lam, .Waw, .Alif],
    [.Ain, .Nun, .Alif],
    [.Ba, .Lam],
    [.Lam, .Mim],
    [.Nun, .Kaf, .Nun],
    [.Nun, .Dal, .Ain, .Waw],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Shin, .Ya, .Ya, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 60 ∧ verseTotal .Arabic v0_73 = 4275 := ⟨rfl, rfl⟩

/-- 40:75 (Pym 46, 5823). -/
def v0_74 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Fa, .Ra, .Hha, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Mim, .Ra, .Hha, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 46 ∧ verseTotal .Arabic v0_74 = 5823 := ⟨rfl, rfl⟩

/-- 40:76 (Pym 42, 3004). -/
def v0_75 : VerseOf .Arabic := [
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Ba, .Ya, .Seen],
    [.Mim, .Tha, .Waw, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Kaf, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 42 ∧ verseTotal .Arabic v0_75 = 3004 := ⟨rfl, rfl⟩

/-- 40:77 (Pym 58, 4046). -/
def v0_76 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Fa, .Alif, .Mim, .Alif],
    [.Nun, .Ra, .Ya, .Nun, .Kaf],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Waw],
    [.Nun, .Ta, .Waw, .Fa, .Ya, .Nun, .Kaf],
    [.Fa, .Alif, .Lam, .Ya, .Nun, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 58 ∧ verseTotal .Arabic v0_76 = 4046 := ⟨rfl, rfl⟩

/-- 40:78 (Pym 123, 7532). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ra, .Seen, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Sad, .Sad, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Lam, .Mim],
    [.Nun, .Qaf, .Sad, .Sad],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ba, .Alif, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dad, .Ya],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Kha, .Seen, .Ra],
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Ba, .Tta, .Lam, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 123 ∧ verseTotal .Arabic v0_77 = 7532 := ⟨rfl, rfl⟩

/-- 40:79 (Pym 43, 2557). -/
def v0_78 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Lam, .Ta, .Ra, .Kaf, .Ba, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 43 ∧ verseTotal .Arabic v0_78 = 2557 := ⟨rfl, rfl⟩

/-- 40:80 (Pym 59, 3424). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun, .Alif, .Fa, .Ain],
    [.Waw, .Lam, .Ta, .Ba, .Lam, .Ghain, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Hha, .Alif, .Jim, .Ha],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Kaf, .Mim],
    [.Waw, .Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Ta, .Hha, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 59 ∧ verseTotal .Arabic v0_79 = 3424 := ⟨rfl, rfl⟩

/-- 40:81 (Pym 28, 1998). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Fa, .Alif, .Ya],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Nun, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 28 ∧ verseTotal .Arabic v0_80 = 1998 := ⟨rfl, rfl⟩

/-- 40:82 (Pym 104, 9025). -/
def v0_81 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Shin, .Dal],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Tha, .Alif, .Ra, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 104 ∧ verseTotal .Arabic v0_81 = 9025 := ⟨rfl, rfl⟩

/-- 40:83 (Pym 67, 3036). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ain, .Nun, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Waw, .Hha, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 67 ∧ verseTotal .Arabic v0_82 = 3036 := ⟨rfl, rfl⟩

/-- 40:84 (Pym 51, 1892). -/
def v0_83 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Hha, .Dal, .Ha],
    [.Waw, .Kaf, .Fa, .Ra, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ba, .Ha],
    [.Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 51 ∧ verseTotal .Arabic v0_83 = 1892 := ⟨rfl, rfl⟩

/-- 40:85 (Pym 70, 4658). -/
def v0_84 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim],
    [.Ya, .Kaf],
    [.Ya, .Nun, .Fa, .Ain, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Seen, .Nun, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Fa, .Ya],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Kha, .Seen, .Ra],
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 70 ∧ verseTotal .Arabic v0_84 = 4658 := ⟨rfl, rfl⟩
