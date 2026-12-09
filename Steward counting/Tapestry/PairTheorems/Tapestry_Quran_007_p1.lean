/-!
# The Tapestry — Quran 007, part 1 of 1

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


/-- 7:1 (Pym 23, 947). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim, .Sad]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 23 ∧ verseTotal .Arabic v0_0 = 947 := ⟨rfl, rfl⟩

/-- 7:2 (Pym 50, 4052). -/
def v0_1 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Ya, .Kaf, .Nun],
    [.Fa, .Ya],
    [.Sad, .Dal, .Ra, .Kaf],
    [.Hha, .Ra, .Jim],
    [.Mim, .Nun, .Ha],
    [.Lam, .Ta, .Nun, .Dhal, .Ra],
    [.Ba, .Ha],
    [.Waw, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 50 ∧ verseTotal .Arabic v0_1 = 4052 := ⟨rfl, rfl⟩

/-- 7:3 (Pym 57, 3770). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 57 ∧ verseTotal .Arabic v0_2 = 3770 := ⟨rfl, rfl⟩

/-- 7:4 (Pym 43, 1452). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Alif],
    [.Fa, .Jim, .Alif, .Alif, .Ha, .Alif],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Ba, .Ya, .Alif, .Ta, .Alif],
    [.Alif, .Waw],
    [.Ha, .Mim],
    [.Qaf, .Alif, .Ya, .Lam, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 43 ∧ verseTotal .Arabic v0_3 = 1452 := ⟨rfl, rfl⟩

/-- 7:5 (Pym 46, 2558). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Dal, .Ain, .Waw, .Alif, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 46 ∧ verseTotal .Arabic v0_4 = 2558 := ⟨rfl, rfl⟩

/-- 7:6 (Pym 36, 2117). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Lam, .Nun, .Seen, .Alif, .Lam, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Nun, .Seen, .Alif, .Lam, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 36 ∧ verseTotal .Arabic v0_5 = 2117 := ⟨rfl, rfl⟩

/-- 7:7 (Pym 27, 1888). -/
def v0_6 : VerseOf .Arabic := [
    [.Fa, .Lam, .Nun, .Qaf, .Sad, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Ain, .Lam, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ghain, .Alif, .Ya, .Ba, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 27 ∧ verseTotal .Arabic v0_6 = 1888 := ⟨rfl, rfl⟩

/-- 7:8 (Pym 45, 2761). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Waw, .Zay, .Nun],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Mim, .Nun],
    [.Tha, .Qaf, .Lam, .Ta],
    [.Mim, .Waw, .Alif, .Zay, .Ya, .Nun, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 45 ∧ verseTotal .Arabic v0_7 = 2761 := ⟨rfl, rfl⟩

/-- 7:9 (Pym 56, 4958). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Kha, .Fa, .Ta],
    [.Mim, .Waw, .Alif, .Zay, .Ya, .Nun, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 56 ∧ verseTotal .Arabic v0_8 = 4958 := ⟨rfl, rfl⟩

/-- 7:10 (Pym 48, 3388). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Mim, .Kaf, .Nun, .Alif, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Ain, .Alif, .Ya, .Shin],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 48 ∧ verseTotal .Arabic v0_9 = 3388 := ⟨rfl, rfl⟩

/-- 7:11 (Pym 73, 3653). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Sad, .Waw, .Ra, .Nun, .Alif, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Alif, .Dal, .Mim],
    [.Fa, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 73 ∧ verseTotal .Arabic v0_10 = 3653 := ⟨rfl, rfl⟩

/-- 7:12 (Pym 57, 6132). -/
def v0_11 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Mim, .Alif],
    [.Mim, .Nun, .Ain, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ta, .Seen, .Jim, .Dal],
    [.Alif, .Dhal],
    [.Alif, .Mim, .Ra, .Ta, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Alif],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun, .Ha],
    [.Kha, .Lam, .Qaf, .Ta, .Nun, .Ya],
    [.Mim, .Nun],
    [.Nun, .Alif, .Ra],
    [.Waw, .Kha, .Lam, .Qaf, .Ta, .Ha],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 57 ∧ verseTotal .Arabic v0_11 = 6132 := ⟨rfl, rfl⟩

/-- 7:13 (Pym 50, 4177). -/
def v0_12 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Ha, .Ba, .Tta],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Mim, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Kaf],
    [.Alif, .Nun],
    [.Ta, .Ta, .Kaf, .Ba, .Ra],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim],
    [.Alif, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Ghain, .Ra, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 50 ∧ verseTotal .Arabic v0_12 = 4177 := ⟨rfl, rfl⟩

/-- 7:14 (Pym 21, 2077). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Zah, .Ra, .Nun, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 21 ∧ verseTotal .Arabic v0_13 = 2077 := ⟨rfl, rfl⟩

/-- 7:15 (Pym 16, 1573). -/
def v0_14 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 16 ∧ verseTotal .Arabic v0_14 = 1573 := ⟨rfl, rfl⟩

/-- 7:16 (Pym 36, 3062). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Ba, .Mim, .Alif],
    [.Alif, .Ghain, .Waw, .Ya, .Ta, .Nun, .Ya],
    [.Lam, .Alif, .Qaf, .Ain, .Dal, .Nun],
    [.Lam, .Ha, .Mim],
    [.Sad, .Ra, .Alif, .Tta, .Kaf],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 36 ∧ verseTotal .Arabic v0_15 = 3062 := ⟨rfl, rfl⟩

/-- 7:17 (Pym 66, 4765). -/
def v0_16 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Lam, .Alif, .Ta, .Ya, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Waw, .Ain, .Nun],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Ain, .Nun],
    [.Shin, .Mim, .Alif, .Ya, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Dal],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 66 ∧ verseTotal .Arabic v0_16 = 4765 := ⟨rfl, rfl⟩

/-- 7:18 (Pym 54, 3399). -/
def v0_17 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Mim, .Dhal, .Alif, .Waw, .Mim, .Alif],
    [.Mim, .Dal, .Hha, .Waw, .Ra, .Alif],
    [.Lam, .Mim, .Nun],
    [.Ta, .Ba, .Ain, .Kaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Alif, .Mim, .Lam, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 54 ∧ verseTotal .Arabic v0_17 = 3399 := ⟨rfl, rfl⟩

/-- 7:19 (Pym 70, 5963). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Ya, .Alif],
    [.Alif, .Dal, .Mim],
    [.Alif, .Seen, .Kaf, .Nun],
    [.Alif, .Nun, .Ta],
    [.Waw, .Zay, .Waw, .Jim, .Kaf],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Fa, .Kaf, .Lam, .Alif],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Shin, .Ya, .Ta, .Mim, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Fa, .Ta, .Kaf, .Waw, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 70 ∧ verseTotal .Arabic v0_18 = 5963 := ⟨rfl, rfl⟩

/-- 7:20 (Pym 105, 5790). -/
def v0_19 : VerseOf .Arabic := [
    [.Fa, .Waw, .Seen, .Waw, .Seen],
    [.Lam, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Ya, .Ba, .Dal, .Ya],
    [.Lam, .Ha, .Mim, .Alif],
    [.Mim, .Alif],
    [.Waw, .Waw, .Ra, .Ya],
    [.Ain, .Nun, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Seen, .Waw, .Alif, .Ta, .Ha, .Mim, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Alif],
    [.Nun, .Ha, .Alif, .Kaf, .Mim, .Alif],
    [.Ra, .Ba, .Kaf, .Mim, .Alif],
    [.Ain, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun, .Alif],
    [.Mim, .Lam, .Kaf, .Ya, .Nun],
    [.Alif, .Waw],
    [.Ta, .Kaf, .Waw, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 105 ∧ verseTotal .Arabic v0_19 = 5790 := ⟨rfl, rfl⟩

/-- 7:21 (Pym 26, 765). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Seen, .Mim, .Ha, .Mim, .Alif],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Sad, .Hha, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 26 ∧ verseTotal .Arabic v0_20 = 765 := ⟨rfl, rfl⟩

/-- 7:22 (Pym 130, 8371). -/
def v0_21 : VerseOf .Arabic := [
    [.Fa, .Dal, .Lam, .Alif, .Ha, .Mim, .Alif],
    [.Ba, .Ghain, .Ra, .Waw, .Ra],
    [.Fa, .Lam, .Mim, .Alif],
    [.Dhal, .Alif, .Qaf, .Alif],
    [.Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Ba, .Dal, .Ta],
    [.Lam, .Ha, .Mim, .Alif],
    [.Seen, .Waw, .Alif, .Ta, .Ha, .Mim, .Alif],
    [.Waw, .Tta, .Fa, .Qaf, .Alif],
    [.Ya, .Kha, .Sad, .Fa, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Waw, .Ra, .Qaf],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Nun, .Alif, .Dal, .Alif, .Ha, .Mim, .Alif],
    [.Ra, .Ba, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Mim],
    [.Alif, .Nun, .Ha, .Kaf, .Mim, .Alif],
    [.Ain, .Nun],
    [.Ta, .Lam, .Kaf, .Mim, .Alif],
    [.Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Waw, .Alif, .Qaf, .Lam],
    [.Lam, .Kaf, .Mim, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Kaf, .Mim, .Alif],
    [.Ain, .Dal, .Waw],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 130 ∧ verseTotal .Arabic v0_21 = 8371 := ⟨rfl, rfl⟩

/-- 7:23 (Pym 54, 5489). -/
def v0_22 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Zah, .Lam, .Mim, .Nun, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Waw, .Ta, .Ra, .Hha, .Mim, .Nun, .Alif],
    [.Lam, .Nun, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 54 ∧ verseTotal .Arabic v0_22 = 5489 := ⟨rfl, rfl⟩

/-- 7:24 (Pym 48, 4713). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ha, .Ba, .Tta, .Waw, .Alif],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Ain, .Dal, .Waw],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Seen, .Ta, .Qaf, .Ra],
    [.Waw, .Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 48 ∧ verseTotal .Arabic v0_23 = 4713 := ⟨rfl, rfl⟩

/-- 7:25 (Pym 34, 3066). -/
def v0_24 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ta, .Hha, .Ya, .Waw, .Nun],
    [.Waw, .Fa, .Ya, .Ha, .Alif],
    [.Ta, .Mim, .Waw, .Ta, .Waw, .Nun],
    [.Waw, .Mim, .Nun, .Ha, .Alif],
    [.Ta, .Kha, .Ra, .Jim, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 34 ∧ verseTotal .Arabic v0_24 = 3066 := ⟨rfl, rfl⟩

/-- 7:26 (Pym 83, 6581). -/
def v0_25 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Qaf, .Dal],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Ba, .Alif, .Seen, .Alif],
    [.Ya, .Waw, .Alif, .Ra, .Ya],
    [.Seen, .Waw, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Ra, .Ya, .Shin, .Alif],
    [.Waw, .Lam, .Ba, .Alif, .Seen],
    [.Alif, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 83 ∧ verseTotal .Arabic v0_25 = 6581 := ⟨rfl, rfl⟩

/-- 7:27 (Pym 138, 7084). -/
def v0_26 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Ta, .Nun, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Kha, .Ra, .Jim],
    [.Alif, .Ba, .Waw, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ya, .Nun, .Zay, .Ain],
    [.Ain, .Nun, .Ha, .Mim, .Alif],
    [.Lam, .Ba, .Alif, .Seen, .Ha, .Mim, .Alif],
    [.Lam, .Ya, .Ra, .Ya, .Ha, .Mim, .Alif],
    [.Seen, .Waw, .Alif, .Ta, .Ha, .Mim, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ya, .Ra, .Alif, .Kaf, .Mim],
    [.Ha, .Waw],
    [.Waw, .Qaf, .Ba, .Ya, .Lam, .Ha],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Alif],
    [.Ta, .Ra, .Waw, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 138 ∧ verseTotal .Arabic v0_26 = 7084 := ⟨rfl, rfl⟩

/-- 7:28 (Pym 94, 4424). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Fa, .Ain, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Hha, .Shin, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Ba, .Ha, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Alif, .Mim, .Ra],
    [.Ba, .Alif, .Lam, .Fa, .Hha, .Shin, .Alif, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 94 ∧ verseTotal .Arabic v0_27 = 4424 := ⟨rfl, rfl⟩

/-- 7:29 (Pym 69, 3016). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Ya],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Waw, .Jim, .Waw, .Ha, .Kaf, .Mim],
    [.Ain, .Nun, .Dal],
    [.Kaf, .Lam],
    [.Mim, .Seen, .Jim, .Dal],
    [.Waw, .Alif, .Dal, .Ain, .Waw, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Ba, .Dal, .Alif, .Kaf, .Mim],
    [.Ta, .Ain, .Waw, .Dal, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 69 ∧ verseTotal .Arabic v0_28 = 3016 := ⟨rfl, rfl⟩

/-- 7:30 (Pym 78, 5190). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Hha, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 78 ∧ verseTotal .Arabic v0_29 = 5190 := ⟨rfl, rfl⟩

/-- 7:31 (Pym 64, 4174). -/
def v0_30 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Kha, .Dhal, .Waw, .Alif],
    [.Zay, .Ya, .Nun, .Ta, .Kaf, .Mim],
    [.Ain, .Nun, .Dal],
    [.Kaf, .Lam],
    [.Mim, .Seen, .Jim, .Dal],
    [.Waw, .Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Shin, .Ra, .Ba, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ra, .Fa, .Waw, .Alif],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 64 ∧ verseTotal .Arabic v0_30 = 4174 := ⟨rfl, rfl⟩

/-- 7:32 (Pym 111, 6968). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Hha, .Ra, .Mim],
    [.Zay, .Ya, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Kha, .Ra, .Jim],
    [.Lam, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Qaf, .Lam],
    [.Ha, .Ya],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Kha, .Alif, .Lam, .Sad, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 111 ∧ verseTotal .Arabic v0_31 = 6968 := ⟨rfl, rfl⟩

/-- 7:33 (Pym 110, 8298). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Ra, .Ba, .Ya],
    [.Alif, .Lam, .Fa, .Waw, .Alif, .Hha, .Shin],
    [.Mim, .Alif],
    [.Zah, .Ha, .Ra],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ba, .Tta, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Lam, .Ba, .Ghain, .Ya],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ba, .Ha],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 110 ∧ verseTotal .Arabic v0_32 = 8298 := ⟨rfl, rfl⟩

/-- 7:34 (Pym 47, 3233). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Alif, .Jim, .Lam],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Jim, .Lam, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Alif, .Kha, .Ra, .Waw, .Nun],
    [.Seen, .Alif, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Qaf, .Dal, .Mim, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 47 ∧ verseTotal .Arabic v0_33 = 3233 := ⟨rfl, rfl⟩

/-- 7:35 (Pym 74, 3960). -/
def v0_34 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Alif, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Kaf, .Mim],
    [.Ra, .Seen, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ya, .Qaf, .Sad, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ta, .Qaf, .Ya],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Fa, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 74 ∧ verseTotal .Arabic v0_34 = 3960 := ⟨rfl, rfl⟩

/-- 7:36 (Pym 58, 4096). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 58 ∧ verseTotal .Arabic v0_35 = 4096 := ⟨rfl, rfl⟩

/-- 7:37 (Pym 157, 11256). -/
def v0_36 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Nun, .Alif, .Lam, .Ha, .Mim],
    [.Nun, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ya, .Ta, .Waw, .Fa, .Waw, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Dad, .Lam, .Waw, .Alif],
    [.Ain, .Nun, .Alif],
    [.Waw, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 157 ∧ verseTotal .Arabic v0_36 = 11256 := ⟨rfl, rfl⟩

/-- 7:38 (Pym 161, 14547). -/
def v0_37 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Mim, .Mim],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Dal, .Kha, .Lam, .Ta],
    [.Alif, .Mim, .Ha],
    [.Lam, .Ain, .Nun, .Ta],
    [.Alif, .Kha, .Ta, .Ha, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Dal, .Alif, .Ra, .Kaf, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Kha, .Ra, .Alif, .Ha, .Mim],
    [.Lam, .Alif, .Waw, .Lam, .Alif, .Ha, .Mim],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Dad, .Lam, .Waw, .Nun, .Alif],
    [.Fa, .Alif, .Ta, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Dad, .Ain, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Kaf, .Lam],
    [.Dad, .Ain, .Fa],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 161 ∧ verseTotal .Arabic v0_37 = 14547 := ⟨rfl, rfl⟩

/-- 7:39 (Pym 62, 5728). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Waw, .Lam, .Alif, .Ha, .Mim],
    [.Lam, .Alif, .Kha, .Ra, .Alif, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 62 ∧ verseTotal .Arabic v0_38 = 5728 := ⟨rfl, rfl⟩

/-- 7:40 (Pym 104, 7449). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ta, .Fa, .Ta, .Hha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ya, .Lam, .Jim],
    [.Alif, .Lam, .Jim, .Mim, .Lam],
    [.Fa, .Ya],
    [.Seen, .Mim],
    [.Alif, .Lam, .Kha, .Ya, .Alif, .Tta],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 104 ∧ verseTotal .Arabic v0_39 = 7449 := ⟨rfl, rfl⟩

/-- 7:41 (Pym 42, 3855). -/
def v0_40 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Ha, .Alif, .Dal],
    [.Waw, .Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Ghain, .Waw, .Alif, .Shin],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 42 ∧ verseTotal .Arabic v0_40 = 3855 := ⟨rfl, rfl⟩

/-- 7:42 (Pym 70, 3275). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Alif],
    [.Nun, .Kaf, .Lam, .Fa],
    [.Nun, .Fa, .Seen, .Alif],
    [.Alif, .Lam, .Alif],
    [.Waw, .Seen, .Ain, .Ha, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 70 ∧ verseTotal .Arabic v0_41 = 3275 := ⟨rfl, rfl⟩

/-- 7:43 (Pym 150, 10550). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Nun, .Zay, .Ain, .Nun, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ghain, .Lam],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ha, .Dal, .Alif, .Nun, .Alif],
    [.Lam, .Ha, .Dhal, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Lam, .Nun, .Ha, .Ta, .Dal, .Ya],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dal, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta],
    [.Ra, .Seen, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Nun, .Waw, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Waw, .Ra, .Tha, .Ta, .Mim, .Waw, .Ha, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 150 ∧ verseTotal .Arabic v0_42 = 10550 := ⟨rfl, rfl⟩

/-- 7:44 (Pym 110, 5935). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Ya],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Nun],
    [.Qaf, .Dal],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Mim, .Alif],
    [.Waw, .Ain, .Dal, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Hha, .Qaf, .Alif],
    [.Fa, .Ha, .Lam],
    [.Waw, .Jim, .Dal, .Ta, .Mim],
    [.Mim, .Alif],
    [.Waw, .Ain, .Dal],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Hha, .Qaf, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Ain, .Mim],
    [.Fa, .Alif, .Dhal, .Nun],
    [.Mim, .Waw, .Dhal, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 110 ∧ verseTotal .Arabic v0_43 = 5935 := ⟨rfl, rfl⟩

/-- 7:45 (Pym 48, 3646). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ba, .Ghain, .Waw, .Nun, .Ha, .Alif],
    [.Ain, .Waw, .Jim, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 48 ∧ verseTotal .Arabic v0_44 = 3646 := ⟨rfl, rfl⟩

/-- 7:46 (Pym 87, 3059). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Hha, .Jim, .Alif, .Ba],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Fa],
    [.Ra, .Jim, .Alif, .Lam],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun],
    [.Kaf, .Lam, .Alif],
    [.Ba, .Seen, .Ya, .Mim, .Alif, .Ha, .Mim],
    [.Waw, .Nun, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Nun],
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Mim],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Ha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Tta, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 87 ∧ verseTotal .Arabic v0_45 = 3059 := ⟨rfl, rfl⟩

/-- 7:47 (Pym 62, 5058). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Sad, .Ra, .Fa, .Ta],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Ta, .Lam, .Qaf, .Alif, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 62 ∧ verseTotal .Arabic v0_46 = 5058 := ⟨rfl, rfl⟩

/-- 7:48 (Pym 72, 4698). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Ya],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Ain, .Ra, .Alif, .Fa],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun, .Ha, .Mim],
    [.Ba, .Seen, .Ya, .Mim, .Alif, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Jim, .Mim, .Ain, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 72 ∧ verseTotal .Arabic v0_47 = 4698 := ⟨rfl, rfl⟩

/-- 7:49 (Pym 68, 4631). -/
def v0_48 : VerseOf .Arabic := [
    [.Alif, .Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Qaf, .Seen, .Mim, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Alif, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ra, .Hha, .Mim, .Ha],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ta, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 68 ∧ verseTotal .Arabic v0_48 = 4631 := ⟨rfl, rfl⟩

/-- 7:50 (Pym 87, 3491). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Nun, .Alif, .Dal, .Ya],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Nun],
    [.Alif, .Fa, .Ya, .Dad, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Alif, .Waw],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Ra, .Mim, .Ha, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 87 ∧ verseTotal .Arabic v0_49 = 3491 := ⟨rfl, rfl⟩

/-- 7:51 (Pym 95, 6722). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Lam, .Ha, .Waw, .Alif],
    [.Waw, .Lam, .Ain, .Ba, .Alif],
    [.Waw, .Ghain, .Ra, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Nun, .Nun, .Seen, .Alif, .Ha, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Nun, .Seen, .Waw, .Alif],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Ya, .Waw, .Mim, .Ha, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ya, .Jim, .Hha, .Dal, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 95 ∧ verseTotal .Arabic v0_50 = 6722 := ⟨rfl, rfl⟩

/-- 7:52 (Pym 45, 1796). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Sad, .Lam, .Nun, .Alif, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ain, .Lam, .Mim],
    [.Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 45 ∧ verseTotal .Arabic v0_51 = 1796 := ⟨rfl, rfl⟩

/-- 7:53 (Pym 146, 12319). -/
def v0_52 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Ya, .Waw, .Mim],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Nun, .Seen, .Waw, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta],
    [.Ra, .Seen, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Ha, .Lam],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Shin, .Fa, .Ain, .Alif, .Alif],
    [.Fa, .Ya, .Shin, .Fa, .Ain, .Waw, .Alif],
    [.Lam, .Nun, .Alif],
    [.Alif, .Waw],
    [.Nun, .Ra, .Dal],
    [.Fa, .Nun, .Ain, .Mim, .Lam],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Ain, .Mim, .Lam],
    [.Qaf, .Dal],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 146 ∧ verseTotal .Arabic v0_52 = 12319 := ⟨rfl, rfl⟩

/-- 7:54 (Pym 145, 13273). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya],
    [.Seen, .Ta, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Waw, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Ya, .Ghain, .Shin, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Ya, .Tta, .Lam, .Ba, .Ha],
    [.Hha, .Tha, .Ya, .Tha, .Alif],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Nun, .Jim, .Waw, .Mim],
    [.Mim, .Seen, .Kha, .Ra, .Alif, .Ta],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Waw, .Alif, .Lam, .Alif, .Mim, .Ra],
    [.Ta, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 145 ∧ verseTotal .Arabic v0_53 = 13273 := ⟨rfl, rfl⟩

/-- 7:55 (Pym 35, 3228). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ta, .Dad, .Ra, .Ain, .Alif],
    [.Waw, .Kha, .Fa, .Ya, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ain, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 35 ∧ verseTotal .Arabic v0_54 = 3228 := ⟨rfl, rfl⟩

/-- 7:56 (Pym 65, 4243). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Fa, .Seen, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Alif, .Sad, .Lam, .Alif, .Hha, .Ha, .Alif],
    [.Waw, .Alif, .Dal, .Ain, .Waw, .Ha],
    [.Kha, .Waw, .Fa, .Alif],
    [.Waw, .Tta, .Mim, .Ain, .Alif],
    [.Alif, .Nun],
    [.Ra, .Hha, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ra, .Ya, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 65 ∧ verseTotal .Arabic v0_55 = 4243 := ⟨rfl, rfl⟩

/-- 7:57 (Pym 123, 11866). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Ba, .Shin, .Ra, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Qaf, .Lam, .Ta],
    [.Seen, .Hha, .Alif, .Ba, .Alif],
    [.Tha, .Qaf, .Alif, .Lam, .Alif],
    [.Seen, .Qaf, .Nun, .Alif, .Ha],
    [.Lam, .Ba, .Lam, .Dal],
    [.Mim, .Ya, .Ta],
    [.Fa, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 123 ∧ verseTotal .Arabic v0_56 = 11866 := ⟨rfl, rfl⟩

/-- 7:58 (Pym 72, 7551). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ba, .Lam, .Dal],
    [.Alif, .Lam, .Tta, .Ya, .Ba],
    [.Ya, .Kha, .Ra, .Jim],
    [.Nun, .Ba, .Alif, .Ta, .Ha],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Ra, .Ba, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Ba, .Tha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Alif],
    [.Nun, .Kaf, .Dal, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Sad, .Ra, .Fa],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 72 ∧ verseTotal .Arabic v0_57 = 7551 := ⟨rfl, rfl⟩

/-- 7:59 (Pym 76, 5485). -/
def v0_58 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Nun, .Waw, .Hha, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 76 ∧ verseTotal .Arabic v0_58 = 5485 := ⟨rfl, rfl⟩

/-- 7:60 (Pym 32, 1880). -/
def v0_59 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun, .Alif],
    [.Lam, .Nun, .Ra, .Alif, .Kaf],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 32 ∧ verseTotal .Arabic v0_59 = 1880 := ⟨rfl, rfl⟩

/-- 7:61 (Pym 39, 2202). -/
def v0_60 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Ya, .Seen],
    [.Ba, .Ya],
    [.Dad, .Lam, .Alif, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 39 ∧ verseTotal .Arabic v0_60 = 2202 := ⟨rfl, rfl⟩

/-- 7:62 (Pym 44, 3213). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Ba, .Lam, .Ghain, .Kaf, .Mim],
    [.Ra, .Seen, .Alif, .Lam, .Alif, .Ta],
    [.Ra, .Ba, .Ya],
    [.Waw, .Alif, .Nun, .Sad, .Hha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 44 ∧ verseTotal .Arabic v0_61 = 3213 := ⟨rfl, rfl⟩

/-- 7:63 (Pym 59, 5296). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Waw, .Ain, .Jim, .Ba, .Ta, .Mim],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Dhal, .Kaf, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ra, .Jim, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Lam, .Ya, .Nun, .Dhal, .Ra, .Kaf, .Mim],
    [.Waw, .Lam, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 59 ∧ verseTotal .Arabic v0_62 = 5296 := ⟨rfl, rfl⟩

/-- 7:64 (Pym 71, 6010). -/
def v0_63 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Ain, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Waw, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ain, .Mim, .Ya, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 71 ∧ verseTotal .Arabic v0_63 = 6010 := ⟨rfl, rfl⟩

/-- 7:65 (Pym 57, 3763). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Ain, .Alif, .Dal],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Ha, .Waw, .Dal, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 57 ∧ verseTotal .Arabic v0_64 = 3763 := ⟨rfl, rfl⟩

/-- 7:66 (Pym 58, 4178). -/
def v0_65 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun, .Alif],
    [.Lam, .Nun, .Ra, .Alif, .Kaf],
    [.Fa, .Ya],
    [.Seen, .Fa, .Alif, .Ha, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Nun, .Zah, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 58 ∧ verseTotal .Arabic v0_65 = 4178 := ⟨rfl, rfl⟩

/-- 7:67 (Pym 39, 1487). -/
def v0_66 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Ya, .Seen],
    [.Ba, .Ya],
    [.Seen, .Fa, .Alif, .Ha, .Ha],
    [.Waw, .Lam, .Kaf, .Nun, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 39 ∧ verseTotal .Arabic v0_66 = 1487 := ⟨rfl, rfl⟩

/-- 7:68 (Pym 30, 2395). -/
def v0_67 : VerseOf .Arabic := [
    [.Alif, .Ba, .Lam, .Ghain, .Kaf, .Mim],
    [.Ra, .Seen, .Alif, .Lam, .Alif, .Ta],
    [.Ra, .Ba, .Ya],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Nun, .Alif, .Sad, .Hha],
    [.Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 30 ∧ verseTotal .Arabic v0_67 = 2395 := ⟨rfl, rfl⟩

/-- 7:69 (Pym 113, 9215). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Waw, .Ain, .Jim, .Ba, .Ta, .Mim],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Dhal, .Kaf, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ra, .Jim, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Lam, .Ya, .Nun, .Dhal, .Ra, .Kaf, .Mim],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Dhal],
    [.Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Kha, .Lam, .Fa, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Zay, .Alif, .Dal, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Ba, .Seen, .Tta, .Ha],
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 113 ∧ verseTotal .Arabic v0_68 = 9215 := ⟨rfl, rfl⟩

/-- 7:70 (Pym 71, 4060). -/
def v0_69 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Jim, .Ya, .Ta, .Nun, .Alif],
    [.Lam, .Nun, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Hha, .Dal, .Ha],
    [.Waw, .Nun, .Dhal, .Ra],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ain, .Ba, .Dal],
    [.Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Fa, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 71 ∧ verseTotal .Arabic v0_69 = 4060 := ⟨rfl, rfl⟩

/-- 7:71 (Pym 107, 8963). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Dal],
    [.Waw, .Qaf, .Ain],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ra, .Jim, .Seen],
    [.Waw, .Ghain, .Dad, .Ba],
    [.Alif, .Ta, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun, .Nun, .Ya],
    [.Fa, .Ya],
    [.Alif, .Seen, .Mim, .Alif, .Alif],
    [.Seen, .Mim, .Ya, .Ta, .Mim, .Waw, .Ha, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Fa, .Alif, .Nun, .Ta, .Zah, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Ta, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 107 ∧ verseTotal .Arabic v0_70 = 8963 := ⟨rfl, rfl⟩

/-- 7:72 (Pym 66, 4207). -/
def v0_71 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Ain, .Ha],
    [.Ba, .Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Waw, .Qaf, .Tta, .Ain, .Nun, .Alif],
    [.Dal, .Alif, .Ba, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 66 ∧ verseTotal .Arabic v0_71 = 4207 := ⟨rfl, rfl⟩

/-- 7:73 (Pym 132, 10833). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Tha, .Mim, .Waw, .Dal],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ha, .Dhal, .Ha],
    [.Nun, .Alif, .Qaf, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Ha],
    [.Fa, .Dhal, .Ra, .Waw, .Ha, .Alif],
    [.Ta, .Alif, .Kaf, .Lam],
    [.Fa, .Ya],
    [.Alif, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Seen, .Waw, .Ha, .Alif],
    [.Ba, .Seen, .Waw, .Alif],
    [.Fa, .Ya, .Alif, .Kha, .Dhal, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 132 ∧ verseTotal .Arabic v0_72 = 10833 := ⟨rfl, rfl⟩

/-- 7:74 (Pym 113, 11591). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Dhal],
    [.Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Kha, .Lam, .Fa, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Ain, .Alif, .Dal],
    [.Waw, .Ba, .Waw, .Alif, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Seen, .Ha, .Waw, .Lam, .Ha, .Alif],
    [.Qaf, .Sad, .Waw, .Ra, .Alif],
    [.Waw, .Ta, .Nun, .Hha, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Tha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 113 ∧ verseTotal .Arabic v0_73 = 11591 := ⟨rfl, rfl⟩

/-- 7:75 (Pym 96, 6667). -/
def v0_74 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Mim, .Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam],
    [.Ba, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 96 ∧ verseTotal .Arabic v0_74 = 6667 := ⟨rfl, rfl⟩

/-- 7:76 (Pym 37, 3302). -/
def v0_75 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 37 ∧ verseTotal .Arabic v0_75 = 3302 := ⟨rfl, rfl⟩

/-- 7:77 (Pym 66, 4081). -/
def v0_76 : VerseOf .Arabic := [
    [.Fa, .Ain, .Qaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Qaf, .Ha],
    [.Waw, .Ain, .Ta, .Waw, .Alif],
    [.Ain, .Nun],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Sad, .Alif, .Lam, .Hha],
    [.Alif, .Ya, .Ta, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 66 ∧ verseTotal .Arabic v0_76 = 4081 := ⟨rfl, rfl⟩

/-- 7:78 (Pym 33, 3277). -/
def v0_77 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Jim, .Fa, .Ha],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Alif, .Ra, .Ha, .Mim],
    [.Jim, .Alif, .Tha, .Mim, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 33 ∧ verseTotal .Arabic v0_77 = 3277 := ⟨rfl, rfl⟩

/-- 7:79 (Pym 63, 4607). -/
def v0_78 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Qaf, .Dal],
    [.Alif, .Ba, .Lam, .Ghain, .Ta, .Kaf, .Mim],
    [.Ra, .Seen, .Alif, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Waw, .Nun, .Sad, .Hha, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ta, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Sad, .Hha, .Ya, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 63 ∧ verseTotal .Arabic v0_78 = 4607 := ⟨rfl, rfl⟩

/-- 7:80 (Pym 53, 3044). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Tta, .Alif],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Mim, .Alif],
    [.Seen, .Ba, .Qaf, .Kaf, .Mim],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 53 ∧ verseTotal .Arabic v0_79 = 3044 := ⟨rfl, rfl⟩

/-- 7:81 (Pym 46, 2977). -/
def v0_80 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Shin, .Ha, .Waw, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Seen, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 46 ∧ verseTotal .Arabic v0_80 = 2977 := ⟨rfl, rfl⟩

/-- 7:82 (Pym 54, 3105). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Jim, .Waw, .Alif, .Ba],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Kha, .Ra, .Jim, .Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Alif, .Seen],
    [.Ya, .Ta, .Tta, .Ha, .Ra, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 54 ∧ verseTotal .Arabic v0_81 = 3105 := ⟨rfl, rfl⟩

/-- 7:83 (Pym 36, 2781). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ha],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 36 ∧ verseTotal .Arabic v0_82 = 2781 := ⟨rfl, rfl⟩

/-- 7:84 (Pym 40, 2676). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Tta, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Tta, .Ra, .Alif],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 40 ∧ verseTotal .Arabic v0_83 = 2676 := ⟨rfl, rfl⟩

/-- 7:85 (Pym 156, 10464). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Mim, .Dal, .Ya, .Nun],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Shin, .Ain, .Ya, .Ba, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Waw, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Kha, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Shin, .Ya, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Fa, .Seen, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Alif, .Sad, .Lam, .Alif, .Hha, .Ha, .Alif],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 156 ∧ verseTotal .Arabic v0_84 = 10464 := ⟨rfl, rfl⟩

/-- 7:86 (Pym 107, 9062). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ain, .Dal, .Waw, .Alif],
    [.Ba, .Kaf, .Lam],
    [.Sad, .Ra, .Alif, .Tta],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Waw, .Ta, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ba, .Ha],
    [.Waw, .Ta, .Ba, .Ghain, .Waw, .Nun, .Ha, .Alif],
    [.Ain, .Waw, .Jim, .Alif],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Dhal],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Fa, .Kaf, .Tha, .Ra, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 107 ∧ verseTotal .Arabic v0_85 = 9062 := ⟨rfl, rfl⟩

/-- 7:87 (Pym 83, 4258). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ra, .Seen, .Lam, .Ta],
    [.Ba, .Ha],
    [.Waw, .Tta, .Alif, .Ya, .Fa, .Ha],
    [.Lam, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Alif, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Alif, .Kaf, .Mim, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 83 ∧ verseTotal .Arabic v0_86 = 4258 := ⟨rfl, rfl⟩

/-- 7:88 (Pym 93, 6886). -/
def v0_87 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Lam, .Nun, .Kha, .Ra, .Jim, .Nun, .Kaf],
    [.Ya, .Alif],
    [.Shin, .Ain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ta, .Nun, .Alif],
    [.Alif, .Waw],
    [.Lam, .Ta, .Ain, .Waw, .Dal, .Nun],
    [.Fa, .Ya],
    [.Mim, .Lam, .Ta, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Waw, .Lam, .Waw],
    [.Kaf, .Nun, .Alif],
    [.Kaf, .Alif, .Ra, .Ha, .Ya, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 93 ∧ verseTotal .Arabic v0_87 = 6886 := ⟨rfl, rfl⟩

/-- 7:89 (Pym 159, 9472). -/
def v0_88 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Alif, .Fa, .Ta, .Ra, .Ya, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Alif, .Nun],
    [.Ain, .Dal, .Nun, .Alif],
    [.Fa, .Ya],
    [.Mim, .Lam, .Ta, .Kaf, .Mim],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Nun, .Jim, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ain, .Waw, .Dal],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Seen, .Ain],
    [.Ra, .Ba, .Nun, .Alif],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Fa, .Ta, .Hha],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun],
    [.Qaf, .Waw, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Ta],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Fa, .Alif, .Ta, .Hha, .Ya, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 159 ∧ verseTotal .Arabic v0_88 = 9472 := ⟨rfl, rfl⟩

/-- 7:90 (Pym 53, 4724). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Lam, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Ta, .Mim],
    [.Shin, .Ain, .Ya, .Ba, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 53 ∧ verseTotal .Arabic v0_89 = 4724 := ⟨rfl, rfl⟩

/-- 7:91 (Pym 33, 3277). -/
def v0_90 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Jim, .Fa, .Ha],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Alif, .Ra, .Ha, .Mim],
    [.Jim, .Alif, .Tha, .Mim, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 33 ∧ verseTotal .Arabic v0_90 = 3277 := ⟨rfl, rfl⟩

/-- 7:92 (Pym 59, 6185). -/
def v0_91 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Shin, .Ain, .Ya, .Ba, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ghain, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Shin, .Ain, .Ya, .Ba, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 59 ∧ verseTotal .Arabic v0_91 = 6185 := ⟨rfl, rfl⟩

/-- 7:93 (Pym 64, 5038). -/
def v0_92 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Qaf, .Dal],
    [.Alif, .Ba, .Lam, .Ghain, .Ta, .Kaf, .Mim],
    [.Ra, .Seen, .Alif, .Lam, .Alif, .Ta],
    [.Ra, .Ba, .Ya],
    [.Waw, .Nun, .Sad, .Hha, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Alif, .Seen, .Ya],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 64 ∧ verseTotal .Arabic v0_92 = 5038 := ⟨rfl, rfl⟩

/-- 7:94 (Pym 59, 4820). -/
def v0_93 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Nun, .Ba, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Seen, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Dad, .Ra, .Alif, .Alif],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Dad, .Ra, .Ain, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 59 ∧ verseTotal .Arabic v0_93 = 4820 := ⟨rfl, rfl⟩

/-- 7:95 (Pym 82, 6921). -/
def v0_94 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ba, .Dal, .Lam, .Nun, .Alif],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ain, .Fa, .Waw, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Qaf, .Dal],
    [.Mim, .Seen],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Dad, .Ra, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Seen, .Ra, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 82 ∧ verseTotal .Arabic v0_94 = 6921 := ⟨rfl, rfl⟩

/-- 7:96 (Pym 85, 6271). -/
def v0_95 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Lam, .Fa, .Ta, .Hha, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Ra, .Kaf, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Fa, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 85 ∧ verseTotal .Arabic v0_95 = 6271 := ⟨rfl, rfl⟩

/-- 7:97 (Pym 40, 1802). -/
def v0_96 : VerseOf .Arabic := [
    [.Alif, .Fa, .Alif, .Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Ba, .Ya, .Alif, .Ta, .Alif],
    [.Waw, .Ha, .Mim],
    [.Nun, .Alif, .Ya, .Mim, .Waw, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 40 ∧ verseTotal .Arabic v0_96 = 1802 := ⟨rfl, rfl⟩

/-- 7:98 (Pym 38, 2143). -/
def v0_97 : VerseOf .Arabic := [
    [.Alif, .Waw, .Alif, .Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Dad, .Hha, .Ya],
    [.Waw, .Ha, .Mim],
    [.Ya, .Lam, .Ain, .Ba, .Waw, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 38 ∧ verseTotal .Arabic v0_97 = 2143 := ⟨rfl, rfl⟩

/-- 7:99 (Pym 44, 2200). -/
def v0_98 : VerseOf .Arabic := [
    [.Alif, .Fa, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Alif, .Mim, .Nun],
    [.Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 44 ∧ verseTotal .Arabic v0_98 = 2200 := ⟨rfl, rfl⟩

/-- 7:100 (Pym 79, 5177). -/
def v0_99 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ha, .Dal],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ra, .Tha, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Alif, .Nun],
    [.Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Alif, .Sad, .Ba, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Nun, .Tta, .Ba, .Ain],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 79 ∧ verseTotal .Arabic v0_99 = 5177 := ⟨rfl, rfl⟩

/-- 7:101 (Pym 102, 5645). -/
def v0_100 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Nun, .Qaf, .Sad],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Tta, .Ba, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 102 ∧ verseTotal .Arabic v0_100 = 5645 := ⟨rfl, rfl⟩

/-- 7:102 (Pym 41, 2294). -/
def v0_101 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Lam, .Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Ha, .Dal],
    [.Waw, .Alif, .Nun],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 41 ∧ verseTotal .Arabic v0_101 = 2294 := ⟨rfl, rfl⟩

/-- 7:103 (Pym 71, 5423). -/
def v0_102 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ba, .Ain, .Tha, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Ya, .Ha],
    [.Fa, .Zah, .Lam, .Mim, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 71 ∧ verseTotal .Arabic v0_102 = 5423 := ⟨rfl, rfl⟩

/-- 7:104 (Pym 34, 1551). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ya, .Alif],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 34 ∧ verseTotal .Arabic v0_103 = 1551 := ⟨rfl, rfl⟩

/-- 7:105 (Pym 65, 2757). -/
def v0_104 : VerseOf .Arabic := [
    [.Hha, .Qaf, .Ya, .Qaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Qaf, .Dal],
    [.Jim, .Ya, .Ta, .Kaf, .Mim],
    [.Ba, .Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ra, .Seen, .Lam],
    [.Mim, .Ain, .Ya],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 65 ∧ verseTotal .Arabic v0_104 = 2757 := ⟨rfl, rfl⟩

/-- 7:106 (Pym 36, 2469). -/
def v0_105 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Jim, .Ya, .Ta],
    [.Ba, .Alif, .Ya, .Ha],
    [.Fa, .Alif, .Ta],
    [.Ba, .Ha, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 36 ∧ verseTotal .Arabic v0_105 = 2469 := ⟨rfl, rfl⟩

/-- 7:107 (Pym 24, 1909). -/
def v0_106 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf, .Ya],
    [.Ain, .Sad, .Alif, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Tha, .Ain, .Ba, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 24 ∧ verseTotal .Arabic v0_106 = 1909 := ⟨rfl, rfl⟩

/-- 7:108 (Pym 26, 3034). -/
def v0_107 : VerseOf .Arabic := [
    [.Waw, .Nun, .Zay, .Ain],
    [.Ya, .Dal, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Ba, .Ya, .Dad, .Alif, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 26 ∧ verseTotal .Arabic v0_107 = 3034 := ⟨rfl, rfl⟩

/-- 7:109 (Pym 32, 2081). -/
def v0_108 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Seen, .Alif, .Hha, .Ra],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 32 ∧ verseTotal .Arabic v0_108 = 2081 := ⟨rfl, rfl⟩

/-- 7:110 (Pym 30, 3818). -/
def v0_109 : VerseOf .Arabic := [
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ra, .Dad, .Kaf, .Mim],
    [.Fa, .Mim, .Alif, .Dhal, .Alif],
    [.Ta, .Alif, .Mim, .Ra, .Waw, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 30 ∧ verseTotal .Arabic v0_109 = 3818 := ⟨rfl, rfl⟩

/-- 7:111 (Pym 34, 2052). -/
def v0_110 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ra, .Jim, .Ha],
    [.Waw, .Alif, .Kha, .Alif, .Ha],
    [.Waw, .Alif, .Ra, .Seen, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Alif, .Ya, .Nun],
    [.Hha, .Alif, .Shin, .Ra, .Ya, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 34 ∧ verseTotal .Arabic v0_110 = 2052 := ⟨rfl, rfl⟩

/-- 7:112 (Pym 16, 908). -/
def v0_111 : VerseOf .Arabic := [
    [.Ya, .Alif, .Ta, .Waw, .Kaf],
    [.Ba, .Kaf, .Lam],
    [.Seen, .Alif, .Hha, .Ra],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 16 ∧ verseTotal .Arabic v0_111 = 908 := ⟨rfl, rfl⟩

/-- 7:113 (Pym 46, 2580). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Lam, .Nun, .Alif],
    [.Lam, .Alif, .Jim, .Ra, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Ya, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 46 ∧ verseTotal .Arabic v0_112 = 2580 := ⟨rfl, rfl⟩

/-- 7:114 (Pym 22, 961). -/
def v0_113 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Nun, .Ain, .Mim],
    [.Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 22 ∧ verseTotal .Arabic v0_113 = 961 := ⟨rfl, rfl⟩

/-- 7:115 (Pym 40, 1492). -/
def v0_114 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Ta, .Lam, .Qaf, .Ya],
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Nun],
    [.Nun, .Kaf, .Waw, .Nun],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Qaf, .Ya, .Nun]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 40 ∧ verseTotal .Arabic v0_114 = 1492 := ⟨rfl, rfl⟩

/-- 7:116 (Pym 55, 3139). -/
def v0_115 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Seen, .Hha, .Ra, .Waw, .Alif],
    [.Alif, .Ain, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Seen, .Ta, .Ra, .Ha, .Ba, .Waw, .Ha, .Mim],
    [.Waw, .Jim, .Alif, .Alif, .Waw, .Alif],
    [.Ba, .Seen, .Hha, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 55 ∧ verseTotal .Arabic v0_115 = 3139 := ⟨rfl, rfl⟩

/-- 7:117 (Pym 41, 2217). -/
def v0_116 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Qaf],
    [.Ain, .Sad, .Alif, .Kaf],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Ta, .Lam, .Qaf, .Fa],
    [.Mim, .Alif],
    [.Ya, .Alif, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 41 ∧ verseTotal .Arabic v0_116 = 2217 := ⟨rfl, rfl⟩

/-- 7:118 (Pym 25, 767). -/
def v0_117 : VerseOf .Arabic := [
    [.Fa, .Waw, .Qaf, .Ain],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ba, .Tta, .Lam],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 25 ∧ verseTotal .Arabic v0_117 = 767 := ⟨rfl, rfl⟩

/-- 7:119 (Pym 25, 2772). -/
def v0_118 : VerseOf .Arabic := [
    [.Fa, .Ghain, .Lam, .Ba, .Waw, .Alif],
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Waw, .Alif, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Sad, .Alif, .Ghain, .Ra, .Ya, .Nun]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 25 ∧ verseTotal .Arabic v0_118 = 2772 := ⟨rfl, rfl⟩

/-- 7:120 (Pym 17, 579). -/
def v0_119 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Seen, .Alif, .Jim, .Dal, .Ya, .Nun]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 17 ∧ verseTotal .Arabic v0_119 = 579 := ⟨rfl, rfl⟩

/-- 7:121 (Pym 20, 666). -/
def v0_120 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 20 ∧ verseTotal .Arabic v0_120 = 666 := ⟨rfl, rfl⟩

/-- 7:122 (Pym 12, 586). -/
def v0_121 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 12 ∧ verseTotal .Arabic v0_121 = 586 := ⟨rfl, rfl⟩

/-- 7:123 (Pym 77, 6287). -/
def v0_122 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Alif, .Dhal, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Mim, .Kaf, .Ra],
    [.Mim, .Kaf, .Ra, .Ta, .Mim, .Waw, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Lam, .Ta, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 77 ∧ verseTotal .Arabic v0_122 = 6287 := ⟨rfl, rfl⟩

/-- 7:124 (Pym 41, 2423). -/
def v0_123 : VerseOf .Arabic := [
    [.Lam, .Alif, .Qaf, .Tta, .Ain, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Ra, .Jim, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Alif, .Fa],
    [.Tha, .Mim],
    [.Lam, .Alif, .Sad, .Lam, .Ba, .Nun, .Kaf, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 41 ∧ verseTotal .Arabic v0_123 = 2423 := ⟨rfl, rfl⟩

/-- 7:125 (Pym 22, 762). -/
def v0_124 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Nun, .Qaf, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 22 ∧ verseTotal .Arabic v0_124 = 762 := ⟨rfl, rfl⟩

/-- 7:126 (Pym 66, 4858). -/
def v0_125 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Qaf, .Mim],
    [.Mim, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Fa, .Ra, .Ghain],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Sad, .Ba, .Ra, .Alif],
    [.Waw, .Ta, .Waw, .Fa, .Nun, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 66 ∧ verseTotal .Arabic v0_125 = 4858 := ⟨rfl, rfl⟩

/-- 7:127 (Pym 100, 7389). -/
def v0_126 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Ta, .Dhal, .Ra],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Qaf, .Waw, .Mim, .Ha],
    [.Lam, .Ya, .Fa, .Seen, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ya, .Dhal, .Ra, .Kaf],
    [.Waw, .Alif, .Lam, .Ha, .Ta, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Seen, .Nun, .Qaf, .Ta, .Lam],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Nun, .Seen, .Ta, .Hha, .Ya, .Ya],
    [.Nun, .Seen, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Alif],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Qaf, .Alif, .Ha, .Ra, .Waw, .Nun]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 100 ∧ verseTotal .Arabic v0_126 = 7389 := ⟨rfl, rfl⟩

/-- 7:128 (Pym 76, 4719). -/
def v0_127 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Seen, .Ta, .Ain, .Ya, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ra, .Tha, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Alif, .Lam, .Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 76 ∧ verseTotal .Arabic v0_127 = 4719 := ⟨rfl, rfl⟩

/-- 7:129 (Pym 88, 7821). -/
def v0_128 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Dhal, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Ya, .Ta, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ain, .Seen, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Ha, .Lam, .Kaf],
    [.Ain, .Dal, .Waw, .Kaf, .Mim],
    [.Waw, .Ya, .Seen, .Ta, .Kha, .Lam, .Fa, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 88 ∧ verseTotal .Arabic v0_128 = 7821 := ⟨rfl, rfl⟩

/-- 7:130 (Pym 47, 4801). -/
def v0_129 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Seen, .Nun, .Ya, .Nun],
    [.Waw, .Nun, .Qaf, .Sad],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 47 ∧ verseTotal .Arabic v0_129 = 4801 := ⟨rfl, rfl⟩

/-- 7:131 (Pym 94, 5247). -/
def v0_130 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ya, .Tta, .Ya, .Ra, .Waw, .Alif],
    [.Ba, .Mim, .Waw, .Seen, .Ya],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Tta, .Alif, .Ya, .Ra, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 94 ∧ verseTotal .Arabic v0_130 = 5247 := ⟨rfl, rfl⟩

/-- 7:132 (Pym 47, 2429). -/
def v0_131 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Ha, .Mim, .Alif],
    [.Ta, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ya, .Ha],
    [.Lam, .Ta, .Seen, .Hha, .Ra, .Nun, .Alif],
    [.Ba, .Ha, .Alif],
    [.Fa, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Lam, .Kaf],
    [.Ba, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 47 ∧ verseTotal .Arabic v0_131 = 2429 := ⟨rfl, rfl⟩

/-- 7:133 (Pym 80, 4676). -/
def v0_132 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Tta, .Waw, .Fa, .Alif, .Nun],
    [.Waw, .Alif, .Lam, .Jim, .Ra, .Alif, .Dal],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Lam],
    [.Waw, .Alif, .Lam, .Dad, .Fa, .Alif, .Dal, .Ain],
    [.Waw, .Alif, .Lam, .Dal, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Mim, .Fa, .Sad, .Lam, .Alif, .Ta],
    [.Fa, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 80 ∧ verseTotal .Arabic v0_132 = 4676 := ⟨rfl, rfl⟩

/-- 7:134 (Pym 90, 4016). -/
def v0_133 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Waw, .Qaf, .Ain],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Jim, .Zay],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Dal, .Ain],
    [.Lam, .Nun, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Ain, .Ha, .Dal],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Lam, .Ya, .Nun],
    [.Kaf, .Shin, .Fa, .Ta],
    [.Ain, .Nun, .Alif],
    [.Alif, .Lam, .Ra, .Jim, .Zay],
    [.Lam, .Nun, .Waw, .Mim, .Nun, .Nun],
    [.Lam, .Kaf],
    [.Waw, .Lam, .Nun, .Ra, .Seen, .Lam, .Nun],
    [.Mim, .Ain, .Kaf],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 90 ∧ verseTotal .Arabic v0_133 = 4016 := ⟨rfl, rfl⟩

/-- 7:135 (Pym 43, 3555). -/
def v0_134 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Kaf, .Shin, .Fa, .Nun, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Jim, .Zay],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ghain, .Waw, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Kaf, .Tha, .Waw, .Nun]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 43 ∧ verseTotal .Arabic v0_134 = 3555 := ⟨rfl, rfl⟩

/-- 7:136 (Pym 60, 5178). -/
def v0_135 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ta, .Qaf, .Mim, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_135_pair : verseCount .Arabic v0_135 = 60 ∧ verseTotal .Arabic v0_135 = 5178 := ⟨rfl, rfl⟩

/-- 7:137 (Pym 139, 11525). -/
def v0_136 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Ra, .Tha, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Nun],
    [.Mim, .Shin, .Alif, .Ra, .Qaf],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Ghain, .Alif, .Ra, .Ba, .Ha, .Alif],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ba, .Alif, .Ra, .Kaf, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ta, .Mim, .Ta],
    [.Kaf, .Lam, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Ain, .Lam, .Ya],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Ba, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Dal, .Mim, .Ra, .Nun, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Sad, .Nun, .Ain],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Qaf, .Waw, .Mim, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Ra, .Shin, .Waw, .Nun]
  ]
theorem v0_136_pair : verseCount .Arabic v0_136 = 139 ∧ verseTotal .Arabic v0_136 = 11525 := ⟨rfl, rfl⟩

/-- 7:138 (Pym 99, 3584). -/
def v0_137 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Waw, .Zay, .Nun, .Alif],
    [.Ba, .Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Kaf, .Fa, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Sad, .Nun, .Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Jim, .Ain, .Lam],
    [.Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ha, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Ta, .Jim, .Ha, .Lam, .Waw, .Nun]
  ]
theorem v0_137_pair : verseCount .Arabic v0_137 = 99 ∧ verseTotal .Arabic v0_137 = 3584 := ⟨rfl, rfl⟩

/-- 7:139 (Pym 36, 1290). -/
def v0_138 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Mim, .Ta, .Ba, .Ra],
    [.Mim, .Alif],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Waw, .Ba, .Alif, .Tta, .Lam],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_138_pair : verseCount .Arabic v0_138 = 36 ∧ verseTotal .Arabic v0_138 = 1290 := ⟨rfl, rfl⟩

/-- 7:140 (Pym 40, 3847). -/
def v0_139 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ba, .Ghain, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ha, .Alif],
    [.Waw, .Ha, .Waw],
    [.Fa, .Dad, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_139_pair : verseCount .Arabic v0_139 = 40 ∧ verseTotal .Arabic v0_139 = 3847 := ⟨rfl, rfl⟩

/-- 7:141 (Pym 85, 6237). -/
def v0_140 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ya, .Seen, .Waw, .Mim, .Waw, .Nun, .Kaf, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Nun],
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
theorem v0_140_pair : verseCount .Arabic v0_140 = 85 ∧ verseTotal .Arabic v0_140 = 6237 := ⟨rfl, rfl⟩

/-- 7:142 (Pym 109, 7821). -/
def v0_141 : VerseOf .Arabic := [
    [.Waw, .Waw, .Alif, .Ain, .Dal, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Tha, .Lam, .Alif, .Tha, .Ya, .Nun],
    [.Lam, .Ya, .Lam, .Ha],
    [.Waw, .Alif, .Ta, .Mim, .Mim, .Nun, .Alif, .Ha, .Alif],
    [.Ba, .Ain, .Shin, .Ra],
    [.Fa, .Ta, .Mim],
    [.Mim, .Ya, .Qaf, .Alif, .Ta],
    [.Ra, .Ba, .Ha],
    [.Alif, .Ra, .Ba, .Ain, .Ya, .Nun],
    [.Lam, .Ya, .Lam, .Ha],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Alif, .Kha, .Ya, .Ha],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Alif, .Kha, .Lam, .Fa, .Nun, .Ya],
    [.Fa, .Ya],
    [.Qaf, .Waw, .Mim, .Ya],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_141_pair : verseCount .Arabic v0_141 = 109 ∧ verseTotal .Arabic v0_141 = 7821 := ⟨rfl, rfl⟩

/-- 7:143 (Pym 165, 11077). -/
def v0_142 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Mim, .Ya, .Qaf, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Lam, .Mim, .Ha],
    [.Ra, .Ba, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Ra, .Nun, .Ya],
    [.Alif, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Nun],
    [.Ta, .Ra, .Alif, .Nun, .Ya],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Jim, .Ba, .Lam],
    [.Fa, .Alif, .Nun],
    [.Alif, .Seen, .Ta, .Qaf, .Ra],
    [.Mim, .Kaf, .Alif, .Nun, .Ha],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ta, .Ra, .Alif, .Nun, .Ya],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ta, .Jim, .Lam, .Ya],
    [.Ra, .Ba, .Ha],
    [.Lam, .Lam, .Jim, .Ba, .Lam],
    [.Jim, .Ain, .Lam, .Ha],
    [.Dal, .Kaf, .Alif],
    [.Waw, .Kha, .Ra],
    [.Mim, .Waw, .Seen, .Ya],
    [.Sad, .Ain, .Qaf, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Fa, .Alif, .Qaf],
    [.Qaf, .Alif, .Lam],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Ta, .Ba, .Ta],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_142_pair : verseCount .Arabic v0_142 = 165 ∧ verseTotal .Arabic v0_142 = 11077 := ⟨rfl, rfl⟩

/-- 7:144 (Pym 65, 5024). -/
def v0_143 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Ya],
    [.Alif, .Sad, .Tta, .Fa, .Ya, .Ta, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Ra, .Seen, .Alif, .Lam, .Alif, .Ta, .Ya],
    [.Waw, .Ba, .Kaf, .Lam, .Alif, .Mim, .Ya],
    [.Fa, .Kha, .Dhal],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ya, .Ta, .Kaf],
    [.Waw, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_143_pair : verseCount .Arabic v0_143 = 65 ∧ verseTotal .Arabic v0_143 = 5024 := ⟨rfl, rfl⟩

/-- 7:145 (Pym 89, 7386). -/
def v0_144 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ta, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Waw, .Alif, .Hha],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Mim, .Waw, .Ain, .Zah, .Ha],
    [.Waw, .Ta, .Fa, .Sad, .Ya, .Lam, .Alif],
    [.Lam, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Fa, .Kha, .Dhal, .Ha, .Alif],
    [.Ba, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Mim, .Ra],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Ya, .Alif, .Kha, .Dhal, .Waw, .Alif],
    [.Ba, .Alif, .Hha, .Seen, .Nun, .Ha, .Alif],
    [.Seen, .Alif, .Ra, .Ya, .Kaf, .Mim],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_144_pair : verseCount .Arabic v0_144 = 89 ∧ verseTotal .Arabic v0_144 = 7386 := ⟨rfl, rfl⟩

/-- 7:146 (Pym 153, 14847). -/
def v0_145 : VerseOf .Arabic := [
    [.Seen, .Alif, .Sad, .Ra, .Fa],
    [.Ain, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Waw, .Alif],
    [.Kaf, .Lam],
    [.Alif, .Ya, .Ha],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Waw, .Alif],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Ra, .Shin, .Dal],
    [.Lam, .Alif],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Waw, .Alif],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Ghain, .Ya],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_145_pair : verseCount .Arabic v0_145 = 153 ∧ verseTotal .Arabic v0_145 = 14847 := ⟨rfl, rfl⟩

/-- 7:147 (Pym 63, 4040). -/
def v0_146 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Lam, .Qaf, .Alif, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Hha, .Ba, .Tta, .Ta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Ha, .Lam],
    [.Ya, .Jim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_146_pair : verseCount .Arabic v0_146 = 63 ∧ verseTotal .Arabic v0_146 = 4040 := ⟨rfl, rfl⟩

/-- 7:148 (Pym 89, 6898). -/
def v0_147 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Kha, .Dhal],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Mim, .Nun],
    [.Hha, .Lam, .Ya, .Ha, .Mim],
    [.Ain, .Jim, .Lam, .Alif],
    [.Jim, .Seen, .Dal, .Alif],
    [.Lam, .Ha],
    [.Kha, .Waw, .Alif, .Ra],
    [.Alif, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Lam, .Mim, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Seen, .Ba, .Ya, .Lam, .Alif],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_147_pair : verseCount .Arabic v0_147 = 89 ∧ verseTotal .Arabic v0_147 = 6898 := ⟨rfl, rfl⟩

/-- 7:149 (Pym 74, 5142). -/
def v0_148 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Seen, .Qaf, .Tta],
    [.Fa, .Ya],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Ra, .Alif, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Dal],
    [.Dad, .Lam, .Waw, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ra, .Hha, .Mim, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Lam, .Nun, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_148_pair : verseCount .Arabic v0_148 = 74 ∧ verseTotal .Arabic v0_148 = 5142 := ⟨rfl, rfl⟩

/-- 7:150 (Pym 172, 13954). -/
def v0_149 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Ra, .Jim, .Ain],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Ghain, .Dad, .Ba, .Alif, .Nun],
    [.Alif, .Seen, .Fa, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ba, .Ya, .Seen, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ta, .Mim, .Waw, .Nun, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ya],
    [.Alif, .Ain, .Jim, .Lam, .Ta, .Mim],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Waw, .Alif, .Hha],
    [.Waw, .Alif, .Kha, .Dhal],
    [.Ba, .Ra, .Alif, .Seen],
    [.Alif, .Kha, .Ya, .Ha],
    [.Ya, .Jim, .Ra, .Ha],
    [.Alif, .Lam, .Ya, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Nun],
    [.Alif, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Nun, .Ya],
    [.Waw, .Kaf, .Alif, .Dal, .Waw, .Alif],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Nun, .Nun, .Ya],
    [.Fa, .Lam, .Alif],
    [.Ta, .Shin, .Mim, .Ta],
    [.Ba, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Dal, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Nun, .Ya],
    [.Mim, .Ain],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_149_pair : verseCount .Arabic v0_149 = 172 ∧ verseTotal .Arabic v0_149 = 13954 := ⟨rfl, rfl⟩

/-- 7:151 (Pym 46, 4797). -/
def v0_150 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Waw, .Lam, .Alif, .Kha, .Ya],
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Kaf],
    [.Waw, .Alif, .Nun, .Ta],
    [.Alif, .Ra, .Hha, .Mim],
    [.Alif, .Lam, .Ra, .Alif, .Hha, .Mim, .Ya, .Nun]
  ]
theorem v0_150_pair : verseCount .Arabic v0_150 = 46 ∧ verseTotal .Arabic v0_150 = 4797 := ⟨rfl, rfl⟩

/-- 7:152 (Pym 69, 7658). -/
def v0_151 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Jim, .Lam],
    [.Seen, .Ya, .Nun, .Alif, .Lam, .Ha, .Mim],
    [.Ghain, .Dad, .Ba],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Dhal, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Fa, .Ta, .Ra, .Ya, .Nun]
  ]
theorem v0_151_pair : verseCount .Arabic v0_151 = 69 ∧ verseTotal .Arabic v0_151 = 7658 := ⟨rfl, rfl⟩

/-- 7:153 (Pym 59, 4701). -/
def v0_152 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Tha, .Mim],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Alif],
    [.Waw, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Alif],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_152_pair : verseCount .Arabic v0_152 = 59 ∧ verseTotal .Arabic v0_152 = 4701 := ⟨rfl, rfl⟩

/-- 7:154 (Pym 63, 6909). -/
def v0_153 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Seen, .Kaf, .Ta],
    [.Ain, .Nun],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Ghain, .Dad, .Ba],
    [.Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Alif, .Lam, .Waw, .Alif, .Hha],
    [.Waw, .Fa, .Ya],
    [.Nun, .Seen, .Kha, .Ta, .Ha, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Lam, .Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ra, .Ha, .Ba, .Waw, .Nun]
  ]
theorem v0_153_pair : verseCount .Arabic v0_153 = 63 ∧ verseTotal .Arabic v0_153 = 6909 := ⟨rfl, rfl⟩

/-- 7:155 (Pym 170, 16808). -/
def v0_154 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ta, .Alif, .Ra],
    [.Mim, .Waw, .Seen, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Seen, .Ba, .Ain, .Ya, .Nun],
    [.Ra, .Jim, .Lam, .Alif],
    [.Lam, .Mim, .Ya, .Qaf, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Jim, .Fa, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Lam, .Waw],
    [.Shin, .Ya, .Ta],
    [.Alif, .Ha, .Lam, .Kaf, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Alif, .Ya, .Alif, .Ya],
    [.Alif, .Ta, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ain, .Lam],
    [.Alif, .Lam, .Seen, .Fa, .Ha, .Alif, .Alif],
    [.Mim, .Nun, .Alif],
    [.Alif, .Nun],
    [.Ha, .Ya],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ta, .Nun, .Ta, .Kaf],
    [.Ta, .Dad, .Lam],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Waw, .Ta, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Alif, .Nun, .Ta],
    [.Waw, .Lam, .Ya, .Nun, .Alif],
    [.Fa, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Waw, .Alif, .Ra, .Hha, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Ta],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ghain, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_154_pair : verseCount .Arabic v0_154 = 170 ∧ verseTotal .Arabic v0_154 = 16808 := ⟨rfl, rfl⟩

/-- 7:156 (Pym 129, 9579). -/
def v0_155 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kaf, .Ta, .Ba],
    [.Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Hha, .Seen, .Nun, .Ha],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Nun, .Alif],
    [.Ha, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Ain, .Dhal, .Alif, .Ba, .Ya],
    [.Alif, .Sad, .Ya, .Ba],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Alif, .Shin, .Alif, .Alif],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ya],
    [.Waw, .Seen, .Ain, .Ta],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Fa, .Seen, .Alif, .Kaf, .Ta, .Ba, .Ha, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Qaf, .Waw, .Nun],
    [.Waw, .Ya, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_155_pair : verseCount .Arabic v0_155 = 129 ∧ verseTotal .Arabic v0_155 = 9579 := ⟨rfl, rfl⟩

/-- 7:157 (Pym 222, 14854) — word-decomposed (long verse). -/
def v0_156_w0 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_156_w1 : WordOf .Arabic := [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun]
def v0_156_w2 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam]
def v0_156_w3 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Ba, .Ya]
def v0_156_w4 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Mim, .Ya]
def v0_156_w5 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya]
def v0_156_w6 : WordOf .Arabic := [.Ya, .Jim, .Dal, .Waw, .Nun, .Ha]
def v0_156_w7 : WordOf .Arabic := [.Mim, .Kaf, .Ta, .Waw, .Ba, .Alif]
def v0_156_w8 : WordOf .Arabic := [.Ain, .Nun, .Dal, .Ha, .Mim]
def v0_156_w9 : WordOf .Arabic := [.Fa, .Ya]
def v0_156_w10 : WordOf .Arabic := [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha]
def v0_156_w11 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam]
def v0_156_w12 : WordOf .Arabic := [.Ya, .Alif, .Mim, .Ra, .Ha, .Mim]
def v0_156_w13 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa]
def v0_156_w14 : WordOf .Arabic := [.Waw, .Ya, .Nun, .Ha, .Alif, .Ha, .Mim]
def v0_156_w15 : WordOf .Arabic := [.Ain, .Nun]
def v0_156_w16 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra]
def v0_156_w17 : WordOf .Arabic := [.Waw, .Ya, .Hha, .Lam]
def v0_156_w18 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_156_w19 : WordOf .Arabic := [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta]
def v0_156_w20 : WordOf .Arabic := [.Waw, .Ya, .Hha, .Ra, .Mim]
def v0_156_w21 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_156_w22 : WordOf .Arabic := [.Alif, .Lam, .Kha, .Ba, .Alif, .Ya, .Tha]
def v0_156_w23 : WordOf .Arabic := [.Waw, .Ya, .Dad, .Ain]
def v0_156_w24 : WordOf .Arabic := [.Ain, .Nun, .Ha, .Mim]
def v0_156_w25 : WordOf .Arabic := [.Alif, .Sad, .Ra, .Ha, .Mim]
def v0_156_w26 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Alif, .Ghain, .Lam, .Alif, .Lam]
def v0_156_w27 : WordOf .Arabic := [.Alif, .Lam, .Ta, .Ya]
def v0_156_w28 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Ta]
def v0_156_w29 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_156_w30 : WordOf .Arabic := [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_156_w31 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_156_w32 : WordOf .Arabic := [.Ba, .Ha]
def v0_156_w33 : WordOf .Arabic := [.Waw, .Ain, .Zay, .Ra, .Waw, .Ha]
def v0_156_w34 : WordOf .Arabic := [.Waw, .Nun, .Sad, .Ra, .Waw, .Ha]
def v0_156_w35 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif]
def v0_156_w36 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Waw, .Ra]
def v0_156_w37 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya]
def v0_156_w38 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam]
def v0_156_w39 : WordOf .Arabic := [.Mim, .Ain, .Ha]
def v0_156_w40 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_156_w41 : WordOf .Arabic := [.Ha, .Mim]
def v0_156_w42 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
def v0_156 : VerseOf .Arabic := [v0_156_w0, v0_156_w1, v0_156_w2, v0_156_w3, v0_156_w4, v0_156_w5, v0_156_w6, v0_156_w7, v0_156_w8, v0_156_w9, v0_156_w10, v0_156_w11, v0_156_w12, v0_156_w13, v0_156_w14, v0_156_w15, v0_156_w16, v0_156_w17, v0_156_w18, v0_156_w19, v0_156_w20, v0_156_w21, v0_156_w22, v0_156_w23, v0_156_w24, v0_156_w25, v0_156_w26, v0_156_w27, v0_156_w28, v0_156_w29, v0_156_w30, v0_156_w31, v0_156_w32, v0_156_w33, v0_156_w34, v0_156_w35, v0_156_w36, v0_156_w37, v0_156_w38, v0_156_w39, v0_156_w40, v0_156_w41, v0_156_w42]
theorem v0_156_pair : verseCount .Arabic v0_156 = 222 ∧ verseTotal .Arabic v0_156 = 14854 := ⟨rfl, rfl⟩

/-- 7:158 (Pym 141, 7695). -/
def v0_157 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Fa, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Lam, .Mim, .Alif, .Ta, .Ha],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_157_pair : verseCount .Arabic v0_157 = 141 ∧ verseTotal .Arabic v0_157 = 7695 := ⟨rfl, rfl⟩

/-- 7:159 (Pym 32, 803). -/
def v0_158 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Mim, .Ha],
    [.Ya, .Ha, .Dal, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ba, .Ha],
    [.Ya, .Ain, .Dal, .Lam, .Waw, .Nun]
  ]
theorem v0_158_pair : verseCount .Arabic v0_158 = 32 ∧ verseTotal .Arabic v0_158 = 803 := ⟨rfl, rfl⟩

/-- 7:160 (Pym 200, 14918). -/
def v0_159 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Tta, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Tha, .Nun, .Ta, .Ya],
    [.Ain, .Shin, .Ra, .Ha],
    [.Alif, .Seen, .Ba, .Alif, .Tta, .Alif],
    [.Alif, .Mim, .Mim, .Alif],
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Dhal],
    [.Alif, .Seen, .Ta, .Seen, .Qaf, .Alif, .Ha],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Dad, .Ra, .Ba],
    [.Ba, .Ain, .Sad, .Alif, .Kaf],
    [.Alif, .Lam, .Hha, .Jim, .Ra],
    [.Fa, .Alif, .Nun, .Ba, .Jim, .Seen, .Ta],
    [.Mim, .Nun, .Ha],
    [.Alif, .Tha, .Nun, .Ta, .Alif],
    [.Ain, .Shin, .Ra, .Ha],
    [.Ain, .Ya, .Nun, .Alif],
    [.Qaf, .Dal],
    [.Ain, .Lam, .Mim],
    [.Kaf, .Lam],
    [.Alif, .Nun, .Alif, .Seen],
    [.Mim, .Shin, .Ra, .Ba, .Ha, .Mim],
    [.Waw, .Zah, .Lam, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Mim, .Alif, .Mim],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Nun],
    [.Waw, .Alif, .Lam, .Seen, .Lam, .Waw, .Ya],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Tta, .Ya, .Ba, .Alif, .Ta],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_159_pair : verseCount .Arabic v0_159 = 200 ∧ verseTotal .Arabic v0_159 = 14918 := ⟨rfl, rfl⟩

/-- 7:161 (Pym 93, 7356). -/
def v0_160 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Seen, .Kaf, .Nun, .Waw, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Waw, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Hha, .Ya, .Tha],
    [.Shin, .Ya, .Ta, .Mim],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Hha, .Tta, .Ha],
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Alif, .Ba],
    [.Seen, .Jim, .Dal, .Alif],
    [.Nun, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Kha, .Tta, .Ya, .Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Seen, .Nun, .Zay, .Ya, .Dal],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_160_pair : verseCount .Arabic v0_160 = 93 ∧ verseTotal .Arabic v0_160 = 7356 := ⟨rfl, rfl⟩

/-- 7:162 (Pym 73, 6490). -/
def v0_161 : VerseOf .Arabic := [
    [.Fa, .Ba, .Dal, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Jim, .Zay, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_161_pair : verseCount .Arabic v0_161 = 73 ∧ verseTotal .Arabic v0_161 = 6490 := ⟨rfl, rfl⟩

/-- 7:163 (Pym 118, 10243). -/
def v0_162 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Alif, .Lam, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Hha, .Alif, .Dad, .Ra, .Ha],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Alif, .Dhal],
    [.Ya, .Ain, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Ba, .Ta],
    [.Alif, .Dhal],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Hha, .Ya, .Ta, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Seen, .Ba, .Ta, .Ha, .Mim],
    [.Shin, .Ra, .Ain, .Alif],
    [.Waw, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ba, .Ta, .Waw, .Nun],
    [.Lam, .Alif],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Ba, .Lam, .Waw, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_162_pair : verseCount .Arabic v0_162 = 118 ∧ verseTotal .Arabic v0_162 = 10243 := ⟨rfl, rfl⟩

/-- 7:164 (Pym 81, 7428). -/
def v0_163 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Mim, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Mim],
    [.Ta, .Ain, .Zah, .Waw, .Nun],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ha, .Lam, .Kaf, .Ha, .Mim],
    [.Alif, .Waw],
    [.Mim, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Ain, .Dhal, .Ra, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_163_pair : verseCount .Arabic v0_163 = 81 ∧ verseTotal .Arabic v0_163 = 7428 := ⟨rfl, rfl⟩

/-- 7:165 (Pym 79, 6898). -/
def v0_164 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Nun, .Seen, .Waw, .Alif],
    [.Mim, .Alif],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Nun, .Jim, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Ya, .Ya, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_164_pair : verseCount .Arabic v0_164 = 79 ∧ verseTotal .Arabic v0_164 = 6898 := ⟨rfl, rfl⟩

/-- 7:166 (Pym 41, 2355). -/
def v0_165 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ain, .Ta, .Waw, .Alif],
    [.Ain, .Nun],
    [.Mim, .Alif],
    [.Nun, .Ha, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Qaf, .Ra, .Dal, .Ha],
    [.Kha, .Alif, .Seen, .Ya, .Ya, .Nun]
  ]
theorem v0_165_pair : verseCount .Arabic v0_165 = 41 ∧ verseTotal .Arabic v0_165 = 2355 := ⟨rfl, rfl⟩

/-- 7:167 (Pym 80, 6786). -/
def v0_166 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ta, .Alif, .Dhal, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ya, .Ba, .Ain, .Tha, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ya, .Seen, .Waw, .Mim, .Ha, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_166_pair : verseCount .Arabic v0_166 = 80 ∧ verseTotal .Arabic v0_166 = 6786 := ⟨rfl, rfl⟩

/-- 7:168 (Pym 77, 4511). -/
def v0_167 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Tta, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Mim, .Mim, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Waw, .Nun],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Ba, .Lam, .Waw, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_167_pair : verseCount .Arabic v0_167 = 77 ∧ verseTotal .Arabic v0_167 = 4511 := ⟨rfl, rfl⟩

/-- 7:169 (Pym 172, 18921). -/
def v0_168 : VerseOf .Arabic := [
    [.Fa, .Kha, .Lam, .Fa],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Kha, .Lam, .Fa],
    [.Waw, .Ra, .Tha, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Alif, .Kha, .Dhal, .Waw, .Nun],
    [.Ain, .Ra, .Dad],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif, .Dal, .Nun, .Ya],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Seen, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ha, .Mim],
    [.Ain, .Ra, .Dad],
    [.Mim, .Tha, .Lam, .Ha],
    [.Ya, .Alif, .Kha, .Dhal, .Waw, .Ha],
    [.Alif, .Lam, .Mim],
    [.Ya, .Waw, .Kha, .Dhal],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Ya, .Tha, .Alif, .Qaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Dal, .Ra, .Seen, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Qaf, .Waw, .Nun],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_168_pair : verseCount .Arabic v0_168 = 172 ∧ verseTotal .Arabic v0_168 = 18921 := ⟨rfl, rfl⟩

/-- 7:170 (Pym 52, 3227). -/
def v0_169 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Mim, .Seen, .Kaf, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Nun, .Alif],
    [.Lam, .Alif],
    [.Nun, .Dad, .Ya, .Ain],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Mim, .Sad, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_169_pair : verseCount .Arabic v0_169 = 52 ∧ verseTotal .Arabic v0_169 = 3227 := ⟨rfl, rfl⟩

/-- 7:171 (Pym 79, 8058). -/
def v0_170 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Nun, .Ta, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Jim, .Ba, .Lam],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Ha],
    [.Zah, .Lam, .Ha],
    [.Waw, .Zah, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Ha],
    [.Waw, .Alif, .Qaf, .Ain],
    [.Ba, .Ha, .Mim],
    [.Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Ba, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_170_pair : verseCount .Arabic v0_170 = 79 ∧ verseTotal .Arabic v0_170 = 8058 := ⟨rfl, rfl⟩

/-- 7:172 (Pym 104, 9987). -/
def v0_171 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Mim, .Nun],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Mim],
    [.Dhal, .Ra, .Ya, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Shin, .Ha, .Dal, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Ta],
    [.Ba, .Ra, .Ba, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Shin, .Ha, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_171_pair : verseCount .Arabic v0_171 = 104 ∧ verseTotal .Arabic v0_171 = 9987 := ⟨rfl, rfl⟩

/-- 7:173 (Pym 64, 3627). -/
def v0_172 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Shin, .Ra, .Kaf],
    [.Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Fa, .Ta, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ain, .Lam],
    [.Alif, .Lam, .Mim, .Ba, .Tta, .Lam, .Waw, .Nun]
  ]
theorem v0_172_pair : verseCount .Arabic v0_172 = 64 ∧ verseTotal .Arabic v0_172 = 3627 := ⟨rfl, rfl⟩

/-- 7:174 (Pym 27, 1989). -/
def v0_173 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Waw, .Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_173_pair : verseCount .Arabic v0_173 = 27 ∧ verseTotal .Arabic v0_173 = 1989 := ⟨rfl, rfl⟩

/-- 7:175 (Pym 64, 5531). -/
def v0_174 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Nun, .Ba, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Nun, .Seen, .Lam, .Kha],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Ha],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Fa, .Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Waw, .Ya, .Nun]
  ]
theorem v0_174_pair : verseCount .Arabic v0_174 = 64 ∧ verseTotal .Arabic v0_174 = 5531 := ⟨rfl, rfl⟩

/-- 7:176 (Pym 132, 12351). -/
def v0_175 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Ya, .Nun, .Alif],
    [.Lam, .Ra, .Fa, .Ain, .Nun, .Alif, .Ha],
    [.Ba, .Ha, .Alif],
    [.Waw, .Lam, .Kaf, .Nun, .Ha],
    [.Alif, .Kha, .Lam, .Dal],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Ha, .Waw, .Alif, .Ha],
    [.Fa, .Mim, .Tha, .Lam, .Ha],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Kaf, .Lam, .Ba],
    [.Alif, .Nun],
    [.Ta, .Hha, .Mim, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ya, .Lam, .Ha, .Tha],
    [.Alif, .Waw],
    [.Ta, .Ta, .Ra, .Kaf, .Ha],
    [.Ya, .Lam, .Ha, .Tha],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Qaf, .Sad, .Sad],
    [.Alif, .Lam, .Qaf, .Sad, .Sad],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_175_pair : verseCount .Arabic v0_175 = 132 ∧ verseTotal .Arabic v0_175 = 12351 := ⟨rfl, rfl⟩

/-- 7:177 (Pym 47, 4151). -/
def v0_176 : VerseOf .Arabic := [
    [.Seen, .Alif, .Alif],
    [.Mim, .Tha, .Lam, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_176_pair : verseCount .Arabic v0_176 = 47 ∧ verseTotal .Arabic v0_176 = 4151 := ⟨rfl, rfl⟩

/-- 7:178 (Pym 42, 2862). -/
def v0_177 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ya, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ha, .Waw],
    [.Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Ya],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_177_pair : verseCount .Arabic v0_177 = 42 ∧ verseTotal .Arabic v0_177 = 2862 := ⟨rfl, rfl⟩

/-- 7:179 (Pym 122, 6991). -/
def v0_178 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Dhal, .Ra, .Alif, .Nun, .Alif],
    [.Lam, .Jim, .Ha, .Nun, .Mim],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Alif, .Ain, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Alif, .Dhal, .Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Kaf, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Alif, .Dad, .Lam],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_178_pair : verseCount .Arabic v0_178 = 122 ∧ verseTotal .Arabic v0_178 = 6991 := ⟨rfl, rfl⟩

/-- 7:180 (Pym 69, 3018). -/
def v0_179 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Fa, .Alif, .Dal, .Ain, .Waw, .Ha],
    [.Ba, .Ha, .Alif],
    [.Waw, .Dhal, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Lam, .Hha, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Seen, .Mim, .Alif, .Ya, .Ha],
    [.Seen, .Ya, .Jim, .Zay, .Waw, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_179_pair : verseCount .Arabic v0_179 = 69 ∧ verseTotal .Arabic v0_179 = 3018 := ⟨rfl, rfl⟩

/-- 7:181 (Pym 31, 1362). -/
def v0_180 : VerseOf .Arabic := [
    [.Waw, .Mim, .Mim, .Nun],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Mim, .Ha],
    [.Ya, .Ha, .Dal, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ba, .Ha],
    [.Ya, .Ain, .Dal, .Lam, .Waw, .Nun]
  ]
theorem v0_180_pair : verseCount .Arabic v0_180 = 31 ∧ verseTotal .Arabic v0_180 = 1362 := ⟨rfl, rfl⟩

/-- 7:182 (Pym 40, 3658). -/
def v0_181 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Seen, .Nun, .Seen, .Ta, .Dal, .Ra, .Jim, .Ha, .Mim],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_181_pair : verseCount .Arabic v0_181 = 40 ∧ verseTotal .Arabic v0_181 = 3658 := ⟨rfl, rfl⟩

/-- 7:183 (Pym 18, 757). -/
def v0_182 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Lam, .Ya],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Ya, .Dal, .Ya],
    [.Mim, .Ta, .Ya, .Nun]
  ]
theorem v0_182_pair : verseCount .Arabic v0_182 = 18 ∧ verseTotal .Arabic v0_182 = 757 := ⟨rfl, rfl⟩

/-- 7:184 (Pym 40, 2287). -/
def v0_183 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ba, .Sad, .Alif, .Hha, .Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Jim, .Nun, .Ha],
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_183_pair : verseCount .Arabic v0_183 = 40 ∧ verseTotal .Arabic v0_183 = 2287 := ⟨rfl, rfl⟩

/-- 7:185 (Pym 88, 6729). -/
def v0_184 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Mim, .Lam, .Kaf, .Waw, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Qaf, .Dal],
    [.Alif, .Qaf, .Ta, .Ra, .Ba],
    [.Alif, .Jim, .Lam, .Ha, .Mim],
    [.Fa, .Ba, .Alif, .Ya],
    [.Hha, .Dal, .Ya, .Tha],
    [.Ba, .Ain, .Dal, .Ha],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_184_pair : verseCount .Arabic v0_184 = 88 ∧ verseTotal .Arabic v0_184 = 6729 := ⟨rfl, rfl⟩

/-- 7:186 (Pym 40, 3539). -/
def v0_185 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ha, .Alif, .Dal, .Ya],
    [.Lam, .Ha],
    [.Waw, .Ya, .Dhal, .Ra, .Ha, .Mim],
    [.Fa, .Ya],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Ain, .Mim, .Ha, .Waw, .Nun]
  ]
theorem v0_185_pair : verseCount .Arabic v0_185 = 40 ∧ verseTotal .Arabic v0_185 = 3539 := ⟨rfl, rfl⟩

/-- 7:187 (Pym 153, 9506). -/
def v0_186 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Ya, .Alif, .Nun],
    [.Mim, .Ra, .Seen, .Alif, .Ha, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ha, .Alif],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ya],
    [.Lam, .Alif],
    [.Ya, .Jim, .Lam, .Ya, .Ha, .Alif],
    [.Lam, .Waw, .Qaf, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Tha, .Qaf, .Lam, .Ta],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif],
    [.Ta, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Kaf, .Alif, .Nun, .Kaf],
    [.Hha, .Fa, .Ya],
    [.Ain, .Nun, .Ha, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ha, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_186_pair : verseCount .Arabic v0_186 = 153 ∧ verseTotal .Arabic v0_186 = 9506 := ⟨rfl, rfl⟩

/-- 7:188 (Pym 104, 8656). -/
def v0_187 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Mim, .Lam, .Kaf],
    [.Lam, .Nun, .Fa, .Seen, .Ya],
    [.Nun, .Fa, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Dad, .Ra, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Nun, .Ta],
    [.Alif, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Lam, .Alif, .Seen, .Ta, .Kaf, .Tha, .Ra, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Waw, .Mim, .Alif],
    [.Mim, .Seen, .Nun, .Ya],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Waw, .Ba, .Shin, .Ya, .Ra],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_187_pair : verseCount .Arabic v0_187 = 104 ∧ verseTotal .Arabic v0_187 = 8656 := ⟨rfl, rfl⟩

/-- 7:189 (Pym 125, 9770). -/
def v0_188 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Fa, .Seen],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Waw, .Jim, .Ain, .Lam],
    [.Mim, .Nun, .Ha, .Alif],
    [.Zay, .Waw, .Jim, .Ha, .Alif],
    [.Lam, .Ya, .Seen, .Kaf, .Nun],
    [.Alif, .Lam, .Ya, .Ha, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ta, .Ghain, .Shin, .Alif, .Ha, .Alif],
    [.Hha, .Mim, .Lam, .Ta],
    [.Hha, .Mim, .Lam, .Alif],
    [.Kha, .Fa, .Ya, .Fa, .Alif],
    [.Fa, .Mim, .Ra, .Ta],
    [.Ba, .Ha],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Tha, .Qaf, .Lam, .Ta],
    [.Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ha, .Mim, .Alif],
    [.Lam, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Ta, .Nun, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Lam, .Nun, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_188_pair : verseCount .Arabic v0_188 = 125 ∧ verseTotal .Arabic v0_188 = 9770 := ⟨rfl, rfl⟩

/-- 7:190 (Pym 55, 3323). -/
def v0_189 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Jim, .Ain, .Lam, .Alif],
    [.Lam, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Fa, .Ya, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim, .Alif],
    [.Fa, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_189_pair : verseCount .Arabic v0_189 = 55 ∧ verseTotal .Arabic v0_189 = 3323 := ⟨rfl, rfl⟩

/-- 7:191 (Pym 28, 2567). -/
def v0_190 : VerseOf .Arabic := [
    [.Alif, .Ya, .Shin, .Ra, .Kaf, .Waw, .Nun],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Kha, .Lam, .Qaf, .Waw, .Nun]
  ]
theorem v0_190_pair : verseCount .Arabic v0_190 = 28 ∧ verseTotal .Arabic v0_190 = 2567 := ⟨rfl, rfl⟩

/-- 7:192 (Pym 33, 1747). -/
def v0_191 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Nun, .Sad, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_191_pair : verseCount .Arabic v0_191 = 33 ∧ verseTotal .Arabic v0_191 = 1747 := ⟨rfl, rfl⟩

/-- 7:193 (Pym 56, 3181). -/
def v0_192 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Lam, .Alif],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Kaf, .Mim],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dal, .Ain, .Waw, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Alif, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Mim, .Ta, .Waw, .Nun]
  ]
theorem v0_192_pair : verseCount .Arabic v0_192 = 56 ∧ verseTotal .Arabic v0_192 = 3181 := ⟨rfl, rfl⟩

/-- 7:194 (Pym 64, 4011). -/
def v0_193 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Ba, .Alif, .Dal],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Fa, .Lam, .Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_193_pair : verseCount .Arabic v0_193 = 64 ∧ verseTotal .Arabic v0_193 = 4011 := ⟨rfl, rfl⟩

/-- 7:195 (Pym 99, 6106). -/
def v0_194 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ha, .Mim],
    [.Alif, .Ra, .Jim, .Lam],
    [.Ya, .Mim, .Shin, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ya, .Dal],
    [.Ya, .Ba, .Tta, .Shin, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ain, .Ya, .Nun],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Alif, .Dhal, .Alif, .Nun],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Shin, .Ra, .Kaf, .Alif, .Alif, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Kaf, .Ya, .Dal, .Waw, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ta, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_194_pair : verseCount .Arabic v0_194 = 99 ∧ verseTotal .Arabic v0_194 = 6106 := ⟨rfl, rfl⟩

/-- 7:196 (Pym 39, 2148). -/
def v0_195 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Waw, .Lam, .Ya, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Zay, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Ha, .Waw],
    [.Ya, .Ta, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_195_pair : verseCount .Arabic v0_195 = 39 ∧ verseTotal .Arabic v0_195 = 2148 := ⟨rfl, rfl⟩

/-- 7:197 (Pym 47, 3207). -/
def v0_196 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_196_pair : verseCount .Arabic v0_196 = 47 ∧ verseTotal .Arabic v0_196 = 3207 := ⟨rfl, rfl⟩

/-- 7:198 (Pym 52, 3260). -/
def v0_197 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Alif],
    [.Waw, .Ta, .Ra, .Alif, .Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_197_pair : verseCount .Arabic v0_197 = 52 ∧ verseTotal .Arabic v0_197 = 3260 := ⟨rfl, rfl⟩

/-- 7:199 (Pym 32, 3444). -/
def v0_198 : VerseOf .Arabic := [
    [.Kha, .Dhal],
    [.Alif, .Lam, .Ain, .Fa, .Waw],
    [.Waw, .Alif, .Mim, .Ra],
    [.Ba, .Alif, .Lam, .Ain, .Ra, .Fa],
    [.Waw, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Nun]
  ]
theorem v0_198_pair : verseCount .Arabic v0_198 = 32 ∧ verseTotal .Arabic v0_198 = 3444 := ⟨rfl, rfl⟩

/-- 7:200 (Pym 44, 4498). -/
def v0_199 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Ya, .Nun, .Zay, .Ghain, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Nun, .Zay, .Ghain],
    [.Fa, .Alif, .Seen, .Ta, .Ain, .Dhal],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_199_pair : verseCount .Arabic v0_199 = 44 ∧ verseTotal .Arabic v0_199 = 4498 := ⟨rfl, rfl⟩

/-- 7:201 (Pym 50, 5330). -/
def v0_200 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Seen, .Ha, .Mim],
    [.Tta, .Alif, .Ya, .Fa],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Mim, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_200_pair : verseCount .Arabic v0_200 = 50 ∧ verseTotal .Arabic v0_200 = 5330 := ⟨rfl, rfl⟩

/-- 7:202 (Pym 31, 3022). -/
def v0_201 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Mim, .Dal, .Waw, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ghain, .Ya],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_201_pair : verseCount .Arabic v0_201 = 31 ∧ verseTotal .Arabic v0_201 = 3022 := ⟨rfl, rfl⟩

/-- 7:203 (Pym 89, 5765). -/
def v0_202 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Mim],
    [.Ta, .Alif, .Ta, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Jim, .Ta, .Ba, .Ya, .Ta, .Ha, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Ta, .Ba, .Ain],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Sad, .Alif, .Ya, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_202_pair : verseCount .Arabic v0_202 = 89 ∧ verseTotal .Arabic v0_202 = 5765 := ⟨rfl, rfl⟩

/-- 7:204 (Pym 41, 3541). -/
def v0_203 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ra, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Fa, .Alif, .Seen, .Ta, .Mim, .Ain, .Waw, .Alif],
    [.Lam, .Ha],
    [.Waw, .Alif, .Nun, .Sad, .Ta, .Waw, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_203_pair : verseCount .Arabic v0_203 = 41 ∧ verseTotal .Arabic v0_203 = 3541 := ⟨rfl, rfl⟩

/-- 7:205 (Pym 69, 7184). -/
def v0_204 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Ya],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Ta, .Dad, .Ra, .Ain, .Alif],
    [.Waw, .Kha, .Ya, .Fa, .Ha],
    [.Waw, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Ha, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ba, .Alif, .Lam, .Ghain, .Dal, .Waw],
    [.Waw, .Alif, .Lam, .Alif, .Sad, .Alif, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_204_pair : verseCount .Arabic v0_204 = 69 ∧ verseTotal .Arabic v0_204 = 7184 := ⟨rfl, rfl⟩

/-- 7:206 (Pym 48, 2890). -/
def v0_205 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun],
    [.Ain, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ta, .Ha],
    [.Waw, .Ya, .Seen, .Ba, .Hha, .Waw, .Nun, .Ha],
    [.Waw, .Lam, .Ha],
    [.Ya, .Seen, .Jim, .Dal, .Waw, .Nun]
  ]
theorem v0_205_pair : verseCount .Arabic v0_205 = 48 ∧ verseTotal .Arabic v0_205 = 2890 := ⟨rfl, rfl⟩
