/-!
# The Tapestry — Quran 006, part 1 of 1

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


/-- 6:1 (Pym 88, 7843). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Nun, .Waw, .Ra],
    [.Tha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ain, .Dal, .Lam, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 88 ∧ verseTotal .Arabic v0_0 = 7843 := ⟨rfl, rfl⟩

/-- 6:2 (Pym 49, 5632). -/
def v0_1 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun],
    [.Tha, .Mim],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Jim, .Lam, .Alif],
    [.Waw, .Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Ain, .Nun, .Dal, .Ha],
    [.Tha, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ta, .Mim, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 49 ∧ verseTotal .Arabic v0_1 = 5632 := ⟨rfl, rfl⟩

/-- 6:3 (Pym 52, 3319). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Ain, .Lam, .Mim],
    [.Seen, .Ra, .Kaf, .Mim],
    [.Waw, .Jim, .Ha, .Ra, .Kaf, .Mim],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 52 ∧ verseTotal .Arabic v0_2 = 3319 := ⟨rfl, rfl⟩

/-- 6:4 (Pym 42, 3164). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Ain, .Ra, .Dad, .Ya, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 42 ∧ verseTotal .Arabic v0_3 = 3164 := ⟨rfl, rfl⟩

/-- 6:5 (Pym 53, 2596). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 53 ∧ verseTotal .Arabic v0_4 = 2596 := ⟨rfl, rfl⟩

/-- 6:6 (Pym 138, 8756). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Nun],
    [.Mim, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Nun, .Mim, .Kaf, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Dal, .Ra, .Alif, .Ra, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Mim],
    [.Fa, .Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Shin, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Qaf, .Ra, .Nun, .Alif],
    [.Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 138 ∧ verseTotal .Arabic v0_5 = 8756 := ⟨rfl, rfl⟩

/-- 6:7 (Pym 66, 3905). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Ra, .Tta, .Alif, .Seen],
    [.Fa, .Lam, .Mim, .Seen, .Waw, .Ha],
    [.Ba, .Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Lam, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 66 ∧ verseTotal .Arabic v0_6 = 3905 := ⟨rfl, rfl⟩

/-- 6:8 (Pym 53, 3775). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Lam, .Kaf, .Alif],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 53 ∧ verseTotal .Arabic v0_7 = 3775 := ⟨rfl, rfl⟩

/-- 6:9 (Pym 44, 1248). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Mim, .Lam, .Kaf, .Alif],
    [.Lam, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Ra, .Jim, .Lam, .Alif],
    [.Waw, .Lam, .Lam, .Ba, .Seen, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Lam, .Ba, .Seen, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 44 ∧ verseTotal .Arabic v0_8 = 1248 := ⟨rfl, rfl⟩

/-- 6:10 (Pym 56, 3815). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Seen, .Ta, .Ha, .Zay, .Ya],
    [.Ba, .Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Hha, .Alif, .Qaf],
    [.Ba, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Seen, .Kha, .Ra, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 56 ∧ verseTotal .Arabic v0_9 = 3815 := ⟨rfl, rfl⟩

/-- 6:11 (Pym 41, 4439). -/
def v0_10 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Tha, .Mim],
    [.Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 41 ∧ verseTotal .Arabic v0_10 = 4439 := ⟨rfl, rfl⟩

/-- 6:12 (Pym 100, 6261). -/
def v0_11 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Mim, .Nun],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Lam],
    [.Lam, .Lam, .Ha],
    [.Kaf, .Ta, .Ba],
    [.Ain, .Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Ya, .Jim, .Mim, .Ain, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 100 ∧ verseTotal .Arabic v0_11 = 6261 := ⟨rfl, rfl⟩

/-- 6:13 (Pym 37, 1105). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha],
    [.Mim, .Alif],
    [.Seen, .Kaf, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 37 ∧ verseTotal .Arabic v0_12 = 1105 := ⟨rfl, rfl⟩

/-- 6:14 (Pym 92, 7856). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Waw, .Lam, .Ya, .Alif],
    [.Fa, .Alif, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Ya, .Tta, .Ain, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Tta, .Ain, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Alif, .Waw, .Lam],
    [.Mim, .Nun],
    [.Alif, .Seen, .Lam, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 92 ∧ verseTotal .Arabic v0_13 = 7856 := ⟨rfl, rfl⟩

/-- 6:15 (Pym 29, 3555). -/
def v0_14 : VerseOf .Arabic := [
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
theorem v0_14_pair : verseCount .Arabic v0_14 = 29 ∧ verseTotal .Arabic v0_14 = 3555 := ⟨rfl, rfl⟩

/-- 6:16 (Pym 36, 2811). -/
def v0_15 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ya, .Sad, .Ra, .Fa],
    [.Ain, .Nun, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Fa, .Qaf, .Dal],
    [.Ra, .Hha, .Mim, .Ha],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 36 ∧ verseTotal .Arabic v0_15 = 2811 := ⟨rfl, rfl⟩

/-- 6:17 (Pym 56, 3840). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Mim, .Seen, .Seen, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Dad, .Ra],
    [.Fa, .Lam, .Alif],
    [.Kaf, .Alif, .Shin, .Fa],
    [.Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Waw, .Alif, .Nun],
    [.Ya, .Mim, .Seen, .Seen, .Kaf],
    [.Ba, .Kha, .Ya, .Ra],
    [.Fa, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 56 ∧ verseTotal .Arabic v0_16 = 3840 := ⟨rfl, rfl⟩

/-- 6:18 (Pym 32, 1591). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Qaf, .Alif, .Ha, .Ra],
    [.Fa, .Waw, .Qaf],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 32 ∧ verseTotal .Arabic v0_17 = 1591 := ⟨rfl, rfl⟩

/-- 6:19 (Pym 137, 9182). -/
def v0_18 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ya],
    [.Shin, .Ya, .Alif],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Shin, .Ha, .Alif, .Dal, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Alif, .Nun, .Dhal, .Ra, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ba, .Lam, .Ghain],
    [.Alif, .Ya, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Shin, .Ha, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Alif, .Kha, .Ra, .Ya],
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Shin, .Ha, .Dal],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Waw, .Alif, .Nun, .Nun, .Ya],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 137 ∧ verseTotal .Arabic v0_18 = 9182 := ⟨rfl, rfl⟩

/-- 6:20 (Pym 68, 4962). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 68 ∧ verseTotal .Arabic v0_19 = 4962 := ⟨rfl, rfl⟩

/-- 6:21 (Pym 54, 5208). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 54 ∧ verseTotal .Arabic v0_20 = 5208 := ⟨rfl, rfl⟩

/-- 6:22 (Pym 57, 5385). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Nun, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Tha, .Mim],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Alif, .Ya, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Zay, .Ain, .Mim, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 57 ∧ verseTotal .Arabic v0_21 = 5385 := ⟨rfl, rfl⟩

/-- 6:23 (Pym 43, 3333). -/
def v0_22 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Fa, .Ta, .Nun, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 43 ∧ verseTotal .Arabic v0_22 = 3333 := ⟨rfl, rfl⟩

/-- 6:24 (Pym 41, 4202). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 41 ∧ verseTotal .Arabic v0_23 = 4202 := ⟨rfl, rfl⟩

/-- 6:25 (Pym 133, 7067). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Seen, .Ta, .Mim, .Ain],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Kaf, .Nun, .Ha],
    [.Alif, .Nun],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Ha],
    [.Waw, .Fa, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Ra, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Waw, .Alif],
    [.Kaf, .Lam],
    [.Alif, .Ya, .Ha],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Kaf],
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun, .Kaf],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 133 ∧ verseTotal .Arabic v0_24 = 7067 := ⟨rfl, rfl⟩

/-- 6:26 (Pym 47, 1674). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Ha, .Mim],
    [.Ya, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun, .Ha],
    [.Waw, .Ya, .Nun, .Alif, .Waw, .Nun],
    [.Ain, .Nun, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ha, .Lam, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 47 ∧ verseTotal .Arabic v0_25 = 1674 := ⟨rfl, rfl⟩

/-- 6:27 (Pym 68, 4837). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ta, .Ra, .Ya],
    [.Alif, .Dhal],
    [.Waw, .Qaf, .Fa, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Alif],
    [.Nun, .Ra, .Dal],
    [.Waw, .Lam, .Alif],
    [.Nun, .Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Nun, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 68 ∧ verseTotal .Arabic v0_26 = 4837 := ⟨rfl, rfl⟩

/-- 6:28 (Pym 60, 2735). -/
def v0_27 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ba, .Dal, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kha, .Fa, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Waw],
    [.Ra, .Dal, .Waw, .Alif],
    [.Lam, .Ain, .Alif, .Dal, .Waw, .Alif],
    [.Lam, .Mim, .Alif],
    [.Nun, .Ha, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 60 ∧ verseTotal .Arabic v0_27 = 2735 := ⟨rfl, rfl⟩

/-- 6:29 (Pym 39, 1643). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Ya],
    [.Alif, .Lam, .Alif],
    [.Hha, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Ba, .Ain, .Waw, .Tha, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 39 ∧ verseTotal .Arabic v0_28 = 1643 := ⟨rfl, rfl⟩

/-- 6:30 (Pym 76, 6558). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ta, .Ra, .Ya],
    [.Alif, .Dhal],
    [.Waw, .Qaf, .Fa, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Ya, .Seen],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Waw, .Ra, .Ba, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 76 ∧ verseTotal .Arabic v0_29 = 6558 := ⟨rfl, rfl⟩

/-- 6:31 (Pym 111, 9412). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Kha, .Seen, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Lam, .Qaf, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Hha, .Seen, .Ra, .Ta, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Fa, .Ra, .Tta, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Hha, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Waw, .Zay, .Alif, .Ra, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Zay, .Ra, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 111 ∧ verseTotal .Arabic v0_30 = 9412 := ⟨rfl, rfl⟩

/-- 6:32 (Pym 60, 4451). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ain, .Ba],
    [.Waw, .Lam, .Ha, .Waw],
    [.Waw, .Lam, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Qaf, .Waw, .Nun],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 60 ∧ verseTotal .Arabic v0_31 = 4451 := ⟨rfl, rfl⟩

/-- 6:33 (Pym 66, 4162). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Nun, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Ha],
    [.Lam, .Ya, .Hha, .Zay, .Nun, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Nun, .Kaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Hha, .Dal, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 66 ∧ verseTotal .Arabic v0_32 = 4162 := ⟨rfl, rfl⟩

/-- 6:34 (Pym 90, 6458). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Waw, .Dhal, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Nun, .Sad, .Ra, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Mim, .Ba, .Dal, .Lam],
    [.Lam, .Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Nun, .Ba, .Alif],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 90 ∧ verseTotal .Arabic v0_33 = 6458 := ⟨rfl, rfl⟩

/-- 6:35 (Pym 114, 8814). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Kaf, .Ba, .Ra],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Ain, .Ra, .Alif, .Dad, .Ha, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta],
    [.Alif, .Nun],
    [.Ta, .Ba, .Ta, .Ghain, .Ya],
    [.Nun, .Fa, .Qaf, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Waw],
    [.Seen, .Lam, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Ha],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Jim, .Mim, .Ain, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 114 ∧ verseTotal .Arabic v0_34 = 8814 := ⟨rfl, rfl⟩

/-- 6:36 (Pym 50, 3715). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Ya, .Ba, .Ain, .Tha, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 50 ∧ verseTotal .Arabic v0_35 = 3715 := ⟨rfl, rfl⟩

/-- 6:37 (Pym 67, 2661). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ya, .Nun, .Zay, .Lam],
    [.Alif, .Ya, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 67 ∧ verseTotal .Arabic v0_36 = 2661 := ⟨rfl, rfl⟩

/-- 6:38 (Pym 82, 5309). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Tta, .Alif, .Ya, .Ra],
    [.Ya, .Tta, .Ya, .Ra],
    [.Ba, .Jim, .Nun, .Alif, .Hha, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Mim],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ra, .Tta, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 82 ∧ verseTotal .Arabic v0_37 = 5309 := ⟨rfl, rfl⟩

/-- 6:39 (Pym 71, 6608). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Sad, .Mim],
    [.Waw, .Ba, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dad, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Jim, .Ain, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 71 ∧ verseTotal .Arabic v0_38 = 6608 := ⟨rfl, rfl⟩

/-- 6:40 (Pym 62, 5812). -/
def v0_39 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw],
    [.Alif, .Ta, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 62 ∧ verseTotal .Arabic v0_39 = 5812 := ⟨rfl, rfl⟩

/-- 6:41 (Pym 46, 3628). -/
def v0_40 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Ya, .Alif, .Ha],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Kaf, .Shin, .Fa],
    [.Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Waw, .Ta, .Nun, .Seen, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 46 ∧ verseTotal .Arabic v0_40 = 3628 := ⟨rfl, rfl⟩

/-- 6:42 (Pym 57, 5171). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Seen, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Dad, .Ra, .Alif, .Alif],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dad, .Ra, .Ain, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 57 ∧ verseTotal .Arabic v0_41 = 5171 := ⟨rfl, rfl⟩

/-- 6:43 (Pym 63, 4212). -/
def v0_42 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Ta, .Dad, .Ra, .Ain, .Waw, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Qaf, .Seen, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Zay, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 63 ∧ verseTotal .Arabic v0_42 = 4212 := ⟨rfl, rfl⟩

/-- 6:44 (Pym 79, 8001). -/
def v0_43 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Nun, .Seen, .Waw, .Alif],
    [.Mim, .Alif],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Ta, .Hha, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ba, .Waw, .Alif, .Ba],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Kha, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Mim, .Ba, .Lam, .Seen, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 79 ∧ verseTotal .Arabic v0_43 = 8001 := ⟨rfl, rfl⟩

/-- 6:45 (Pym 42, 2999). -/
def v0_44 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Tta, .Ain],
    [.Dal, .Alif, .Ba, .Ra],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 42 ∧ verseTotal .Arabic v0_44 = 2999 := ⟨rfl, rfl⟩

/-- 6:46 (Pym 90, 8983). -/
def v0_45 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ain, .Kaf, .Mim],
    [.Waw, .Alif, .Ba, .Sad, .Alif, .Ra, .Kaf, .Mim],
    [.Waw, .Kha, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Nun, .Sad, .Ra, .Fa],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Tha, .Mim],
    [.Ha, .Mim],
    [.Ya, .Sad, .Dal, .Fa, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 90 ∧ verseTotal .Arabic v0_45 = 8983 := ⟨rfl, rfl⟩

/-- 6:47 (Pym 56, 5148). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Alif, .Waw],
    [.Jim, .Ha, .Ra, .Ha],
    [.Ha, .Lam],
    [.Ya, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 56 ∧ verseTotal .Arabic v0_46 = 5148 := ⟨rfl, rfl⟩

/-- 6:48 (Pym 64, 4059). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Nun, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ba, .Shin, .Ra, .Ya, .Nun],
    [.Waw, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun],
    [.Fa, .Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Fa, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 64 ∧ verseTotal .Arabic v0_47 = 4059 := ⟨rfl, rfl⟩

/-- 6:49 (Pym 43, 3377). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ya, .Mim, .Seen, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 43 ∧ verseTotal .Arabic v0_48 = 3377 := ⟨rfl, rfl⟩

/-- 6:50 (Pym 103, 5974). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Nun, .Dal, .Ya],
    [.Kha, .Zay, .Alif, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Lam, .Alif],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Alif, .Ain, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Ba, .Sad, .Ya, .Ra],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 103 ∧ verseTotal .Arabic v0_49 = 5974 := ⟨rfl, rfl⟩

/-- 6:51 (Pym 65, 4980). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Dhal, .Ra],
    [.Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Hha, .Shin, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Shin, .Fa, .Ya, .Ain],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 65 ∧ verseTotal .Arabic v0_50 = 4980 := ⟨rfl, rfl⟩

/-- 6:52 (Pym 105, 7595). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Tta, .Ra, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ghain, .Dal, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Ain, .Shin, .Ya],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Waw, .Jim, .Ha, .Ha],
    [.Mim, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Hha, .Seen, .Alif, .Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Hha, .Seen, .Alif, .Ba, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ta, .Tta, .Ra, .Dal, .Ha, .Mim],
    [.Fa, .Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 105 ∧ verseTotal .Arabic v0_51 = 7595 := ⟨rfl, rfl⟩

/-- 6:53 (Pym 71, 4763). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Fa, .Ta, .Nun, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ba, .Ba, .Ain, .Dad],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Ha, .Waw, .Lam, .Alif, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 71 ∧ verseTotal .Arabic v0_52 = 4763 := ⟨rfl, rfl⟩

/-- 6:54 (Pym 108, 7414). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Qaf, .Lam],
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Kaf, .Ta, .Ba],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Ha],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ba, .Jim, .Ha, .Alif, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 108 ∧ verseTotal .Arabic v0_53 = 7414 := ⟨rfl, rfl⟩

/-- 6:55 (Pym 35, 2903). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Waw, .Lam, .Ta, .Seen, .Ta, .Ba, .Ya, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 35 ∧ verseTotal .Arabic v0_54 = 2903 := ⟨rfl, rfl⟩

/-- 6:56 (Pym 74, 5824). -/
def v0_55 : VerseOf .Arabic := [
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
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Kaf, .Mim],
    [.Qaf, .Dal],
    [.Dad, .Lam, .Lam, .Ta],
    [.Alif, .Dhal, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 74 ∧ verseTotal .Arabic v0_55 = 5824 := ⟨rfl, rfl⟩

/-- 6:57 (Pym 77, 4792). -/
def v0_56 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ya],
    [.Waw, .Kaf, .Dhal, .Ba, .Ta, .Mim],
    [.Ba, .Ha],
    [.Mim, .Alif],
    [.Ain, .Nun, .Dal, .Ya],
    [.Mim, .Alif],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Lam, .Lam, .Ha],
    [.Ya, .Qaf, .Sad],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Fa, .Alif, .Sad, .Lam, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 77 ∧ verseTotal .Arabic v0_56 = 4792 := ⟨rfl, rfl⟩

/-- 6:58 (Pym 59, 4107). -/
def v0_57 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Ain, .Nun, .Dal, .Ya],
    [.Mim, .Alif],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun],
    [.Ba, .Ha],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 59 ∧ verseTotal .Arabic v0_57 = 4107 := ⟨rfl, rfl⟩

/-- 6:59 (Pym 113, 7459). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Ain, .Nun, .Dal, .Ha],
    [.Mim, .Fa, .Alif, .Ta, .Hha],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Waw, .Mim, .Alif],
    [.Ta, .Seen, .Qaf, .Tta],
    [.Mim, .Nun],
    [.Waw, .Ra, .Qaf, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Hha, .Ba, .Ha],
    [.Fa, .Ya],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ra, .Tta, .Ba],
    [.Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ba, .Seen],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 113 ∧ verseTotal .Arabic v0_58 = 7459 := ⟨rfl, rfl⟩

/-- 6:60 (Pym 95, 7746). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ta, .Waw, .Fa, .Alif, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Jim, .Ra, .Hha, .Ta, .Mim],
    [.Ba, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Tha, .Mim],
    [.Ya, .Ba, .Ain, .Tha, .Kaf, .Mim],
    [.Fa, .Ya, .Ha],
    [.Lam, .Ya, .Qaf, .Dad, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 95 ∧ verseTotal .Arabic v0_59 = 7746 := ⟨rfl, rfl⟩

/-- 6:61 (Pym 71, 5435). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Qaf, .Alif, .Ha, .Ra],
    [.Fa, .Waw, .Qaf],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ya, .Ra, .Seen, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Hha, .Fa, .Zah, .Ha],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Hha, .Dal, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Ta, .Waw, .Fa, .Ta, .Ha],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Ra, .Tta, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 71 ∧ verseTotal .Arabic v0_60 = 5435 := ⟨rfl, rfl⟩

/-- 6:62 (Pym 48, 1795). -/
def v0_61 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ra, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Lam, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Waw, .Ha, .Waw],
    [.Alif, .Seen, .Ra, .Ain],
    [.Alif, .Lam, .Hha, .Alif, .Seen, .Ba, .Ya, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 48 ∧ verseTotal .Arabic v0_61 = 1795 := ⟨rfl, rfl⟩

/-- 6:63 (Pym 73, 6905). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Ya, .Nun, .Jim, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ta, .Dal, .Ain, .Waw, .Nun, .Ha],
    [.Ta, .Dad, .Ra, .Ain, .Alif],
    [.Waw, .Kha, .Fa, .Ya, .Ha],
    [.Lam, .Ya, .Nun],
    [.Alif, .Nun, .Jim, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Lam, .Nun, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 73 ∧ verseTotal .Arabic v0_62 = 6905 := ⟨rfl, rfl⟩

/-- 6:64 (Pym 36, 2800). -/
def v0_63 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Nun, .Jim, .Ya, .Kaf, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Lam],
    [.Kaf, .Ra, .Ba],
    [.Tha, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 36 ∧ verseTotal .Arabic v0_63 = 2800 := ⟨rfl, rfl⟩

/-- 6:65 (Pym 105, 9492). -/
def v0_64 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Alif, .Lam, .Qaf, .Alif, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ya, .Ba, .Ain, .Tha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta],
    [.Alif, .Ra, .Jim, .Lam, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Ya, .Lam, .Ba, .Seen, .Kaf, .Mim],
    [.Shin, .Ya, .Ain, .Alif],
    [.Waw, .Ya, .Dhal, .Ya, .Qaf],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ba, .Alif, .Seen],
    [.Ba, .Ain, .Dad],
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Nun, .Sad, .Ra, .Fa],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 105 ∧ verseTotal .Arabic v0_64 = 9492 := ⟨rfl, rfl⟩

/-- 6:66 (Pym 32, 1915). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Ba],
    [.Ba, .Ha],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Qaf, .Lam],
    [.Lam, .Seen, .Ta],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 32 ∧ verseTotal .Arabic v0_65 = 1915 := ⟨rfl, rfl⟩

/-- 6:67 (Pym 21, 1681). -/
def v0_66 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Lam],
    [.Nun, .Ba, .Alif],
    [.Mim, .Seen, .Ta, .Qaf, .Ra],
    [.Waw, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 21 ∧ verseTotal .Arabic v0_66 = 1681 := ⟨rfl, rfl⟩

/-- 6:68 (Pym 103, 12839). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Ya, .Ta],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Waw, .Dad, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Kha, .Waw, .Dad, .Waw, .Alif],
    [.Fa, .Ya],
    [.Hha, .Dal, .Ya, .Tha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Waw, .Alif, .Mim, .Alif],
    [.Ya, .Nun, .Seen, .Ya, .Nun, .Kaf],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ta, .Qaf, .Ain, .Dal],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Ya],
    [.Mim, .Ain],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 103 ∧ verseTotal .Arabic v0_67 = 12839 := ⟨rfl, rfl⟩

/-- 6:69 (Pym 47, 3898). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Qaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Hha, .Seen, .Alif, .Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 47 ∧ verseTotal .Arabic v0_68 = 3898 := ⟨rfl, rfl⟩

/-- 6:70 (Pym 175, 13914). -/
def v0_69 : VerseOf .Arabic := [
    [.Waw, .Dhal, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Lam, .Ain, .Ba, .Alif],
    [.Waw, .Lam, .Ha, .Waw, .Alif],
    [.Waw, .Ghain, .Ra, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Dhal, .Kaf, .Ra],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Ta, .Ba, .Seen, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Shin, .Fa, .Ya, .Ain],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Dal, .Lam],
    [.Kaf, .Lam],
    [.Ain, .Dal, .Lam],
    [.Lam, .Alif],
    [.Ya, .Waw, .Kha, .Dhal],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ba, .Seen, .Lam, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ra, .Alif, .Ba],
    [.Mim, .Nun],
    [.Hha, .Mim, .Ya, .Mim],
    [.Waw, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 175 ∧ verseTotal .Arabic v0_69 = 13914 := ⟨rfl, rfl⟩

/-- 6:71 (Pym 160, 8981). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Dal, .Ain, .Waw],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Dad, .Ra, .Nun, .Alif],
    [.Waw, .Nun, .Ra, .Dal],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ain, .Qaf, .Alif, .Ba, .Nun, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Ha, .Dal, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Seen, .Ta, .Ha, .Waw, .Ta, .Ha],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Hha, .Ya, .Ra, .Alif, .Nun],
    [.Lam, .Ha],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Ya, .Dal, .Ain, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Alif, .Ya, .Ta, .Nun, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Alif, .Mim, .Ra, .Nun, .Alif],
    [.Lam, .Nun, .Seen, .Lam, .Mim],
    [.Lam, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 160 ∧ verseTotal .Arabic v0_70 = 8981 := ⟨rfl, rfl⟩

/-- 6:72 (Pym 38, 2658). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 38 ∧ verseTotal .Arabic v0_71 = 2658 := ⟨rfl, rfl⟩

/-- 6:73 (Pym 106, 7810). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun],
    [.Qaf, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Ya, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 106 ∧ verseTotal .Arabic v0_72 = 7810 := ⟨rfl, rfl⟩

/-- 6:74 (Pym 58, 5186). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Alif, .Zay, .Ra],
    [.Alif, .Ta, .Ta, .Kha, .Dhal],
    [.Alif, .Sad, .Nun, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Ha, .Ha],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Alif, .Kaf],
    [.Waw, .Qaf, .Waw, .Mim, .Kaf],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 58 ∧ verseTotal .Arabic v0_73 = 5186 := ⟨rfl, rfl⟩

/-- 6:75 (Pym 50, 3867). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Ra, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Mim, .Lam, .Kaf, .Waw, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Ya, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Qaf, .Nun, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 50 ∧ verseTotal .Arabic v0_74 = 3867 := ⟨rfl, rfl⟩

/-- 6:76 (Pym 54, 2366). -/
def v0_75 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Ra, .Alif, .Ya],
    [.Kaf, .Waw, .Kaf, .Ba, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Ra, .Ba, .Ya],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Fa, .Lam],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Alif, .Hha, .Ba],
    [.Alif, .Lam, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 54 ∧ verseTotal .Arabic v0_75 = 2366 := ⟨rfl, rfl⟩

/-- 6:77 (Pym 69, 4983). -/
def v0_76 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ya],
    [.Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Ba, .Alif, .Zay, .Ghain, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Ra, .Ba, .Ya],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Fa, .Lam],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ha, .Dal, .Nun, .Ya],
    [.Ra, .Ba, .Ya],
    [.Lam, .Alif, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 69 ∧ verseTotal .Arabic v0_76 = 4983 := ⟨rfl, rfl⟩

/-- 6:78 (Pym 65, 6067). -/
def v0_77 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ya],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Ba, .Alif, .Zay, .Ghain, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Ra, .Ba, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Fa, .Lam, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun, .Ya],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 65 ∧ verseTotal .Arabic v0_77 = 6067 := ⟨rfl, rfl⟩

/-- 6:79 (Pym 53, 4124). -/
def v0_78 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Waw, .Jim, .Ha, .Ta],
    [.Waw, .Jim, .Ha, .Ya],
    [.Lam, .Lam, .Dhal, .Ya],
    [.Fa, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 53 ∧ verseTotal .Arabic v0_78 = 4124 := ⟨rfl, rfl⟩

/-- 6:80 (Pym 92, 6519). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Hha, .Alif, .Jim, .Ha],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ta, .Hha, .Alif, .Jim, .Waw, .Nun, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Ha, .Dal, .Alif, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Kha, .Alif, .Fa],
    [.Mim, .Alif],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Nun],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Ra, .Ba, .Ya],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Seen, .Ain],
    [.Ra, .Ba, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Mim, .Alif],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 92 ∧ verseTotal .Arabic v0_79 = 6519 := ⟨rfl, rfl⟩

/-- 6:81 (Pym 93, 6612). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ya, .Fa],
    [.Alif, .Kha, .Alif, .Fa],
    [.Mim, .Alif],
    [.Alif, .Shin, .Ra, .Kaf, .Ta, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Shin, .Ra, .Kaf, .Ta, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ba, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Fa, .Alif, .Ya],
    [.Alif, .Lam, .Fa, .Ra, .Ya, .Qaf, .Ya, .Nun],
    [.Alif, .Hha, .Qaf],
    [.Ba, .Alif, .Lam, .Alif, .Mim, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 93 ∧ verseTotal .Arabic v0_80 = 6612 := ⟨rfl, rfl⟩

/-- 6:82 (Pym 52, 3013). -/
def v0_81 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Lam, .Ba, .Seen, .Waw, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Ba, .Zah, .Lam, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Nun],
    [.Waw, .Ha, .Mim],
    [.Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 52 ∧ verseTotal .Arabic v0_81 = 3013 := ⟨rfl, rfl⟩

/-- 6:83 (Pym 58, 3857). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Ta, .Lam, .Kaf],
    [.Hha, .Jim, .Ta, .Nun, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Nun, .Ra, .Fa, .Ain],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Mim, .Nun],
    [.Nun, .Shin, .Alif, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Hha, .Kaf, .Ya, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 58 ∧ verseTotal .Arabic v0_82 = 3857 := ⟨rfl, rfl⟩

/-- 6:84 (Pym 100, 4254). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Kaf, .Lam, .Alif],
    [.Ha, .Dal, .Ya, .Nun, .Alif],
    [.Waw, .Nun, .Waw, .Hha, .Alif],
    [.Ha, .Dal, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ta, .Ha],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Waw, .Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Alif, .Ya, .Waw, .Ba],
    [.Waw, .Ya, .Waw, .Seen, .Fa],
    [.Waw, .Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 100 ∧ verseTotal .Arabic v0_83 = 4254 := ⟨rfl, rfl⟩

/-- 6:85 (Pym 34, 912). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Zay, .Kaf, .Ra, .Ya, .Alif],
    [.Waw, .Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ain, .Ya, .Seen, .Ya],
    [.Waw, .Alif, .Lam, .Ya, .Alif, .Seen],
    [.Kaf, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 34 ∧ verseTotal .Arabic v0_84 = 912 := ⟨rfl, rfl⟩

/-- 6:86 (Pym 44, 1939). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Ya, .Seen, .Ain],
    [.Waw, .Ya, .Waw, .Nun, .Seen],
    [.Waw, .Lam, .Waw, .Tta, .Alif],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Fa, .Dad, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 44 ∧ verseTotal .Arabic v0_85 = 1939 := ⟨rfl, rfl⟩

/-- 6:87 (Pym 56, 3856). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ba, .Alif, .Ya, .Ha, .Mim],
    [.Waw, .Dhal, .Ra, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Jim, .Ta, .Ba, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Ha, .Dal, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 56 ∧ verseTotal .Arabic v0_86 = 3856 := ⟨rfl, rfl⟩

/-- 6:88 (Pym 59, 2554). -/
def v0_87 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Lam, .Waw],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Lam, .Hha, .Ba, .Tta],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 59 ∧ verseTotal .Arabic v0_87 = 2554 := ⟨rfl, rfl⟩

/-- 6:89 (Pym 81, 3440). -/
def v0_88 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Nun, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Ha, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Waw, .Kaf, .Lam, .Nun, .Alif],
    [.Ba, .Ha, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Lam, .Ya, .Seen, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Ba, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 81 ∧ verseTotal .Arabic v0_88 = 3440 := ⟨rfl, rfl⟩

/-- 6:90 (Pym 66, 3508). -/
def v0_89 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ba, .Ha, .Dal, .Alif, .Ha, .Mim],
    [.Alif, .Qaf, .Ta, .Dal, .Ha],
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 66 ∧ verseTotal .Arabic v0_89 = 3508 := ⟨rfl, rfl⟩

/-- 6:91 (Pym 171, 13489). -/
def v0_90 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Qaf, .Dal, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Qaf, .Dal, .Ra, .Ha],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ba, .Shin, .Ra],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Alif, .Alif],
    [.Ba, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Nun, .Waw, .Ra, .Alif],
    [.Waw, .Ha, .Dal, .Ya],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ta, .Jim, .Ain, .Lam, .Waw, .Nun, .Ha],
    [.Qaf, .Ra, .Alif, .Tta, .Ya, .Seen],
    [.Ta, .Ba, .Dal, .Waw, .Nun, .Ha, .Alif],
    [.Waw, .Ta, .Kha, .Fa, .Waw, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Ain, .Lam, .Mim, .Ta, .Mim],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Dhal, .Ra, .Ha, .Mim],
    [.Fa, .Ya],
    [.Kha, .Waw, .Dad, .Ha, .Mim],
    [.Ya, .Lam, .Ain, .Ba, .Waw, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 171 ∧ verseTotal .Arabic v0_90 = 13489 := ⟨rfl, rfl⟩

/-- 6:92 (Pym 102, 8271). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dhal, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Mim, .Ba, .Alif, .Ra, .Kaf],
    [.Mim, .Sad, .Dal, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Lam, .Ta, .Nun, .Dhal, .Ra],
    [.Alif, .Mim],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Waw, .Mim, .Nun],
    [.Hha, .Waw, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Sad, .Lam, .Alif, .Ta, .Ha, .Mim],
    [.Ya, .Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 102 ∧ verseTotal .Arabic v0_91 = 8271 := ⟨rfl, rfl⟩

/-- 6:93 (Pym 201, 16839) — word-decomposed (long verse). -/
def v0_92_w0 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_92_w1 : WordOf .Arabic := [.Alif, .Zah, .Lam, .Mim]
def v0_92_w2 : WordOf .Arabic := [.Mim, .Mim, .Nun]
def v0_92_w3 : WordOf .Arabic := [.Alif, .Fa, .Ta, .Ra, .Ya]
def v0_92_w4 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_92_w5 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_92_w6 : WordOf .Arabic := [.Kaf, .Dhal, .Ba, .Alif]
def v0_92_w7 : WordOf .Arabic := [.Alif, .Waw]
def v0_92_w8 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_92_w9 : WordOf .Arabic := [.Alif, .Waw, .Hha, .Ya]
def v0_92_w10 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_92_w11 : WordOf .Arabic := [.Waw, .Lam, .Mim]
def v0_92_w12 : WordOf .Arabic := [.Ya, .Waw, .Hha]
def v0_92_w13 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Ha]
def v0_92_w14 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_92_w15 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_92_w16 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_92_w17 : WordOf .Arabic := [.Seen, .Alif, .Nun, .Zay, .Lam]
def v0_92_w18 : WordOf .Arabic := [.Mim, .Tha, .Lam]
def v0_92_w19 : WordOf .Arabic := [.Mim, .Alif]
def v0_92_w20 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam]
def v0_92_w21 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_92_w22 : WordOf .Arabic := [.Waw, .Lam, .Waw]
def v0_92_w23 : WordOf .Arabic := [.Ta, .Ra, .Ya]
def v0_92_w24 : WordOf .Arabic := [.Alif, .Dhal]
def v0_92_w25 : WordOf .Arabic := [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
def v0_92_w26 : WordOf .Arabic := [.Fa, .Ya]
def v0_92_w27 : WordOf .Arabic := [.Ghain, .Mim, .Ra, .Alif, .Ta]
def v0_92_w28 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Ta]
def v0_92_w29 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha]
def v0_92_w30 : WordOf .Arabic := [.Ba, .Alif, .Seen, .Tta, .Waw]
def v0_92_w31 : WordOf .Arabic := [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim]
def v0_92_w32 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Jim, .Waw, .Alif]
def v0_92_w33 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim]
def v0_92_w34 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Waw, .Mim]
def v0_92_w35 : WordOf .Arabic := [.Ta, .Jim, .Zay, .Waw, .Nun]
def v0_92_w36 : WordOf .Arabic := [.Ain, .Dhal, .Alif, .Ba]
def v0_92_w37 : WordOf .Arabic := [.Alif, .Lam, .Ha, .Waw, .Nun]
def v0_92_w38 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_92_w39 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_92_w40 : WordOf .Arabic := [.Ta, .Qaf, .Waw, .Lam, .Waw, .Nun]
def v0_92_w41 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_92_w42 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_92_w43 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_92_w44 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_92_w45 : WordOf .Arabic := [.Waw, .Kaf, .Nun, .Ta, .Mim]
def v0_92_w46 : WordOf .Arabic := [.Ain, .Nun]
def v0_92_w47 : WordOf .Arabic := [.Alif, .Ya, .Alif, .Ta, .Ha]
def v0_92_w48 : WordOf .Arabic := [.Ta, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
def v0_92 : VerseOf .Arabic := [v0_92_w0, v0_92_w1, v0_92_w2, v0_92_w3, v0_92_w4, v0_92_w5, v0_92_w6, v0_92_w7, v0_92_w8, v0_92_w9, v0_92_w10, v0_92_w11, v0_92_w12, v0_92_w13, v0_92_w14, v0_92_w15, v0_92_w16, v0_92_w17, v0_92_w18, v0_92_w19, v0_92_w20, v0_92_w21, v0_92_w22, v0_92_w23, v0_92_w24, v0_92_w25, v0_92_w26, v0_92_w27, v0_92_w28, v0_92_w29, v0_92_w30, v0_92_w31, v0_92_w32, v0_92_w33, v0_92_w34, v0_92_w35, v0_92_w36, v0_92_w37, v0_92_w38, v0_92_w39, v0_92_w40, v0_92_w41, v0_92_w42, v0_92_w43, v0_92_w44, v0_92_w45, v0_92_w46, v0_92_w47, v0_92_w48]
theorem v0_92_pair : verseCount .Arabic v0_92 = 201 ∧ verseTotal .Arabic v0_92 = 16839 := ⟨rfl, rfl⟩

/-- 6:94 (Pym 128, 11442). -/
def v0_93 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Ya, .Ta, .Mim, .Waw, .Nun, .Alif],
    [.Fa, .Ra, .Alif, .Dal, .Ya],
    [.Kaf, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Waw, .Ta, .Ra, .Kaf, .Ta, .Mim],
    [.Mim, .Alif],
    [.Kha, .Waw, .Lam, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Ra, .Alif, .Alif],
    [.Zah, .Ha, .Waw, .Ra, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Nun, .Ra, .Ya],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Shin, .Fa, .Ain, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zay, .Ain, .Mim, .Ta, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Lam, .Qaf, .Dal],
    [.Ta, .Qaf, .Tta, .Ain],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Zay, .Ain, .Mim, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 128 ∧ verseTotal .Arabic v0_93 = 11442 := ⟨rfl, rfl⟩

/-- 6:95 (Pym 69, 4933). -/
def v0_94 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Lam, .Qaf],
    [.Alif, .Lam, .Hha, .Ba],
    [.Waw, .Alif, .Lam, .Nun, .Waw, .Ya],
    [.Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Hha, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Waw, .Mim, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Ya],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ta, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 69 ∧ verseTotal .Arabic v0_94 = 4933 := ⟨rfl, rfl⟩

/-- 6:96 (Pym 62, 3391). -/
def v0_95 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Sad, .Ba, .Alif, .Hha],
    [.Waw, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Seen, .Kaf, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Hha, .Seen, .Ba, .Alif, .Nun, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ta, .Qaf, .Dal, .Ya, .Ra],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 62 ∧ verseTotal .Arabic v0_95 = 3391 := ⟨rfl, rfl⟩

/-- 6:97 (Pym 69, 5056). -/
def v0_96 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Mim],
    [.Lam, .Ta, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Fa, .Ya],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Qaf, .Dal],
    [.Fa, .Sad, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 69 ∧ verseTotal .Arabic v0_96 = 5056 := ⟨rfl, rfl⟩

/-- 6:98 (Pym 59, 4165). -/
def v0_97 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Shin, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Fa, .Seen],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Fa, .Mim, .Seen, .Ta, .Qaf, .Ra],
    [.Waw, .Mim, .Seen, .Ta, .Waw, .Dal, .Ain],
    [.Qaf, .Dal],
    [.Fa, .Sad, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 59 ∧ verseTotal .Arabic v0_97 = 4165 := ⟨rfl, rfl⟩

/-- 6:99 (Pym 187, 17873). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Nun, .Ba, .Alif, .Ta],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Mim, .Nun, .Ha],
    [.Kha, .Dad, .Ra, .Alif],
    [.Nun, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha],
    [.Hha, .Ba, .Alif],
    [.Mim, .Ta, .Ra, .Alif, .Kaf, .Ba, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Kha, .Lam],
    [.Mim, .Nun],
    [.Tta, .Lam, .Ain, .Ha, .Alif],
    [.Qaf, .Nun, .Waw, .Alif, .Nun],
    [.Dal, .Alif, .Nun, .Ya, .Ha],
    [.Waw, .Jim, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Ain, .Nun, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Zay, .Ya, .Ta, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Ra, .Mim, .Alif, .Nun],
    [.Mim, .Shin, .Ta, .Ba, .Ha, .Alif],
    [.Waw, .Ghain, .Ya, .Ra],
    [.Mim, .Ta, .Shin, .Alif, .Ba, .Ha],
    [.Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Tha, .Mim, .Ra, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Tha, .Mim, .Ra],
    [.Waw, .Ya, .Nun, .Ain, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 187 ∧ verseTotal .Arabic v0_98 = 17873 := ⟨rfl, rfl⟩

/-- 6:100 (Pym 68, 5429). -/
def v0_99 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Kha, .Lam, .Qaf, .Ha, .Mim],
    [.Waw, .Kha, .Ra, .Qaf, .Waw, .Alif],
    [.Lam, .Ha],
    [.Ba, .Nun, .Ya, .Nun],
    [.Waw, .Ba, .Nun, .Alif, .Ta],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Waw, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 68 ∧ verseTotal .Arabic v0_99 = 5429 := ⟨rfl, rfl⟩

/-- 6:101 (Pym 65, 4199). -/
def v0_100 : VerseOf .Arabic := [
    [.Ba, .Dal, .Ya, .Ain],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun, .Ya],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ha],
    [.Waw, .Lam, .Dal],
    [.Waw, .Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Lam, .Ha],
    [.Sad, .Alif, .Hha, .Ba, .Ha],
    [.Waw, .Kha, .Lam, .Qaf],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 65 ∧ verseTotal .Arabic v0_100 = 4199 := ⟨rfl, rfl⟩

/-- 6:102 (Pym 53, 3042). -/
def v0_101 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Kha, .Alif, .Lam, .Qaf],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 53 ∧ verseTotal .Arabic v0_101 = 3042 := ⟨rfl, rfl⟩

/-- 6:103 (Pym 43, 2581). -/
def v0_102 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Dal, .Ra, .Kaf, .Ha],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Ha, .Waw],
    [.Ya, .Dal, .Ra, .Kaf],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Lam, .Tta, .Ya, .Fa],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 43 ∧ verseTotal .Arabic v0_102 = 2581 := ⟨rfl, rfl⟩

/-- 6:104 (Pym 59, 3273). -/
def v0_103 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ba, .Sad, .Alif, .Ya, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ba, .Sad, .Ra],
    [.Fa, .Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ain, .Mim, .Ya],
    [.Fa, .Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Hha, .Fa, .Ya, .Zah]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 59 ∧ verseTotal .Arabic v0_103 = 3273 := ⟨rfl, rfl⟩

/-- 6:105 (Pym 44, 3027). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Sad, .Ra, .Fa],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Waw, .Lam, .Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Dal, .Ra, .Seen, .Ta],
    [.Waw, .Lam, .Nun, .Ba, .Ya, .Nun, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 44 ∧ verseTotal .Arabic v0_104 = 3027 := ⟨rfl, rfl⟩

/-- 6:106 (Pym 44, 2870). -/
def v0_105 : VerseOf .Arabic := [
    [.Alif, .Ta, .Ba, .Ain],
    [.Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Waw, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 44 ∧ verseTotal .Arabic v0_105 = 2870 := ⟨rfl, rfl⟩

/-- 6:107 (Pym 53, 3075). -/
def v0_106 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Fa, .Ya, .Zah, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 53 ∧ verseTotal .Arabic v0_106 = 3075 := ⟨rfl, rfl⟩

/-- 6:108 (Pym 103, 6170). -/
def v0_107 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Seen, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Dal, .Waw, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Zay, .Ya, .Nun, .Alif],
    [.Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Ain, .Mim, .Lam, .Ha, .Mim],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Jim, .Ain, .Ha, .Mim],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 103 ∧ verseTotal .Arabic v0_107 = 6170 := ⟨rfl, rfl⟩

/-- 6:109 (Pym 90, 4090). -/
def v0_108 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Seen, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ha, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Nun],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Ya, .Ha],
    [.Lam, .Ya, .Waw, .Mim, .Nun, .Nun],
    [.Ba, .Ha, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Kaf, .Mim],
    [.Alif, .Nun, .Ha, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 90 ∧ verseTotal .Arabic v0_108 = 4090 := ⟨rfl, rfl⟩

/-- 6:110 (Pym 60, 3993). -/
def v0_109 : VerseOf .Arabic := [
    [.Waw, .Nun, .Qaf, .Lam, .Ba],
    [.Alif, .Fa, .Ya, .Dal, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Waw, .Nun, .Dhal, .Ra, .Ha, .Mim],
    [.Fa, .Ya],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Ain, .Mim, .Ha, .Waw, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 60 ∧ verseTotal .Arabic v0_109 = 3993 := ⟨rfl, rfl⟩

/-- 6:111 (Pym 100, 4046). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Nun, .Alif],
    [.Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Kaf, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Hha, .Shin, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Ba, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Ya, .Jim, .Ha, .Lam, .Waw, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 100 ∧ verseTotal .Arabic v0_110 = 4046 := ⟨rfl, rfl⟩

/-- 6:112 (Pym 95, 8706). -/
def v0_111 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Kaf, .Lam],
    [.Nun, .Ba, .Ya],
    [.Ain, .Dal, .Waw, .Alif],
    [.Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen],
    [.Waw, .Alif, .Lam, .Jim, .Nun],
    [.Ya, .Waw, .Hha, .Ya],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Zay, .Kha, .Ra, .Fa],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ghain, .Ra, .Waw, .Ra, .Alif],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Alif],
    [.Fa, .Ain, .Lam, .Waw, .Ha],
    [.Fa, .Dhal, .Ra, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 95 ∧ verseTotal .Arabic v0_111 = 8706 := ⟨rfl, rfl⟩

/-- 6:113 (Pym 62, 6357). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ta, .Sad, .Ghain, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Fa, .Ya, .Dal, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Lam, .Ya, .Ra, .Dad, .Waw, .Ha],
    [.Waw, .Lam, .Ya, .Qaf, .Ta, .Ra, .Fa, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ha, .Mim],
    [.Mim, .Qaf, .Ta, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 62 ∧ verseTotal .Arabic v0_112 = 6357 := ⟨rfl, rfl⟩

/-- 6:114 (Pym 105, 8579). -/
def v0_113 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ba, .Ta, .Ghain, .Ya],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Fa, .Sad, .Lam, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Mim, .Ta, .Ra, .Ya, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 105 ∧ verseTotal .Arabic v0_113 = 8579 := ⟨rfl, rfl⟩

/-- 6:115 (Pym 48, 2906). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Ta, .Mim, .Ta],
    [.Kaf, .Lam, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Sad, .Dal, .Qaf, .Alif],
    [.Waw, .Ain, .Dal, .Lam, .Alif],
    [.Lam, .Alif],
    [.Mim, .Ba, .Dal, .Lam],
    [.Lam, .Kaf, .Lam, .Mim, .Alif, .Ta, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 48 ∧ verseTotal .Arabic v0_114 = 2906 := ⟨rfl, rfl⟩

/-- 6:116 (Pym 63, 6315). -/
def v0_115 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Tta, .Ain],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Dad, .Lam, .Waw, .Kaf],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Nun],
    [.Waw, .Alif, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Kha, .Ra, .Sad, .Waw, .Nun]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 63 ∧ verseTotal .Arabic v0_115 = 6315 := ⟨rfl, rfl⟩

/-- 6:117 (Pym 39, 2282). -/
def v0_116 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Ya, .Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 39 ∧ verseTotal .Arabic v0_116 = 2282 := ⟨rfl, rfl⟩

/-- 6:118 (Pym 40, 2596). -/
def v0_117 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 40 ∧ verseTotal .Arabic v0_117 = 2596 := ⟨rfl, rfl⟩

/-- 6:119 (Pym 116, 8706). -/
def v0_118 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Fa, .Sad, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Alif, .Dad, .Tta, .Ra, .Ra, .Ta, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Lam, .Ya, .Dad, .Lam, .Waw, .Nun],
    [.Ba, .Alif, .Ha, .Waw, .Alif, .Ya, .Ha, .Mim],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 116 ∧ verseTotal .Arabic v0_118 = 8706 := ⟨rfl, rfl⟩

/-- 6:120 (Pym 59, 5329). -/
def v0_119 : VerseOf .Arabic := [
    [.Waw, .Dhal, .Ra, .Waw, .Alif],
    [.Zah, .Alif, .Ha, .Ra],
    [.Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Ba, .Alif, .Tta, .Nun, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Tha, .Mim],
    [.Seen, .Ya, .Jim, .Zay, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Qaf, .Ta, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 59 ∧ verseTotal .Arabic v0_119 = 5329 := ⟨rfl, rfl⟩

/-- 6:121 (Pym 96, 4441). -/
def v0_120 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Fa, .Seen, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Lam, .Ya, .Waw, .Hha, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Ya, .Ha, .Mim],
    [.Lam, .Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Tta, .Ain, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Mim, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 96 ∧ verseTotal .Arabic v0_120 = 4441 := ⟨rfl, rfl⟩

/-- 6:122 (Pym 100, 6597). -/
def v0_121 : VerseOf .Arabic := [
    [.Alif, .Waw, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Ya, .Ta, .Alif],
    [.Fa, .Alif, .Hha, .Ya, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Ha],
    [.Nun, .Waw, .Ra, .Alif],
    [.Ya, .Mim, .Shin, .Ya],
    [.Ba, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Mim, .Nun],
    [.Mim, .Tha, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Lam, .Ya, .Seen],
    [.Ba, .Kha, .Alif, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Zay, .Ya, .Nun],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 100 ∧ verseTotal .Arabic v0_121 = 6597 := ⟨rfl, rfl⟩

/-- 6:123 (Pym 69, 3637). -/
def v0_122 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Kaf, .Alif, .Ba, .Ra],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Ha, .Alif],
    [.Lam, .Ya, .Mim, .Kaf, .Ra, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Mim, .Kaf, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 69 ∧ verseTotal .Arabic v0_122 = 3637 := ⟨rfl, rfl⟩

/-- 6:124 (Pym 118, 9579). -/
def v0_123 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Ya, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun],
    [.Nun, .Waw, .Mim, .Nun],
    [.Hha, .Ta, .Ya],
    [.Nun, .Waw, .Ta, .Ya],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Ra, .Seen, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Hha, .Ya, .Tha],
    [.Ya, .Jim, .Ain, .Lam],
    [.Ra, .Seen, .Alif, .Lam, .Ta, .Ha],
    [.Seen, .Ya, .Sad, .Ya, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Jim, .Ra, .Mim, .Waw, .Alif],
    [.Sad, .Ghain, .Alif, .Ra],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Mim, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 118 ∧ verseTotal .Arabic v0_123 = 9579 := ⟨rfl, rfl⟩

/-- 6:125 (Pym 110, 7131). -/
def v0_124 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Ya, .Ra, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ha, .Dal, .Ya, .Ha],
    [.Ya, .Shin, .Ra, .Hha],
    [.Sad, .Dal, .Ra, .Ha],
    [.Lam, .Lam, .Alif, .Seen, .Lam, .Alif, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ra, .Dal],
    [.Alif, .Nun],
    [.Ya, .Dad, .Lam, .Ha],
    [.Ya, .Jim, .Ain, .Lam],
    [.Sad, .Dal, .Ra, .Ha],
    [.Dad, .Ya, .Qaf, .Alif],
    [.Hha, .Ra, .Jim, .Alif],
    [.Kaf, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Sad, .Ain, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Jim, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 110 ∧ verseTotal .Arabic v0_124 = 7131 := ⟨rfl, rfl⟩

/-- 6:126 (Pym 41, 3845). -/
def v0_125 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim, .Alif],
    [.Qaf, .Dal],
    [.Fa, .Sad, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 41 ∧ verseTotal .Arabic v0_125 = 3845 := ⟨rfl, rfl⟩

/-- 6:127 (Pym 41, 1248). -/
def v0_126 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Seen, .Lam, .Alif, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ha, .Waw],
    [.Waw, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 41 ∧ verseTotal .Arabic v0_126 = 1248 := ⟨rfl, rfl⟩

/-- 6:128 (Pym 151, 12083). -/
def v0_127 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Ya, .Alif],
    [.Mim, .Ain, .Shin, .Ra],
    [.Alif, .Lam, .Jim, .Nun],
    [.Qaf, .Dal],
    [.Alif, .Seen, .Ta, .Kaf, .Tha, .Ra, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Seen, .Ta, .Mim, .Ta, .Ain],
    [.Ba, .Ain, .Dad, .Nun, .Alif],
    [.Ba, .Ba, .Ain, .Dad],
    [.Waw, .Ba, .Lam, .Ghain, .Nun, .Alif],
    [.Alif, .Jim, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Jim, .Lam, .Ta],
    [.Lam, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Mim, .Tha, .Waw, .Alif, .Kaf, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Hha, .Kaf, .Ya, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 151 ∧ verseTotal .Arabic v0_127 = 12083 := ⟨rfl, rfl⟩

/-- 6:129 (Pym 38, 3948). -/
def v0_128 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Waw, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Ba, .Ain, .Dad, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 38 ∧ verseTotal .Arabic v0_128 = 3948 := ⟨rfl, rfl⟩

/-- 6:130 (Pym 134, 8574). -/
def v0_129 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Mim, .Ain, .Shin, .Ra],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Alif, .Lam, .Mim],
    [.Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Ra, .Seen, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ya, .Qaf, .Sad, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Waw, .Ya, .Nun, .Dhal, .Ra, .Waw, .Nun, .Kaf, .Mim],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Ya, .Waw, .Mim, .Kaf, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Shin, .Ha, .Dal, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Nun, .Alif],
    [.Waw, .Ghain, .Ra, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 134 ∧ verseTotal .Arabic v0_129 = 8574 := ⟨rfl, rfl⟩

/-- 6:131 (Pym 38, 3796). -/
def v0_130 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Ba, .Zah, .Lam, .Mim],
    [.Waw, .Alif, .Ha, .Lam, .Ha, .Alif],
    [.Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 38 ∧ verseTotal .Arabic v0_130 = 3796 := ⟨rfl, rfl⟩

/-- 6:132 (Pym 37, 2621). -/
def v0_131 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Lam],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Mim, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 37 ∧ verseTotal .Arabic v0_131 = 2621 := ⟨rfl, rfl⟩

/-- 6:133 (Pym 71, 7698). -/
def v0_132 : VerseOf .Arabic := [
    [.Waw, .Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Ha],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Dhal, .Ha, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Seen, .Ta, .Kha, .Lam, .Fa],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Nun, .Shin, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 71 ∧ verseTotal .Arabic v0_132 = 7698 := ⟨rfl, rfl⟩

/-- 6:134 (Pym 27, 1779). -/
def v0_133 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Lam, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Mim, .Ain, .Jim, .Zay, .Ya, .Nun]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 27 ∧ verseTotal .Arabic v0_133 = 1779 := ⟨rfl, rfl⟩

/-- 6:135 (Pym 75, 4428). -/
def v0_134 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Kaf, .Alif, .Nun, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Ain, .Alif, .Mim, .Lam],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Ha],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 75 ∧ verseTotal .Arabic v0_134 = 4428 := ⟨rfl, rfl⟩

/-- 6:136 (Pym 128, 7225). -/
def v0_135 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Mim, .Mim, .Alif],
    [.Dhal, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Ra, .Tha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Lam, .Ha],
    [.Ba, .Zay, .Ain, .Mim, .Ha, .Mim],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Lam, .Shin, .Ra, .Kaf, .Alif, .Ya, .Nun, .Alif],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Shin, .Ra, .Kaf, .Alif, .Ya, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ya, .Sad, .Lam],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Fa, .Ha, .Waw],
    [.Ya, .Sad, .Lam],
    [.Alif, .Lam, .Ya],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Ha, .Mim],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_135_pair : verseCount .Arabic v0_135 = 128 ∧ verseTotal .Arabic v0_135 = 7225 := ⟨rfl, rfl⟩

/-- 6:137 (Pym 96, 6697). -/
def v0_136 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Zay, .Ya, .Nun],
    [.Lam, .Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Qaf, .Ta, .Lam],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Mim],
    [.Shin, .Ra, .Kaf, .Alif, .Waw, .Ha, .Mim],
    [.Lam, .Ya, .Ra, .Dal, .Waw, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Lam, .Ba, .Seen, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ain, .Lam, .Waw, .Ha],
    [.Fa, .Dhal, .Ra, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_136_pair : verseCount .Arabic v0_136 = 96 ∧ verseTotal .Arabic v0_136 = 6697 := ⟨rfl, rfl⟩

/-- 6:138 (Pym 117, 7946). -/
def v0_137 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Nun, .Ain, .Alif, .Mim],
    [.Waw, .Hha, .Ra, .Tha],
    [.Hha, .Jim, .Ra],
    [.Lam, .Alif],
    [.Ya, .Tta, .Ain, .Mim, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Nun, .Shin, .Alif, .Alif],
    [.Ba, .Zay, .Ain, .Mim, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Hha, .Ra, .Mim, .Ta],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Alif],
    [.Waw, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Lam, .Alif],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Seen, .Ya, .Jim, .Zay, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_137_pair : verseCount .Arabic v0_137 = 117 ∧ verseTotal .Arabic v0_137 = 7946 := ⟨rfl, rfl⟩

/-- 6:139 (Pym 95, 5425). -/
def v0_138 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Kha, .Alif, .Lam, .Sad, .Ha],
    [.Lam, .Dhal, .Kaf, .Waw, .Ra, .Nun, .Alif],
    [.Waw, .Mim, .Hha, .Ra, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Mim, .Ya, .Ta, .Ha],
    [.Fa, .Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Seen, .Ya, .Jim, .Zay, .Ya, .Ha, .Mim],
    [.Waw, .Sad, .Fa, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Hha, .Kaf, .Ya, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_138_pair : verseCount .Arabic v0_138 = 95 ∧ verseTotal .Arabic v0_138 = 5425 := ⟨rfl, rfl⟩

/-- 6:140 (Pym 83, 7031). -/
def v0_139 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Kha, .Seen, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Mim],
    [.Seen, .Fa, .Ha, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Waw, .Hha, .Ra, .Mim, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal],
    [.Dad, .Lam, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_139_pair : verseCount .Arabic v0_139 = 83 ∧ verseTotal .Arabic v0_139 = 7031 := ⟨rfl, rfl⟩

/-- 6:141 (Pym 145, 14991). -/
def v0_140 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Shin, .Alif],
    [.Jim, .Nun, .Alif, .Ta],
    [.Mim, .Ain, .Ra, .Waw, .Shin, .Alif, .Ta],
    [.Waw, .Ghain, .Ya, .Ra],
    [.Mim, .Ain, .Ra, .Waw, .Shin, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Nun, .Kha, .Lam],
    [.Waw, .Alif, .Lam, .Zay, .Ra, .Ain],
    [.Mim, .Kha, .Ta, .Lam, .Fa, .Alif],
    [.Alif, .Kaf, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Zay, .Ya, .Ta, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Ra, .Mim, .Alif, .Nun],
    [.Mim, .Ta, .Shin, .Alif, .Ba, .Ha, .Alif],
    [.Waw, .Ghain, .Ya, .Ra],
    [.Mim, .Ta, .Shin, .Alif, .Ba, .Ha],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Tha, .Mim, .Ra, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Tha, .Mim, .Ra],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Hha, .Qaf, .Ha],
    [.Ya, .Waw, .Mim],
    [.Hha, .Sad, .Alif, .Dal, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ra, .Fa, .Waw, .Alif],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_140_pair : verseCount .Arabic v0_140 = 145 ∧ verseTotal .Arabic v0_140 = 14991 := ⟨rfl, rfl⟩

/-- 6:142 (Pym 70, 4197). -/
def v0_141 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Hha, .Mim, .Waw, .Lam, .Ha],
    [.Waw, .Fa, .Ra, .Shin, .Alif],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Kha, .Tta, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_141_pair : verseCount .Arabic v0_141 = 70 ∧ verseTotal .Arabic v0_141 = 4197 := ⟨rfl, rfl⟩

/-- 6:143 (Pym 106, 8460). -/
def v0_142 : VerseOf .Arabic := [
    [.Tha, .Mim, .Alif, .Nun, .Ya, .Ha],
    [.Alif, .Zay, .Waw, .Alif, .Jim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dad, .Alif, .Nun],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ain, .Zay],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Ya, .Nun],
    [.Hha, .Ra, .Mim],
    [.Alif, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya, .Ya, .Nun],
    [.Alif, .Mim, .Alif],
    [.Alif, .Shin, .Ta, .Mim, .Lam, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ra, .Hha, .Alif, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya, .Ya, .Nun],
    [.Nun, .Ba, .Ya, .Waw, .Nun, .Ya],
    [.Ba, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_142_pair : verseCount .Arabic v0_142 = 106 ∧ verseTotal .Arabic v0_142 = 8460 := ⟨rfl, rfl⟩

/-- 6:144 (Pym 167, 15258). -/
def v0_143 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ba, .Lam],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Ba, .Qaf, .Ra],
    [.Alif, .Tha, .Nun, .Ya, .Nun],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Ya, .Nun],
    [.Hha, .Ra, .Mim],
    [.Alif, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya, .Ya, .Nun],
    [.Alif, .Mim, .Alif],
    [.Alif, .Shin, .Ta, .Mim, .Lam, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ra, .Hha, .Alif, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya, .Ya, .Nun],
    [.Alif, .Mim],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Alif, .Dhal],
    [.Waw, .Sad, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Fa, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Lam, .Ya, .Dad, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_143_pair : verseCount .Arabic v0_143 = 167 ∧ verseTotal .Arabic v0_143 = 15258 := ⟨rfl, rfl⟩

/-- 6:145 (Pym 128, 10240). -/
def v0_144 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Jim, .Dal],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Mim, .Hha, .Ra, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Tta, .Alif, .Ain, .Mim],
    [.Ya, .Tta, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Mim, .Ya, .Ta, .Ha],
    [.Alif, .Waw],
    [.Dal, .Mim, .Alif],
    [.Mim, .Seen, .Fa, .Waw, .Hha, .Alif],
    [.Alif, .Waw],
    [.Lam, .Hha, .Mim],
    [.Kha, .Nun, .Zay, .Ya, .Ra],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ra, .Jim, .Seen],
    [.Alif, .Waw],
    [.Fa, .Seen, .Qaf, .Alif],
    [.Alif, .Ha, .Lam],
    [.Lam, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Fa, .Mim, .Nun],
    [.Alif, .Dad, .Tta, .Ra],
    [.Ghain, .Ya, .Ra],
    [.Ba, .Alif, .Ghain],
    [.Waw, .Lam, .Alif],
    [.Ain, .Alif, .Dal],
    [.Fa, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_144_pair : verseCount .Arabic v0_144 = 128 ∧ verseTotal .Arabic v0_144 = 10240 := ⟨rfl, rfl⟩

/-- 6:146 (Pym 122, 11709). -/
def v0_145 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Hha, .Ra, .Mim, .Nun, .Alif],
    [.Kaf, .Lam],
    [.Dhal, .Ya],
    [.Zah, .Fa, .Ra],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Ba, .Qaf, .Ra],
    [.Waw, .Alif, .Lam, .Ghain, .Nun, .Mim],
    [.Hha, .Ra, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Shin, .Hha, .Waw, .Mim, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Hha, .Mim, .Lam, .Ta],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Mim, .Alif],
    [.Alif, .Waw],
    [.Alif, .Lam, .Hha, .Waw, .Alif, .Ya, .Alif],
    [.Alif, .Waw],
    [.Mim, .Alif],
    [.Alif, .Kha, .Ta, .Lam, .Tta],
    [.Ba, .Ain, .Zah, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Ba, .Ghain, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Sad, .Alif, .Dal, .Qaf, .Waw, .Nun]
  ]
theorem v0_145_pair : verseCount .Arabic v0_145 = 122 ∧ verseTotal .Arabic v0_145 = 11709 := ⟨rfl, rfl⟩

/-- 6:147 (Pym 51, 3442). -/
def v0_146 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Kaf],
    [.Fa, .Qaf, .Lam],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Dhal, .Waw],
    [.Ra, .Hha, .Mim, .Ha],
    [.Waw, .Alif, .Seen, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ra, .Dal],
    [.Ba, .Alif, .Seen, .Ha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_146_pair : verseCount .Arabic v0_146 = 51 ∧ verseTotal .Arabic v0_146 = 3442 := ⟨rfl, rfl⟩

/-- 6:148 (Pym 142, 13139). -/
def v0_147 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Alif, .Shin, .Ra, .Kaf, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Alif, .Waw, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Hha, .Ra, .Mim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Dhal, .Alif, .Qaf, .Waw, .Alif],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Ain, .Nun, .Dal, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Fa, .Ta, .Kha, .Ra, .Jim, .Waw, .Ha],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Nun],
    [.Waw, .Alif, .Nun],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kha, .Ra, .Sad, .Waw, .Nun]
  ]
theorem v0_147_pair : verseCount .Arabic v0_147 = 142 ∧ verseTotal .Arabic v0_147 = 13139 := ⟨rfl, rfl⟩

/-- 6:149 (Pym 36, 2083). -/
def v0_148 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Fa, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Jim, .Ha],
    [.Alif, .Lam, .Ba, .Alif, .Lam, .Ghain, .Ha],
    [.Fa, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Lam, .Ha, .Dal, .Alif, .Kaf, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_148_pair : verseCount .Arabic v0_148 = 36 ∧ verseTotal .Arabic v0_148 = 2083 := ⟨rfl, rfl⟩

/-- 6:150 (Pym 118, 9442). -/
def v0_149 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Lam, .Mim],
    [.Shin, .Ha, .Dal, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Shin, .Ha, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Ra, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Alif, .Nun],
    [.Shin, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Shin, .Ha, .Dal],
    [.Mim, .Ain, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain],
    [.Alif, .Ha, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ain, .Dal, .Lam, .Waw, .Nun]
  ]
theorem v0_149_pair : verseCount .Arabic v0_149 = 118 ∧ verseTotal .Arabic v0_149 = 9442 := ⟨rfl, rfl⟩

/-- 6:151 (Pym 180, 11709). -/
def v0_150 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ta, .Ain, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Lam],
    [.Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Ba, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ba, .Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Alif, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Mim, .Lam, .Alif, .Qaf],
    [.Nun, .Hha, .Nun],
    [.Nun, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Waw, .Alif, .Ya, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Fa, .Waw, .Alif, .Hha, .Shin],
    [.Mim, .Alif],
    [.Zah, .Ha, .Ra],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ba, .Tta, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Fa, .Seen],
    [.Alif, .Lam, .Ta, .Ya],
    [.Hha, .Ra, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Waw, .Sad, .Alif, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_150_pair : verseCount .Arabic v0_150 = 180 ∧ verseTotal .Arabic v0_150 = 11709 := ⟨rfl, rfl⟩

/-- 6:152 (Pym 149, 10164). -/
def v0_151 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Waw, .Alif],
    [.Mim, .Alif, .Lam],
    [.Alif, .Lam, .Ya, .Ta, .Ya, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ba, .Lam, .Ghain],
    [.Alif, .Shin, .Dal, .Ha],
    [.Waw, .Alif, .Waw, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Lam, .Alif],
    [.Nun, .Kaf, .Lam, .Fa],
    [.Nun, .Fa, .Seen, .Alif],
    [.Alif, .Lam, .Alif],
    [.Waw, .Seen, .Ain, .Ha, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Fa, .Alif, .Ain, .Dal, .Lam, .Waw, .Alif],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Dhal, .Alif],
    [.Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Ba, .Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Fa, .Waw, .Alif],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Waw, .Sad, .Alif, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_151_pair : verseCount .Arabic v0_151 = 149 ∧ verseTotal .Arabic v0_151 = 10164 := ⟨rfl, rfl⟩

/-- 6:153 (Pym 75, 6576). -/
def v0_152 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta, .Ya],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim, .Alif],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Lam],
    [.Fa, .Ta, .Fa, .Ra, .Qaf],
    [.Ba, .Kaf, .Mim],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Waw, .Sad, .Alif, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_152_pair : verseCount .Arabic v0_152 = 75 ∧ verseTotal .Arabic v0_152 = 6576 := ⟨rfl, rfl⟩

/-- 6:154 (Pym 75, 5034). -/
def v0_153 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ta, .Mim, .Alif, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Waw, .Ta, .Fa, .Sad, .Ya, .Lam, .Alif],
    [.Lam, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ba, .Lam, .Qaf, .Alif, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_153_pair : verseCount .Arabic v0_153 = 75 ∧ verseTotal .Arabic v0_153 = 5034 := ⟨rfl, rfl⟩

/-- 6:155 (Pym 44, 3514). -/
def v0_154 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dhal, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Mim, .Ba, .Alif, .Ra, .Kaf],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_154_pair : verseCount .Arabic v0_154 = 44 ∧ verseTotal .Arabic v0_154 = 3514 := ⟨rfl, rfl⟩

/-- 6:156 (Pym 61, 4330). -/
def v0_155 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ain, .Lam, .Ya],
    [.Tta, .Alif, .Ya, .Fa, .Ta, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Nun],
    [.Dal, .Ra, .Alif, .Seen, .Ta, .Ha, .Mim],
    [.Lam, .Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_155_pair : verseCount .Arabic v0_155 = 61 ∧ verseTotal .Arabic v0_155 = 4330 := ⟨rfl, rfl⟩

/-- 6:157 (Pym 144, 8304). -/
def v0_156 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Waw],
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Ha, .Dal, .Ya],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Fa, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Sad, .Dal, .Fa],
    [.Ain, .Nun, .Ha, .Alif],
    [.Seen, .Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Sad, .Dal, .Fa, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Sad, .Dal, .Fa, .Waw, .Nun]
  ]
theorem v0_156_pair : verseCount .Arabic v0_156 = 144 ∧ verseTotal .Arabic v0_156 = 8304 := ⟨rfl, rfl⟩

/-- 6:158 (Pym 138, 13571). -/
def v0_157 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Waw],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Waw],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain],
    [.Nun, .Fa, .Seen, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Alif],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Alif, .Mim, .Nun, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Waw],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Fa, .Ya],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ta, .Zah, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun, .Ta, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_157_pair : verseCount .Arabic v0_157 = 138 ∧ verseTotal .Arabic v0_157 = 13571 := ⟨rfl, rfl⟩

/-- 6:159 (Pym 77, 4338). -/
def v0_158 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Shin, .Ya, .Ain, .Alif],
    [.Lam, .Seen, .Ta],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Shin, .Ya, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ya, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_158_pair : verseCount .Arabic v0_158 = 77 ∧ verseTotal .Arabic v0_158 = 4338 := ⟨rfl, rfl⟩

/-- 6:160 (Pym 64, 3600). -/
def v0_159 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Fa, .Lam, .Ha],
    [.Ain, .Shin, .Ra],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Alif],
    [.Mim, .Tha, .Lam, .Ha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_159_pair : verseCount .Arabic v0_159 = 64 ∧ verseTotal .Arabic v0_159 = 3600 := ⟨rfl, rfl⟩

/-- 6:161 (Pym 66, 3072). -/
def v0_160 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Nun, .Ya],
    [.Ha, .Dal, .Alif, .Nun, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim],
    [.Dal, .Ya, .Nun, .Alif],
    [.Qaf, .Ya, .Mim, .Alif],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_160_pair : verseCount .Arabic v0_160 = 66 ∧ verseTotal .Arabic v0_160 = 3072 := ⟨rfl, rfl⟩

/-- 6:162 (Pym 39, 1929). -/
def v0_161 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Sad, .Lam, .Alif, .Ta, .Ya],
    [.Waw, .Nun, .Seen, .Kaf, .Ya],
    [.Waw, .Mim, .Hha, .Ya, .Alif, .Ya],
    [.Waw, .Mim, .Mim, .Alif, .Ta, .Ya],
    [.Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_161_pair : verseCount .Arabic v0_161 = 39 ∧ verseTotal .Arabic v0_161 = 1929 := ⟨rfl, rfl⟩

/-- 6:163 (Pym 32, 2351). -/
def v0_162 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Shin, .Ra, .Ya, .Kaf],
    [.Lam, .Ha],
    [.Waw, .Ba, .Dhal, .Lam, .Kaf],
    [.Alif, .Mim, .Ra, .Ta],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_162_pair : verseCount .Arabic v0_162 = 32 ∧ verseTotal .Arabic v0_162 = 2351 := ⟨rfl, rfl⟩

/-- 6:164 (Pym 104, 9639). -/
def v0_163 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ba, .Ghain, .Ya],
    [.Ra, .Ba, .Alif],
    [.Waw, .Ha, .Waw],
    [.Ra, .Ba],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Seen, .Ba],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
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
    [.Fa, .Ya, .Ha],
    [.Ta, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_163_pair : verseCount .Arabic v0_163 = 104 ∧ verseTotal .Arabic v0_163 = 9639 := ⟨rfl, rfl⟩

/-- 6:165 (Pym 86, 8812). -/
def v0_164 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Kha, .Lam, .Alif, .Ya, .Fa],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ra, .Fa, .Ain],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Fa, .Waw, .Qaf],
    [.Ba, .Ain, .Dad],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Lam, .Ya, .Ba, .Lam, .Waw, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_164_pair : verseCount .Arabic v0_164 = 86 ∧ verseTotal .Arabic v0_164 = 8812 := ⟨rfl, rfl⟩
